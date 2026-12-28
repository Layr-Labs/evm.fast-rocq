From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0001 ProofBatch0008 ProofBatch0009 ProofBatch0044 ProofBatch0027 ProofBatch0061 ProofBatch0059 ProofBatch0056 ProofBatch0042 ProofBatch0045 ProofBatch0041 ProofBatch0066 ProofBatch0065 ProofBatch0053 ProofBatch0082 ProofBatch0004 ProofBatch0022 ProofBatch0047 ProofBatch0046 ProofBatch0054 ProofBatch0024 ProofBatch0015 ProofBatch0016 ProofBatch0023 ProofBatch0003 ProofBatch0007 ProofBatch0037 ProofBatch0005 ProofBatch0006 ProofBatch0057 ProofBatch0036 ProofBatch0026 ProofBatch0018 ProofBatch0043 ProofBatch0028 ProofBatch0055 ProofBatch0035 ProofBatch0052 ProofBatch0073 ProofBatch0058 ProofBatch0077 ProofBatch0062 ProofBatch0011 ProofBatch0012 ProofBatch0067 ProofBatch0072 ProofBatch0013 ProofBatch0030 ProofBatch0019 ProofBatch0063 ProofBatch0040 ProofBatch0078 ProofBatch0034 ProofBatch0020 ProofBatch0081 ProofBatch0074 ProofBatch0033 ProofBatch0010 ProofBatch0070 ProofBatch0071 ProofBatch0080 ProofBatch0051 ProofBatch0049 ProofBatch0038 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0076 ProofBatch0064 ProofBatch0060 ProofBatch0032 ProofBatch0075 ProofBatch0031 ProofBatch0079.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Challenge NatE Observations Parameters SourceSemantics SubmissionModel SourceAllocation.
From InitE.Baseline Require Submission.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module QaJt.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL QyP Qjj Q7n QgD Qaky Q7U.
Import Qabx Qajf Qyo Qnc Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.
Section Handler.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start frame_dispatch_call s.
Variables ev rec:word 64.
Hypothesis Fr:frame_record ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>buffered_stack x ev rec.




End Handler.
End QaJt.

Module QaGy.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QMe QdS Qa7 Qid QaiV.
Import QaG0 QtP QaJs Qdv QbF QdF QaJt.
Definition mcopy_body:=function_body guestFn_op_mcopy.
Definition mcopy_mark(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end ||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma mcopy_mark_call p:mcopy_mark p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold mcopy_mark;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E & _) & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition mcopy_helpers:=Eval vm_compute in grow_preparation 16(source_callees mcopy_body).
Definition mcopy_member:=Qb5.member_name mcopy_helpers.


Example mcopy_scope:forallb(excluded_entry mcopy_mark mcopy_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)mcopy_member)(functions guestAst)=true /\excludes_site(fun _=>false)mcopy_member mcopy_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP guest_table(strlit "op_mcopy")=Some([],(mcopy_body,One)).
Proof. vm_compute;reflexivity. Qed.
End QaGy.

Module QaJu.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QMe QdS Qa7 Qid QaiV.
Import QaG0 QtP QaJs Qdv QbF QdF QaJt.
Import QaGy QaW.

Definition mcopy_temporary_scope : prog 64 :=
(DecCall (strlit "mark") One (strlit "heap_mark") []
(DecCall (strlit "tmp") One (strlit "alloc") [(Var Local (strlit "n"))]
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Var Local (strlit "tmp")); (Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "s"))]); (Var Local (strlit "n"))])
(Seq
(Call (Some (None, ( None))) (strlit "memcpy") [(Op asm.Add [(panLang.Load One (Op asm.Add [(Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (Var Local (strlit "d"))]); (Var Local (strlit "tmp")); (Var Local (strlit "n"))])
(Call (Some (None, ( None))) (strlit "heap_release") [(Var Local (strlit "mark"))]))))).
Definition mcopy_temporary_site(p:prog 64):=match p with
|DecCall name _ f [] _=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=mcopy_temporary_scope)
|_=>false end.
Lemma mcopy_temporary_site_exact p:mcopy_temporary_site p=true ->p=mcopy_temporary_scope.
Proof. unfold mcopy_temporary_site;destruct p;try discriminate;match goal with |-context[match ?es with []=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.
End QaJu.

Module Qaf3.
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

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->post s ->post t.
Lemma discard_flow f args (s t:state 64 F) r:
(forall b ls sh o u,QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
finish_or_error o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|injection E as <- <-];exact(same u (set_locals(locals s)u) eq_refl (Fn _ _ _ _ _ Enter B I)).
- injection E as <- <-;match goal with |-post ?endp=>exact(same u endp eq_refl (Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma binding_flow key sh f args tail (s t:state 64 F) r:
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->launch_flow o ->post z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->launch_flow r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-post ?endp=>exact(same z endp eq_refl (Tail v u z o B Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-post ?endp=>exact(same u endp eq_refl (Raised exn u B))end.
Qed.
End local_rules.
End Qaf3.

Module Q1d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QpK Qr6 QcW QhR QcJ QjX QQ QG QN QT Qak Qav QJ Qad Qae.
Open Scope N_scope.
Definition blob_price_binding(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma initialized_blob_observer:
digit_observer_checked blob_price_binding=true /\blob_price_binding blob_price_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_blob_words input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
digit_workspace_before start pl ->reached QG.entry_call start blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct initialized_blob_observer as(Checked & Mark).
destruct(reached_digit_workspace start en blob_price_binding blob_price_body M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) Checked Mark At)as(ws & Heap & Name & _).
apply(blob_price_high_words start en t ws rv M At Name Run).
exact(N.le_trans _ _ _ (Dig ws Heap) Above).
Qed.
End Q1d.

Module Q50.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Lemma bank_pc_store {F}(origin s t:state 64 F)ev rec a e r:
frame_record ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
bank_words origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->bank_words origin t ev rec.
Proof.
intros Fr Gap A Width ((St & Bank & Rc) & Old) E;destruct St as(V & Cur & Empty & Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
assert(Fields:forall i,8<=i<=232 ->gas_cell t ev i=gas_cell s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,record_observation ev rec a ->memory t a=memory s a).
{ intros a0 [(i & L & ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.

Lemma bank_regions {F} root(start origin:state 64 F)ev rec (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall p,leaf p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start (fun x=>bank_words origin x ev rec) p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>bank_words origin x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data origin x y ev rec Eq)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At (L & Seen) Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(executing_stack_phrase q x y ev rec fuel r Old Mx Fr (proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(stack_phrase_cells q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(bank_words_data origin x z ev rec Eq L).
+ refine(checked_function_invocation root start P T stack_effect _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At (L & Seen) Enter E Flow;split.
* exact(executing_stack_writer root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
* intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) q fn argv Eff Call x body ls rt r z At (conj L(Seen a W)) Enter E Flow)).
Qed.
Theorem jump_bank_body {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(bank_regions _ s origin ev rec jump_dest_write 2 M Fr Gap _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(bank_pc_store origin x y ev rec _ _ res Fr Gap (gas_address_eval x _ ev 0 (proj1(proj1(proj1 Live)))) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Q50.

Module QLw.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Theorem jump_frame_banks {F} conditional(s t:state 64 F)ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _ (fun x=>bank_words s x ev rec) r Route Look eq_refl M
(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_bank_body conditional s (set_locals FEMPTY(dec_clock en)) u ev rec o M Fr Gap
(conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(jump_byte conditional)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
End QLw.

Module QFk.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import Qx5 QuO QeB QoS Qu2 Qtr QvY Qdl.
Import QkP QLw Qqn QiD.
Definition after_jump_bank_cases {F}(s t:state 64 F) k:=cleanup_step s t k \/
exists pc (b:word 8),eval s(gas_load(strlit "ev")0)=Some pc /\
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) /\
extended_bank_byte(w2n b)=false /\w2n b<>86 /\w2n b<>87.



Lemma fetched_byte_agrees {F}(s:state 64 F) pc pc' (b b':word 8):
eval s(gas_load(strlit "ev")0)=Some pc ->eval s(gas_load(strlit "ev")0)=Some pc' ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
eval(frame_call_state(before_selection s)pc')frame_opcode_fetch=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as <-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in *;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma jump_step_observations {F}(s t:state 64 F) ev rec k:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k ->after_jump_bank_cases s t k \/bank_words s t ev rec.
Proof.
intros M Fr Gap L Run Work [Clean|(pc & b & Pc & Fetch & Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(frame_iteration_split s t k (proj1 M) Run Work)as[Clean|(p & u & byte & j & P & B & Call & W & End & Cost)];[left;now left|].
all:right;pose proof(fetched_byte_agrees s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(frame_call_state(before_selection s)p)frame_opcode_fetch=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite <-Eq in B;first[rewrite Plain in B;pose proof(jump_frame_banks false _ u ev rec B M Fr Gap L Call)as Live|
rewrite Cond in B;pose proof(jump_frame_banks true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(bank_words_data s u t ev rec(f_equal (@memory_globals F)End)Live).
Qed.
End QFk.

Module Q4h.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import QFk QbD QhV Q50.
Lemma scratch_frame_slots {F}(s t:state 64 F) ev:
frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i.
Proof. intros (Lo & Hi & _) Keep i H;apply Keep;rewrite frame_slot_offset;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem scratch_frame_bank {F}(origin s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
bank_words origin s ev rec ->bank_words origin t ev rec.
Proof.
intros Fr Gap G Keep (((V & Cur & Empty & Stack) & Bank & Rc) & Old).
destruct Rc as(ev' & rec' & E0 & C0 & _ & Low & _ & Tag);unfold active_child in *;rewrite V in E0;injection E0 as <-;rewrite Cur in C0;injection C0 as <-.
pose proof(scratch_frame_slots s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->gas_cell t rec i=gas_cell s rec i)by(intros;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold active_child;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i & I & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma scratch_frame_spendable {F}(s t:state 64 F)ev:frame_record ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,QbD.cell_nat;rewrite !(scratch_frame_slots s t ev Fr Keep) by lia;reflexivity. Qed.
End Q4h.

Module QahE.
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
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qaj QeK Qiu Qa4 QiA QiG Qeg QY QZ.
Import Qwz QBf Qgc Qg1.
Import Q1u Qmy Qef QdP Qaq Qa8.
Import Qag Qc7 Qbz Qel Qcq QiU QbE Qir.
Import QbD QhV QhH Qec.
Lemma push_spendable {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite frame_slot_offset by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->away_stack_fields ev(ev+n2w i)%w).
{ intros i I j [<-|[<-|[<-|[]]]] E;apply offset_equal in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->gas_cell t ev i=gas_cell s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold gas_cell;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) _ ltac:(rewrite Off by exact I;lia) (Free i I)).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);unfold gas_cell;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,QbD.cell_nat;now rewrite !Slots by auto.
Qed.
End QahE.

Module QRg.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx QY QN QT QU QcY QaT Qac QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import Qaj Qta QhH Qaq Qa8 QaK.
Local Opaque evaluate guest_table.
Lemma charge_spendable {F}(s t:state 64 F) ev amount rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "amount")amount ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(gas_cell s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(scalar_frame_access _ _ _ M Fr);[lia|reflexivity]).
destruct(charge_gas_debit s t ev before amount rv Ev Amt (frame_slot_read _ ev _ _ Ev D R) Run)as(after & A & Used).
destruct(charge_gas_frame s t ev rv Ev Run)as(G & W).
assert(Keep:gas_cell t ev 192=gas_cell s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,QbD.cell_nat;rewrite Keep,R;change(gas_cell t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma advance_spendable {F}(s t:state 64 F) ev rv:
active_child s ev ->evaluate(function_body guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,QbD.cell_nat,gas_cell.
rewrite(proj1(pc_add_keeps_gas s t ev rv Ev Run)).
rewrite(proj1(pc_add_keeps_slot s t ev rv 192 ltac:(vm_compute;reflexivity) ltac:(discriminate) Ev Run));reflexivity.
Qed.
End QRg.

Module QPs.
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
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qxl QahE QRg QhV QbD Qa8 Qiu QeK QjC Qta.
Definition neutral_stack_call f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma neutral_stack_invocation {F} root(start:state 64 F) ev rec amount:
mapped start ->frame_record ev ->forall site f args,neutral_stack_call f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>startup_stack x ev rec /\spendable x ev=amount) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit (St & Bal) Enter Body Good.
apply existsb_exists in Check as(k & Member & Id);apply bool_decide_spec in Id;subst k.
assert(Effect:stack_effect f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:startup_stack z ev rec).
{ exact(proj1(stack_call_catalog_observation root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Good)). }
split;[exact Stz|rewrite <-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V & _ & _ & Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_spendable en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv V Read Body)as(_ & _ & Keep).
unfold spendable,QbD.cell_nat,gas_cell;rewrite !Keep by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate).
reflexivity.
+ pose proof(pop_exception_memory en z tag ex (proj1 Mx) Body)as Eq.
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ exact(advance_spendable en z ev rv V Body).
+ change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_pc_add) eq_refl en z ex (proj1 Mx) Body).
Qed.
Theorem neutral_stack_phrase {F} stmt(s t:state 64 F) ev rec fuel r:
checked_effects(effect_function neutral_stack_call fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\ spendable x ev=spendable s ev).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ (St & Bal);split;[exact(startup_stack_data x y ev rec Eq St)|].
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport neutral_stack_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live eq_refl) Run Flow).
exact(neutral_stack_invocation stmt s ev rec (spendable s ev) M Fr).
Qed.
End QPs.

Module QaiW.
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
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d Qav Qak QcW QhR Qnr Q4h QiD Q50 QPs QhV QbD.
Definition calldata_buffer_head(p:prog 64):=match p with
|DecCall mark _ f [] (DecCall tmp _ g [panLang.Const w] _)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:digit_observer_checked calldata_buffer_head=true /\calldata_buffer_head calldata_suffix=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma calldata_to_push input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start calldata_suffix s ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
exists u z:state 64 HostMemory.HostMemory,mapped u /\globals u=globals s /\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\
evaluate(calldata_push_end,u)=(r,z) /\memory_globals t=memory_globals z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(reached_digit_workspace start s calldata_buffer_head _ M0 (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
(proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws & _ & _ & hp & Hp & _ & Hi).
assert(Buf:exists (x last:state 64 HostMemory.HostMemory),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia].
Qed.
End QaiW.

Module QMi.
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
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qxl QahE QRg QhV QbD Qiu QeK QjC.
Import QPs Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Definition plain_return (q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma plain_return_shape q:plain_return q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition charged_leaf_price fuel p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>if plain_return q then match FLOOKUP guest_table f with
|Some(_,(body,_))=>match first_debit body with
|Some(exist _ (w,tail) _)=>if checked_effects(effect_function neutral_stack_call fuel)tail then Some w else None
|_=>None end|_=>None end else None|_=>None end.
Definition charged_route_price fuel (b:word 8):=match dispatch_route (w2w b:word 64) dispatcher with
|Some(_,Some p)=>charged_leaf_price fuel p|_=>None end.

Lemma literal_call_prefix {F} f arg pc ls sh rest(s t:state 64 F)rv:
code s=guest_table ->lookup_code guest_table f [ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None)) f [panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E |- *;cbn[evaluate_body extra.OPT_MMAP eval]in E |- *;
rewrite C in E |- *;cbn[option.OPTION_BIND]in E |- *;rewrite L in E |- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E |- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma charged_reached_debit {F} root(start:state 64 F) w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,reached root start tail x ->mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start (charge_first(strlit "charge_gas")w tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr (V & Cur & Empty & Stack) Run.
destruct(literal_call_prefix _ _ _ _ _ _ s t rv (proj1 M)(literal_charge_lookup w)Run)as(v & x & Charge & Prefix & End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:has_word en(strlit "amount")w)by(unfold en,has_word;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(charge_spendable en x ev w v M Fr V Amt Charge)as Pay.
destruct(charge_gas_frame en x ev v V Charge)as(G & W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i [8;16;232] ->gas_cell paid ev i=gas_cell s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;
destruct In as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:startup_stack paid ev rec).
{ change(globals paid=globals s)in G;unfold startup_stack,active_child,empty_word in *;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & sp & cap & fp & top & B & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Prefix)) (mapped_preserved _ en _ _ Charge M) Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.

Lemma charged_tail_debit {F} w tail(s t:state 64 F) ev rec rv:
(forall (x u:state 64 F) v,mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(charged_reached_debit (charge_first(strlit "charge_gas")w tail) s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.

Lemma charged_return_body {F} fuel w tail(s t:state 64 F) ev rec rv:
checked_effects(effect_function neutral_stack_call fuel)tail=true ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(charge_first(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply charged_tail_debit;intros x u v M Fr St E.
exact(proj2(neutral_stack_phrase tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.

Theorem charged_route_return {F} fuel b price w(s t:state 64 F) ev rec:
charged_route_price fuel b=Some w ->mapped s ->frame_record ev ->startup_stack s ev rec ->
event_step s t(opcode_returned b price) -> spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack (pc & z & rv & Pc & Fetch & Work & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold charged_route_price in Quote;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Quote.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Route & _);rewrite Route in Run.
unfold charged_leaf_price in Quote;destruct(single_push p)as[[[f [args q]] Shape]|];[|discriminate Quote].
destruct(plain_return q)eqn:RetQ;[|discriminate Quote].
destruct(plain_return_shape _ RetQ)as(a & ->).
destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(first_debit body)as[[[amount tail] Code]|];[|discriminate Quote].
destruct(checked_effects _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(call_then_return _ _ _ _ _ _ Run)as(vs & body' & ls & sh' & v & u & Args & Look & Body & Ret).
assert(C:code en=guest_table)by exact(proj1 M).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(charged_return_body fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn [snd] in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _ <-.
change(spendable(state_frame t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End QMi.

Module QahZ.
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
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qxl QahE QRg QhV QbD Qiu QeK QjC.
Import QPs Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.
Lemma pop_bind_gas_reached {F} root(start:state 64 F) key sh tail(s t:state 64 F) ev rec rv:
reached root start (DecCall key sh (strlit "stack_pop")[] tail)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
reached root start tail x /\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr (V & Cur & Empty & St) Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & _ & Pop & Site & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(stack_pop_placed en mid ev (Some(panSem.Return val)) M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(mapped_preserved _ en _ _ Pop M)|split].
- unfold startup_stack,active_child,empty_word in *;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,QbD.cell_nat,gas_cell;rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold leave_local;repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma pop_bind_gas {F} key sh tail(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(DecCall key sh (strlit "stack_pop")[] tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x /\startup_stack x ev rec /\spendable x ev=spendable s ev /\spendable z ev=spendable t ev /\
evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(pop_bind_gas_reached _ s key sh tail s t ev rec rv (reached_root _ _) M Fr S Run)
as(x & z & Mx & St & B & A & _ & E);exists x,z;auto 7.
Qed.
Definition blobhash_tail:=match function_body guestFn_op_blobhash with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:checked_effects(effect_function neutral_stack_call 3)blobhash_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem blobhash_body_debit {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall (strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (charge_first(strlit "charge_gas")(n2w 3)blobhash_tail),s)=(Some(panSem.Return rv),t))in Run.
destruct(pop_bind_gas _ _ _ s t ev rec rv M Fr Stack Run)as(x & z & Mx & Sx & Before & After & Rest).
rewrite <-Before,<-After;exact(charged_return_body 3 (n2w 3)blobhash_tail x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.

Theorem priced_nullary_event {F} f body (b:word 8) price (s t:state 64 F) fee ev rec:
routed_leaf(w2n b)=Some(nullary_leaf f) ->lookup_code guest_table f (@nil(panSem.v 64))=Some(body,(FEMPTY,One)) ->
(forall (x u:state 64 F) rv,mapped x ->frame_record ev ->startup_stack x ev rec ->
evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->
mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St (pc & z & rv & _ & _ & _ & Run & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(dispatch_route _ _)as[[cost [p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Run.
destruct(nullary_leaf_returns f body en z rv (proj1 M) Fn Run)as(v & u & Body & Mem & G).
specialize(Pay (set_locals FEMPTY(dec_clock en)) u v M Fr St Body);change(spendable(state_frame t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,QbD.cell_nat,gas_cell;rewrite Mem;exact Pay.
Qed.

Example blobhash_route:routed_leaf 73=Some(nullary_leaf(strlit "op_blobhash")) /\
lookup_code guest_table(strlit "op_blobhash")(@nil(panSem.v 64))=Some(function_body guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP guest_table(strlit "op_blobhash")=Some([],(function_body guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem blobhash_event_debit {F}(s t:state 64 F)b price ev rec:
w2n b=73 ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(priced_nullary_event (strlit "op_blobhash") (function_body guestFn_op_blobhash) b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(blobhash_body_debit x u ev rec rv M Fr St Body);lia.
Qed.
End QahZ.

Module Qaiw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qir QdP Qct Qac Qag QQ QG Qbl Qaf QT QN Qaq QZ QY QbM QaK Qeg QbC Qa4 Qea Qel QdZ QcY QU Qao QJ Qpx Qaag QbLR QbQV QbLT QbLS QbWC QbWB QbQW QbHi Qbv6 Q0x QDC QbO QeW QaT QCm Q76 Qc2 Qaj Qht QaB Qc7 Qan QAq.
Import Qbp QbkI Qbz.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QhS QMi QPs QDb QFY Qx9 QhV QbD QahZ QLK Qec.
Definition swap_gas_state {F} ev rec amount(s:state 64 F):=startup_stack s ev rec /\spendable s ev=amount.
Lemma swap_gas_data {F}(s t:state 64 F) ev rec amount:memory_globals t=memory_globals s ->
swap_gas_state ev rec amount s ->swap_gas_state ev rec amount t.
Proof. intros Eq (St & Bal);split;[exact(startup_stack_data s t ev rec Eq St)|].
unfold spendable,QbD.cell_nat,gas_cell;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

Lemma positioned_gas_call {F}(s t:state 64 F) ev rec amount a b i j sp r:
mapped s ->frame_record ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->gas_cell s ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->swap_gas_state ev rec amount s ->evaluate(positioned_swap_call a b,s)=(r,t) ->
launch_flow r ->swap_gas_state ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold positioned_swap_call in E;
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|];apply(swap_gas_data u _ ev rec amount eq_refl).
destruct Live as((Ev & Cur & Empty & base & h & cap & fp & top & B & H & C & Size & Limit & Low & Gap & Rest) & Balance).
rewrite Height in H;injection H as <-.
destruct(swap_positions_memory en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G & W).
assert(Slots:forall i,i<280 ->gas_cell u ev i=gas_cell s ev i).
{ intros k Hi;apply W;right;rewrite frame_slot_offset by(destruct Fr as(_ & Max & _);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+ exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+ unfold spendable,QbD.cell_nat;rewrite !Slots by lia;exact Balance.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(QjC.evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Lemma swap_suffix_gas {F} (exchange:bool)(s t:state 64 F)ev rec v:
mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate((if exchange then exchange_read else swapn_read),s)=(Some(panSem.Return v),t) ->
spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@swap_gas_state F ev rec (spendable s ev)).
assert(Tail:forall stmt x y r,In stmt [extended_swap_end;exchange_branch;exchange_guard] ->
mapped x ->frame_record ev ->P x ->evaluate(stmt,x)=(r,y) ->launch_flow r ->P y).
{ intros stmt x y r In Mx Field (S & B) E Good.
assert(C:checked_effects(effect_function neutral_stack_call 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(neutral_stack_phrase stmt x y ev rec 1 r C Mx Field S E Good)as(Sy & Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(exchange_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)|
refine(swapn_read_preserves ev rec P _ _ Tail _ s t _ M Fr (conj St eq_refl) Body Logic.I)].
all:first[exact(fun x (S:P x)=>proj1 S)|exact(fun x y=>swap_gas_data x y ev rec _)|exact(fun x y a b i j sp r=>positioned_gas_call x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.

Theorem extended_swap_event_debit {F} exchange(s t:state 64 F)b price ev rec:
w2n b=extended_swap_byte exchange ->mapped s ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(extended_swap_route exchange)as((cost & R) & Fn).
apply(priced_nullary_event (extended_swap_name exchange)(extended_swap_body exchange) b price s t 3 ev rec);
[unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(charge_first(strlit "charge_gas")(n2w 3)(if exchange then exchange_read else swapn_read),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(charged_tail_debit (n2w 3)_ x u ev rec rv (fun a z v=>swap_suffix_gas exchange a z ev rec v) M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End Qaiw.

Module QcQQ.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qak QQ Qah QaV Qdc Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QLz QbzJ Qvw Qbr QcL Qbl Qan QJ QmC QpA QbP Qa4.
Definition ancestor_call_mark(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition before_ancestor f:=before_driver_init f &&negb(bool_decide(f=strlit "op_blockhash") || bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry tail_marker ancestor_call_mark before_ancestor)(functions guestAst)=true /\
before_cut tail_marker ancestor_call_mark before_ancestor QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma ancestor_caller_bounds input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:before_cut tail_marker ancestor_call_mark before_ancestor site=false).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(reached_cut _ _ _ (proj1 ancestor_after_init) _ _ _ _ C (proj2 ancestor_after_init) Bad At)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & bs & tab & B & _ & _ & Gap & Fit & _).
exists bs;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ (path_code _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n heap_limit)with scratchStart in Hi;lia].
Qed.
Theorem ancestor_call_scratch input ctxt s0 k x site args p ls rt r z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->calls_here site(strlit "track_ancestor_access")args ->
QJ.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(ancestor_caller_bounds input ctxt s0 k site args x D At Site)as(bs & B & Fit).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D) _ _ At)as C.
assert(Fn:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(off & _ & Of & ->);set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(ancestor_return_frame en z bs off (n2w scratchStart) ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(ancestor_return_frame en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_track_ancestor_access) ltac:(vm_compute;reflexivity) en z _ C Run).
Qed.
End QcQQ.

Module QaqR.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import SourceSemantics.
Import QpK QarM Qaqy Q1d Qr6 QcW QhR Qnr QpA QapI QjC QaP Qak Qav Qah.
Inductive workspace_arithmetic:=divide_words | multiply_mod | add_mod | blob_price.
Definition arithmetic_kernel op:=function_body(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition arithmetic_head(p:prog 64):=match p with
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") || bool_decide(name=strlit "u256_add_carry"))
|Seq (If _ (panLang.Return (panLang.RStruct _)) panLang.Skip) (Dec _ _ (Op _ [Var Global key;_]) _)=>bool_decide(key=workspace_key)
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")
|_=>false end.
Example arithmetic_head_checked:digit_observer_checked arithmetic_head=true.
Proof. vm_compute;reflexivity. Qed.
Lemma arithmetic_head_marks wide:arithmetic_head(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem initialized_arithmetic_scratch input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->finish_or_error r ->
globals t=globals s /\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(reached_digit_workspace start s arithmetic_head _ M (declaration_base _ _ _ D)(declared_workspace_zero _ _ D)
arithmetic_head_checked(arithmetic_head_marks wide) At)as(ws & _ & Ws & hp & _ & Fit & Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(full_globals_sound key _ (preserves_key_sound key 8)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ assert(Fits:w2n ws+640<=w2n a)by(change(w2n heap_limit)with scratchStart in Hi;lia).
destruct wide;[exact(reached_arithmetic_word false start s t ws a rv M At Ws Fits Run)|exact(reached_arithmetic_word true start s t ws a rv M At Ws Fits Run)|exact(reached_addmod_word start s t ws a rv M At Ws Fits Run)|exact(blob_price_high_words start s t ws rv M At Ws Run a Fits)].
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 14)(arithmetic_kernel wide) ltac:(destruct wide;vm_compute;reflexivity) s t _ C Run).
Qed.
End QaqR.

Module QEE.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import SourceSemantics.
Import QcQQ QaqR Q4h Qak Qav Qdm QiD Q50.
Definition workspace_function f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words
else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod
else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition workspace_call f:=bool_decide(f=strlit "track_ancestor_access") || match workspace_function f with Some _=>true|_=>false end.
Lemma workspace_lookup f op:workspace_function f=Some op ->
exists ps rt,FLOOKUP guest_table f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold workspace_function;repeat match goal with |-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;
intro H;injection H as <-;match goal with E:bool_decide(_=_)=true |- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem workspace_call_frame input ctxt s0 k root origin (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root origin ->
(forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->
forall site f args,workspace_call f=true ->calls_here site f args ->preserves_invocation root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold workspace_call in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(ancestor_call_scratch input ctxt s0 k x site args p ls rt r z D (reached_trans _ _ _ _ _ _ Root At)Here Enter E Flow)as(G & W);exact(Transfer x z G W Prior). }
destruct(workspace_function f)as[op|]eqn:Kind;[|discriminate].
destruct(workspace_lookup _ _ Kind)as(ps & sh & Fn).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ (reached_trans _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached QG.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact Enter. }
destruct(initialized_arithmetic_scratch input ctxt s0 k op _ z r D Body E Flow)as(G & W).
exact(Transfer x z G W Prior).
Qed.
Definition arithmetic_bank_call f:=stack_effect f || workspace_call f.
Definition priced_arithmetic_byte op:=opcode_effect_check arithmetic_bank_call 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>priced_arithmetic_byte(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem arithmetic_bank_dispatch input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->priced_arithmetic_byte op=true ->has_word s(strlit "op")op ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(dispatcher,s)=(r,z) ->finish_or_error r ->bank_words s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>bank_words s x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(bank_words_data s x y ev rec Eq)).
refine(checked_opcode_effects dispatcher s P T arithmetic_bank_call _ Ms 5 op s z r Check Arg (reached_root _ _) (conj Live(fun _ _=>eq_refl)) Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit (Placed & Seen) Entry Body Good0;split.
+ exact(executing_stack_writer dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+ intros a W;exact(proj2(stack_writer_cell dispatcher s ev rec a (memory s a) Ms Fr Gap (proj1 W) site f args Eff Here x body ls rt o y Visit (conj Placed(Seen a W)) Entry Body Good0)).
- exact(workspace_call_frame input ctxt s0 k dispatcher s P D At (fun x z=>scratch_frame_bank s x z ev rec Fr Gap) site f args Ws Here).
Qed.
End QEE.

Module QaiJ.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import SourceSemantics.
Import QEE Q4h Qak Qav QPs QhV QbD Qaiw QMi QahZ QhS.
Definition workspace_suffix:=invariant_check (checked_effects(effect_function neutral_stack_call 2))(effect_function workspace_call 5).
Lemma workspace_suffix_gas input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->workspace_suffix p=true ->frame_record ev ->startup_stack s ev rec ->
evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(swap_gas_data x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x y ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x y ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(framed_invariant_check p s P T _ _ _ (checked_function_invocation p s P T workspace_call (workspace_call_frame input ctxt s0 k p s P D At W) Ms 5) Ms p Check s _ t (reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit (St & Bal) E Flow;destruct(neutral_stack_phrase q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A & B);split;[exact A|congruence].
Qed.

Definition pop_prefix(p:prog 64):option {ksq:varname*shape*prog 64 | p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=
match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with
|DecCall k sh f [] tail=>match decide(f=strlit "stack_pop")with
|left E=>Some(exist _ (k,sh,tail)(f_equal(fun name=>DecCall k sh name [] tail) E))|right _=>None end
|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match first_debit p with
|Some(exist _ (w,tail) _)=>if workspace_suffix tail then Some w else None
|None=>match depth,pop_prefix p with S n,Some(exist _ (_,tail) _)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem workspace_charge_sound input ctxt s0 k depth:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall p s t v ev rec fee,reached QG.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
frame_record ev ->startup_stack s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;
pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;
destruct(first_debit p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(workspace_suffix tail)eqn:Neutral;[|discriminate Check];injection Check as <-;subst p;
refine(charged_reached_debit _ start w tail s t ev rec v _ At Ms Fr St Run);
intros x u rv Reach _ Fm Sx E;exact(workspace_suffix_gas input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(pop_prefix p)as[[[[key sh] tail] Shape]|];[|discriminate Check];subst p.
destruct(pop_bind_gas_reached _ start key sh tail s t ev rec v At Ms Fr St Run)as(x & z & Mx & Sx & Before & After & Reach & Body).
rewrite <-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End QaiJ.

Module QHO.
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
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d Qav Qak QcW QhR Qnr Q4h QiD QPs QhV QbD.
Import QaiW Qbt Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Q50 Qbf QhS.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.

Definition calldata_after_fee:=match function_body guestFn_op_calldataload with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.

Lemma calldata_after_rule input ctxt s0 k (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall u z r,mapped u ->P u ->evaluate(calldata_push_end,u)=(r,z) ->finish_or_error r ->P z) ->
preserves_phrase QG.entry_call start P calldata_after_fee.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply preserves_decl;[exact Same|].
apply preserves_bound_call;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs & _ & Look & _);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(arithmetic_reader_sound 5 (strlit "sat_word") eq_refl vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) Run)|exact Px].
- change(preserves_phrase QG.entry_call start P calldata_suffix).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(calldata_to_push input ctxt s0 k x y (Some o) D At Run Flow)as(u & z & Mu & Gu & Wu & Push & End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import Qrb Qnw QhB QFX QiD QeR QafI Qea Qel QaiJ.
Lemma banked_stack_invocation {F} root(start origin:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>bank_words origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit (Placed & Seen) Entry Body Good;split.
- exact(executing_stack_writer root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(stack_writer_cell root start ev rec a (memory origin a) M Fr Gap (proj1 W) site f args Eff Here x body ls rt r y Visit (conj Placed(Seen a W)) Entry Body Good)).
Qed.
Lemma calldata_bank_body input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase QG.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase QG.entry_call start P p).
{ intros p Ch. apply(bank_regions _ start origin ev rec (fun _=>false) 2 M Fr Gap ltac:(intros q H;discriminate H)).
apply checked_leaf_node;exact Ch. }
apply preserves_bound_call;[exact(fun s t=>bank_words_data origin s t ev rec)| |].
- apply(banked_stack_invocation _ start origin ev rec _ (strlit "stack_pop") [] M Fr Gap eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D (fun x y=>bank_words_data origin x y ev rec) (fun x y=>scratch_frame_bank origin x y ev rec Fr Gap) _).
intros u z r Mu Seen Push Good;apply(bank_regions _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H) calldata_push_end ltac:(apply checked_leaf_node;vm_compute;reflexivity) u r z(reached_root _ _) Seen Push).
* destruct r;exact Good ||contradiction.
Qed.

Lemma calldata_gas_body input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_op_calldataload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=charge_first(strlit "charge_gas")(n2w 3)calldata_after_fee).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(pop_bind_gas_reached _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(charged_reached_debit _ start (n2w 3) calldata_after_fee x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x1 x2 ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x1 x2 ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(calldata_after_rule input ctxt s0 k P D (fun x z=>swap_gas_data x z _ _ _) Scratch _ y _ u Reach (conj Sy eq_refl) End I)).
intros w last r Mw (Sw & Bal) Push Good;assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct(neutral_stack_phrase calldata_push_end w last ev rec 2 r ltac:(vm_compute;reflexivity) Mw Fr Sw Push Flow)as(A & B);split;[exact A|congruence].
Qed.
End QHO.

Module QsE.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Lemma frame_call_banked {F}(s t:state 64 F)ev rec op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->bank_words s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(grade & W).
destruct(frame_call_execution s t op grade (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Keep);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ exact(executing_stack_data u t ev rec(f_equal (@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+ intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Keep a Watch)).
Qed.
Theorem arithmetic_frame_banks input ctxt s0 k (s t:state 64 HostMemory.HostMemory)ev rec (op:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->priced_arithmetic_byte op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
bank_words s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t op (proj1 M) Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->bank_words s z ev rec).
{ intros z r Run Good;exact(arithmetic_bank_dispatch input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(frame_call_banked s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End QsE.

Module Qsz.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QeN Qac QbQ.
Import QcY QL2 QaZ.
Import Qbf Qfm.
Lemma cleanup_actual_cost {F}(s t:state 64 F) k other:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t other ->cleanup_step s t k.
Proof.
intros C E W (w & end_ & cost & Selected & Yes & _).
destruct(scoped_step_work _ _ _ _ _ _ _ E W)as(v & fin & b & [= <-] & Body & B & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body B)as(mid & j & h & Sel & J & Finish & H & ->).
change(evaluate(frame_step_select,before_selection s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as <-.
destruct(frame_step_selection _ _ _ Sel J)as[(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:has_word u(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(frame_call_preserves_done(frame_call_state(before_selection s)pc)u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with has_word ?last _ _=>assert(Dl:has_word last(strlit "done")(n2w 0))end.
{ unfold leave_local,has_word;cbn [set_locals set_var locals res_var].
repeat match goal with |- context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold has_word in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End Qsz.

Module QrD.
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
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.

Import QaT QHI Qcu.
Import QeN Qac.
Import QcY QL2 QaZ.
Import Qbf QmZ.
Import QiR QJ Qaa QbQ Qba.
Import QBs.
Import Qsz Qfm.
Lemma reached_iteration_dispatch {F} root(start s t:state 64 F) k pc:
code s=guest_table ->reached root start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->~cleanup_step s t k ->
eval s(gas_load(strlit "ev")0)=Some pc ->
reached root start frame_dispatch_call(frame_call_state(before_selection s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(step_decl_path _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(seq_done _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start frame_step_select(before_selection s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(selector_launch_path _ _ _ _ Visit Left)as[(D & Data)|(p & u & P0 & Path & Call & End)].
- exfalso;apply Other;destruct(source_work_total statement_steps frame_finish_select mid)as(j & Cost).
apply(cleanup_actual_cost s _ k (12+j) C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(gas_load(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as <-;exact Path.
Qed.
End QrD.

Module Qah0.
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
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qct Qlp.
Import Qrb Qnw QiD QhB QnS QnF QRS Qbl QeP.
Import SourceSemantics.
Import QaiJ QEE QrD Qfm Qec QcY QRg QhV QbD Qpx QhS QJ0 QQF QFu QmC Qug Qav Qak Qdk Qau.
Definition arithmetic_decl(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition arithmetic_name(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition arithmetic_fee(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma arithmetic_byte_checked n:In n [4;5;6;7;8;9;74;64] ->
(exists cost,dispatch_route(n2w n)dispatcher=Some(cost,Some(nullary_leaf(arithmetic_name n)))) /\
FLOOKUP guest_table(arithmetic_name n)=Some([],(function_body(arithmetic_decl n),One)) /\
workspace_charge_quote 3(function_body(arithmetic_decl n))=Some(arithmetic_fee n) /\ 1<=w2n(arithmetic_fee n).
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity || discriminate]].
Qed.

Lemma reached_nullary_return {F} root(start s t:state 64 F) f body rv:
code s=guest_table ->FLOOKUP guest_table f=Some([],(body,One)) ->reached root start(nullary_leaf f)s ->
evaluate(nullary_leaf f,s)=(Some(panSem.Return rv),t) ->
reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(nullary_lookup _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (panLang.Call(Some(None,None)) f [])eq_refl)Run)as(u & Call & _).
exact(normal_call_has_clock _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:QJ.entry_call s f [] body FEMPTY One)by(exists [];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.

Lemma initialized_nullary_debit input ctxt s0 k (b:word 8) price s t j ev rec f p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
(exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(p,One)) ->
(forall x u rv,reached QG.entry_call start p x ->mapped x ->startup_stack x ev rec ->
evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other (cost & R) Fn Pay Fr St (pc & z & rv & Pc & Fetch & Grade & Body & End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(reached_iteration_dispatch _ start s t j pc (proj1 Ms) At Run Work Other Pc)as Caller.
destruct(frame_iteration_split s t j (proj1 Ms) Run Work)as[Clean|(pc2 & u & byte & h & P0 & B0 & Call & _)];[contradiction|].
rewrite Pc in P0;injection P0 as <-;set(a:=frame_call_state(before_selection s)pc)in *;set(en:=dispatch_entry a(w2w b))in *.
pose proof(reached_dispatch_entry _ start a u (w2w b)(proj1 Ms) Caller Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
pose proof(reached_nullary_return _ start en z _ _ rv (proj1 Ms) Fn Leaf Body)as Inner.
destruct(nullary_leaf_returns _ _ en z rv (proj1 Ms) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(state_frame t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,QbD.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.
Theorem reached_arithmetic_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
In(w2n b)[4;5;6;7;8;9;74;64] ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(arithmetic_byte_checked _ Member)as(Route & Fn & Quote & Pos).
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(workspace_charge_sound input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End Qah0.

Module QFZ.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QHO QsE Qah0 QhS Qug QFu QhV.
Example calldata_nullary_route:
(exists cost,dispatch_route(n2w 53)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))) /\
FLOOKUP guest_table(strlit "op_calldataload")=Some([],(function_body guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Lemma nullary_leaf_clock {F}(s t:state 64 F) f r:evaluate(nullary_leaf f,s)=(r,t) ->finish_or_error r ->clock s<>0.
Proof.
intros Run Good Zero;unfold nullary_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f [])as[[p [ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as <- <-;contradiction.
Qed.

Import Qbt.
Theorem initialized_nullary_bank input ctxt s0 k s t ev rec (op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase QG.entry_call start(fun x=>bank_words s x ev rec)body ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start (cost & R) Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _ (proj1 M) Root Fetch Call)as Dispatch.
apply(frame_call_banked s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite (proj1 (M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r (ex_intro _ cost R) Lookup eq_refl M (fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside (conj Live(fun _ _=>eq_refl)) Body);destruct o;exact Flow ||contradiction.
Qed.
Theorem calldata_frame_bank input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R & Fn).
intros Site Fetch M Fr Gap;exact(initialized_nullary_bank input ctxt s0 k s t ev rec _ _ _ D R Fn (calldata_bank_body input ctxt s0 k s ev rec D Fr Gap) Site Fetch M Fr Gap).
Qed.
Theorem reached_calldata_gas input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_iteration s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some j ->~cleanup_step s t j ->
w2n b=53 ->frame_record ev ->startup_stack s ev rec ->event_step s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route & Fn).
assert(R:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_calldataload")))).
{ change(w2w b:word 64)with (n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(initialized_nullary_debit input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(calldata_gas_body input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QFZ.

Module Q97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk ProtectedGlobal QbK Qae Qaa.
Import QeH.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5.
Import QdZ Qiv QbM Qjn QbC Qag.
Import Qir QiU Qht.

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.
Import QH2 Qmy Qwz Q1u QBf Qg1.
Import Qqd QacR QIP QAk QdP Qeg.
Import QvO.
Import Qld.
Import Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.

Import QIi Qwk.
Import Qkd QbD Qfc QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QFY Qqn QjC Qnb QEW.
Import Qada Qaag.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qr5 QnF.
Import Qrb QnS QbE.
Import QhB Qnw QiZ.
Import Qa9 QQ Qam Qro QpQ QGD QcQ QaP Qad.
Import Qa1 QhS QQF QSW QTi Qah Qct Q3l QDa QapZ QCm QuD Qfm QcY QTC.
Import Qdm Qea Qx9 QiD QIY.
Import Qh3 Qee Qff Qjt QfD QaT QaF QaN QpN.
Import Qiy QLC QIr QKk Qhf Qi0 Qih.
Open Scope N_scope.

Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64) tail l (x:state 64 F):=xinv ev rec tail l x /\segQ Q x ev.

Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F) ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab & keys & nodes & ord & cap & T & K & N & O & C & R);apply Sq.
unfold gas_cell in *;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold gas_cell;auto 10.
Qed.

Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack ((ev,rec)::tail) ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X & S);exact(conj(xinv_data x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.

 
Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F) ev tab:
gas_cell s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(relocated_back_five s t ev tab b len T K Kh R)). Qed.

 
Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F) ev rec:
full_packet s ev rec ->frame_record ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & T & _ &(O1 & O2 & O3 & O4 & O5) & _)Fr Keep.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.

Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F) root stack ev rec tail l fuel rr:
nested_frames root stack ((ev,rec)::tail) ->checked_effects(effect_function stack_effect fuel)stmt=true ->mapped x ->
xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->launch_flow rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx & Sq) E Good;split;[exact(xinv_phrase stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F) root stack ev rec tail l exn:
mapped z ->nested_frames root stack ((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(frame_error_call,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz & Sq) Er Handler;split;[exact(xinv_caught z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(caught_handler_body z t exn (proj1 Mz) Er Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock z))in *.
pose proof Lz as(Sz & Pz & _ & _).
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
pose proof(executing_stack_floor z ev rec Sz)as Rlow.
destruct(packet_hp z ev rec tail Pz)as(hpz & Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_ & Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live & Sq) Run Good.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(Ls & Ps & Pl & L88).
pose proof(executing_stack_floor s ev rec Ls)as Low.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n heap_limit)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act & Tl & _).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->relocated_segment s p b len ->forall a,contained_word b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:pair_packet s p q)by(destruct In as[E|In];[injection E as <- <-;exact(full_pair s ev rec Act)|exact(full_pair s p q(Tl p q In))]).
destruct(reserved_allocated s p q b len a Pp Rs Cw)as(h & H & Lo2 & _).
rewrite Hp in H;injection H as <-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(packet_state_frame s u root stack ev rec tail hp N Ps Hp (mapped_addrs s u M Mu)).
+ intros low L;unfold allocated_through in *;rewrite Gl;exact L.
+ intros a A;apply KeepU;right;lia.
+ exact Seg.
- intros b0 c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold gas_cell;rewrite Fk by lia;exact L88. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q immediate_push_end u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N (eq_trans End Last));[|exact Lz].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Tail Mu)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Good).
- pose proof(xinv_phraseQ Q (push_charge nbytes) s u root stack ev rec tail l 1 _ N (push_charge_checked nbytes) M Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r (mapped_preserved _ _ _ _ E M) N (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop) b (s t:state 64 F) root stack ev rec tail l hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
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
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Body M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import QacR QDb.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop) b(s t:state 64 F) root stack ev rec tail l r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(swap_dispatch_invariant_mem ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx & _) & _);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx & Px & Plx & Lx) & Sq) E.
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
destruct(swap_positions_executing x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy & _).
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h & c & fp & top & B & Hh & C & Size & Limit & Floor & Fit & Top & Fpt & Lo & Order & End).
rewrite H in Hh;injection Hh as <-.
destruct(swap_positions_memory x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G & Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold outside_interval;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py & Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+ unfold gas_cell in *;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l b:
144<=b<=159 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=dispatch_entry s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F) root stack ev rec tail l i j sp rv:
nested_frames root stack ((ev,rec)::tail) ->mapped x ->has_word x(strlit "i")i ->has_word x(strlit "j")j ->
gas_cell x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->
evaluate(function_body guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0 & Sq) E;split;[exact(xinv_positions x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx & Px & Plx & Lx).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
assert(Bk:forall b1 c1,gas_cell x ev 8=panSem.Word b1 ->gas_cell x ev 232=panSem.Word c1 ->
(forall l',gas_cell x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as <-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack ((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->launch_flow r ->
xinvQ Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(xinvQ_data Q u(set_locals(locals s)u) root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.

Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop) exchange(s t:state 64 F) root stack ev rec tail l:
eval s frame_opcode_fetch=Some(ValWord(n2w(extended_swap_byte exchange))) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(en:=dispatch_entry s(n2w(extended_swap_byte exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(extended_swap_route exchange)as(Route & Look).
apply(nullary_catalog_dispatch_mem en z _ _ _ (xinvQ Q ev rec tail l) r Route Look eq_refl M
(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in *.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(op_exchange_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)|
refine(op_swapn_preserves_mem ev rec (xinvQ Q ev rec tail l) _ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x (w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w(extended_swap_byte exchange)) k (proj1 M) Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F) root stack ev rec tail l hp b:
extended_bank_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack ((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinvQ Q ev rec tail l s ->evaluate(frame_dispatch_call,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+ exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+ exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+ apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
* exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Q97.

Module QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import Qct Q2Q Q2R Qae Qad Qel.
Import QHu Qqn Q22 Qx9.
Import QKt Qaj QOz Qug Q6u Q6d.
Import QrS.
Import QaQ Qer Qhf QpR Qbk Qlp QaT.

 
Lemma placed_runtime {F}(a out:state 64 F) ev rec(op:word 8) bs tx msg fence first owns:
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
evaluate(frame_dispatch_call,a)=(None,out) ->
runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns /\
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
destruct(priced_dispatch_footprint a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_ & K & W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(reserved_tables_across_older_frame a out bs tx msg fence first h h owns Rt H);
[unfold heap_ptr_at in *;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.

 



Import QiD Qx9 QpN Q97 QKk Qiy Qnw QiZ QhB Qih Ql7 QcQ Qro QuD Qh3 Qdm Qi0.
Lemma bank_priced(op:word 8):extended_bank_byte(w2n op)=true ->priced_stack_opcode op.
Proof.
intros C;unfold priced_stack_opcode;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right;
[exists false|exists true];exact A.
- unfold swap_byte_check in Old;apply orb_true_iff in Old as[Swap|Placed].
+ apply andb_true_iff in Swap as(Lo & Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+ unfold placed_byte_check in Placed;apply orb_true_iff in Placed as[Imm|Static].
* apply andb_true_iff in Imm as(A & B);apply N.leb_le in A,B;right;left;lia.
* left;exact Static.
Qed.

 
Theorem placed_reserved {F}(a out:state 64 F) root stack ev rec tail l hp(op:word 8) bs tx msg fence first:
extended_bank_byte(w2n op)=true ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(placed_runtime a out ev rec op bs tx msg fence first owns(or_introl(bank_priced op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
assert(Fetch':eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(relocated_segment a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi
(conj Live(fun b len R=>R))Call)as(_ & SqOut).
destruct(extended_bank_byte_frame a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_ & Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl & _).
pose proof(full_pair a p r(Tl p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite frame_slot_offset in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End QwJ.

Module Qlo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Qeg QBI QhC QgV QAS QdP QaI QaB Qa9.
Import asm.
Import lemmas.
Import QgM Qef Q76.
Import Qaok QaoH Qaol QeR QLm Qbq Qax Qame Qb5.
Import QYZ QOz Qaox Qxl Qlp.
Import QiD QRS Qbl QeP.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Qqn QYZ.
Import Qef QJa QKP Qct.
Import QmO QgM.
Import Qr5 QnF QNM QN1.
Import QKX QN7 QKQ QnS Qu2 Qwk.
Import Qks QjJ Qsc QbD Qfc Qbz.
Import QH2 Qnw Qrb Qmy Qwz Q1u QBf Qg1.
Import Qro QTC QIP Qih QpQ Qi0 QGD Qpg QcQ Qxl Qlp QeH Qiv QwD QAk.
Import Q50 QLw Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

 
Definition cellP {F}(x:state 64 F)(ev rec a:word 64) v:=executing_stack_words x ev rec /\bank_apart x ev a /\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F) ev rec a v:memory_globals y=memory_globals x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack & Bank & Record) & Bx & Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qwk.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.

Theorem phrase_cell {F}stmt(s t:state 64 F)ev rec fuel r a v:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(packet_stack_writer stmt s ev rec a v M Fr Gap Cls) M fuel) M stmt Check s r t (reached_root _ _) Live Run Flow).
Qed.

Import QaC.
 
Lemma store_word_other {F}(s t:state 64 F) a e addr r:
eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w & ->).
destruct r as[r|];[|exact(proj2(proj2(stored_word s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;
first[discriminate E|injection E as _ <-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _ <-;reflexivity.
Qed.

 
Theorem jump_body_cell {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->
cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Ba & Old);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(bounded_store_effect _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fields:forall i,8<=i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
* rewrite(store_word_other x y _ _ _ res A Width E a Out);exact Old.
+ intros x res y At L E Good;exact(phrase_cell q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(packet_stack_writer(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Import Qjt QfD QND Qdm.
 
Theorem jump_frame_cell {F} conditional(s t:state 64 F)ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->kept_class ev rec a ->a<>(ev+n2w 0)%w ->handler_outside ev rec a ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_cell conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Import QwJ Qer Qhf QaQ Qiy QIP Qih Qro Ql7 QcQ Qi0 Qh3 QdP.
 
Theorem jump_reserved {F} conditional(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(placed_runtime a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' & _).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
 
assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->
kept_class ev rec x /\x<>(ev+n2w 0)%w /\handler_outside ev rec x /\bank_apart a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K & O & Hd & Ba).
exact(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Theorem active_cells_reserved {F}(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
observed_equal a out ev rec ->
(forall x,scratchStart<=w2n x ->kept_class ev rec x ->x<>(ev+n2w 0)%w ->handler_outside ev rec x ->
bank_apart a ev x ->memory out x=memory a x) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=executing_stack_words x ev rec /\bank_placement x ev rec l /\gas_cell x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F) ev rec l:memory_globals y=memory_globals x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack & Bank & Record) & Pl & L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(ProofBatch0066.Qwk.same_record x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold gas_cell in *;now rewrite Mem].
Qed.

Theorem jump_body_place {F} conditional(s t:state 64 F)ev rec l r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:preserves_phrase(jump_body conditional)s P(jump_body conditional)).
{ refine(framed_invariant_check(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+ intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W & Pl & L88);pose proof W as((Ev & _) & _).
assert(A:eval x(gas_addr(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(gas_address_eval x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(bank_pc_store x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy & _).
assert(Fk:forall i,0<i<=232 ->gas_cell y ev i=gas_cell x ev i)by(intros i I;unfold gas_cell;exact(store_word_other x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
* intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
* rewrite Fk by lia;exact L88.
+ intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W & Pl & L88).
split;[exact(executing_stack_phrase q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(stack_phrase_placement q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A0 & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+ exact(checked_function_invocation(jump_body conditional)s P T stack_effect(placement_stack_writer(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Theorem jump_frame_place {F} conditional(s t:state 64 F)ev rec l:
eval s frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s(n2w(jump_byte conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good;destruct(jump_route_entry conditional)as(Route & Look).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(jump_body_place conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);
destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t(n2w(jump_byte conditional))k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QAk QIr QpQ Ql7.
 
Theorem jump_xinv {F} conditional(a out:state 64 F) root stack ev rec tail l:
eval a frame_opcode_fetch=Some(ValWord(n2w(jump_byte conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct(jump_frame_place conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w(jump_byte conditional)):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:priced_stack_at a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(jump_frame_banks conditional a out ev rec Fetch M Fe Gap Sx Call)as(_ & Obs).
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
 
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x /\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(jump_frame_cell conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(active_cell_shape a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(reserved_allocated a p q b len x(full_pair a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End Qlo.

Module Qdic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmK Qaf QaL Qbu Qb5 Qah Qcm Qf8 Qag QN QT QJ Qjf Qbo QgX QZ Qaq QaU QY QvY QbE.
Open Scope N_scope.
Import Qao Q4V QaF QaN QU Qlm QbVU Qrm Qtr QbD Qid QeC QP9 Quc Qax Qbc Qan QbK QaZ ProtectedGlobal QaW Qbo Qkk QkE QhH Qat Qb6.
Import asm.
Import panLang.
Import QLm Qan Qaj QP9.
Import Qvj Q5u QgW.
Import Qig QaXt Qgf.
Import Parameters.
Theorem expand_protects_scratch_word {F}(s:state 64 F) (ev sp addr:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->
w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
(forall p u args,reached expand_body s p u ->calls_here p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp) ->
table_writes_separate expand_body s addr.
Proof.
intros C Ev Ord Roof Above A32 A40 Bounds.
destruct expand_syntax as(Check & Scalar & Globals);destruct expand_helpers_closed as(Closed & Pure).
apply(direct_writer_footprint expand_slot (fun _ _=>false)(fun f=>alloc_member f||bool_decide(f=strlit "memzero")) _ _ _ Check).
- intros p u f args b ls rt At Site Allow En;pose proof(path_code _ _ C _ _ At)as Cu.
apply orb_true_iff in Allow as[Reader|Zero].
+ pose proof(excluded_body any_store alloc_member Pure u f args b ls rt Cu En Reader)as Safe.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(excluded_reach any_store alloc_member Pure _ (set_locals ls(dec_clock u)) _ st Cu Safe Reach)as Bad;discriminate Bad.
+ apply bool_decide_spec in Zero;subst f;apply(memzero_summary u (strlit "memzero") args b ls rt addr Cu eq_refl En).
intros d n Eval;specialize(Bounds p u args At Site d n Eval);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
- intros a e u dst v At Ok D V;destruct(expand_slot_address a e Ok)as(i & I & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C Globals At))as G.
rewrite(gas_address_eval u _ ev i(eq_trans G Ev))in D;injection D as <-.
destruct(scoped_stores_scalar expand_mark expand_member Closed expand_body FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad) At Ok v V)as(w & ->).
split;[destruct I as[->| ->];assumption|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
End Qdic.

Module Qbbm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmK Qaf QaL Qbu Qb5 Qah Qcm Qf8 Qag QN QT QJ Qjf Qbo QgX QZ Qaq QaU QY QvY QbE.
Open Scope N_scope.
Import Qao Q4V QaF QaN QU Qlm QbVU Qrm Qtr QbD Qid QeC QP9 Quc Qax Qbc Qan QbK QaZ ProtectedGlobal QaW Qbo Qkk QkE QhH Qat Qb6.
Import asm.
Import panLang.
Import QLm Qan Qaj QP9.
Import Qvj Q5u QgW.
Import Qig QaXt Qgf.
Import Parameters.
Import Qdic QRg QbD QhV.

Theorem ordered_expansion_high {F}(s t:state 64 F) ev mem len cap amount fp sp r:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "expand_by")amount ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
w2n ev+280<=scratchEnd ->w2n amount<274877906944 ->evaluate(expand_body,s)=(r,t) ->
forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory t addr=memory s addr.
Proof.
intros C Ev X Mem Len Cap Fp Sp Fit Order Count Before Roof Small Run a High A32 A40.
refine(run_memory_cell expand_body s a C _ (_,s)(reached_root _ _) eq_refl r t Run).
apply(expand_protects_scratch_word s ev sp a C Ev Before Roof High A32 A40).
change scratchEnd with 2965299200 in Roof.
assert(Shape:expand_body=em_shape)by reflexivity.
rewrite Shape;exact(em_zero_dst_ordered s ev mem len cap amount fp sp C Ev X Mem Len Cap Fp Sp Fit Order Count Before ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End Qbbm.

Module QcbH.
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
Theorem memory_charge_debit {F}(s t:state 64 F) rv ev(mem len cap fp sp base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(guest_arenas s ->placed_frame_buffer s ev ->placed_frame_buffer t ev) /\
(guest_arenas s ->guest_arenas t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Run.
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
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
pose proof(charge_spendable gen z2 ev tot v2 (mapped_preserved _ aen z _ Add Mm) Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n gas_ceiling_word)with 18446744073709551615;lia.
- destruct(nonsaturated_add_extent aen z base f (ValWord tot) Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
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
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(ordered_expansion_high een z3 ev mem len cap dl fp sp (Some(panSem.Return v3)) (proj1 Me) E X);
try exact Cr3;try assumption;try (rewrite Ge;assumption);
try (unfold gas_cell;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,QbD.cell_nat,gas_cell;rewrite Mtl,Elast.
change (spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,QbD.cell_nat,gas_cell.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,QbD.cell_nat,gas_cell in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,QbD.cell_nat,gas_cell;lia.
- split.
{ intros Arena Buffer.
apply(buffer_data_transfer z3 t ev).
- unfold memory_globals;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(bounded_expansion_buffer een z3 ev dl v3 fp sp Me Fr E
(globals_give_arenas s een (eq_sym Ge) Arena) _ _ Order Before _ X ltac:(lia) Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(buffer_fields_transfer s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(globals_give_arenas z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(globals_give_arenas s een (eq_sym Ge) Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(expansion_export een z3 key v3 Key (proj1 Me) Cr3);now rewrite Ge.
+ intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
Qed.

Import Qcq QdP QdR QbE.
End QcbH.

Module QaiX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 QcbH Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.
Theorem charge_buffer_stack {F}(s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->startup_stack s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ placed_frame_buffer t ev /\ startup_stack t ev rec.

Proof.
intros M Fr Buf (Ev & Cur & Empty & Stack)
Arena Bs Sa Sz Run.
pose proof Buf as(fp & Fp & Floor & Count & Fit).
destruct Stack as(b0 & h0 & cap & fp' & top & B & H & C & HCap & Limit & Min & Max & Sp & Fp' & _ & Order & Before).
rewrite Fp in Fp';injection Fp' as <-.
destruct(memory_charge_debit s t rv ev (load_table(memory s)ev 24) (load_table(memory s)ev 32)
(load_table(memory s)ev 40) fp top base a b c d h i j k M Fr Ev Bs Sa Sz
(load_cell_word _ _ _) (load_cell_word _ _ _) (load_cell_word _ _ _) Fp Sp Fit Order Count Before Run)
as(Debit & Layouts & Arenas & Keys & Words).
destruct(Arenas Arena)as(hp & fp2 & sp2 & (_ & Fp2 & Sp2) & _ & _ & Floor2 & Order2 & _).
split;[exact Debit|split;[exact(Layouts Arena Buf)|]].
assert(Fields:forall o,List.In o [8;16;232] ->gas_cell t ev o=gas_cell s ev o).
{ intros o Ko;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct Ko as[<-|[<-|[<-|[]]]];apply Words;
first[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold startup_stack,active_child,empty_word in *.
destruct Empty as(ew & Ew).
split;[rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;auto 9);exact Ew.
- rewrite Keys in Sp2 by(cbn;auto 9);rewrite Sp in Sp2;injection Sp2 as <-.
exists b0,h0,cap,fp2,top;rewrite !Fields by(cbn;auto);repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.

Corollary memory_charge_stack {F}(s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->startup_stack s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ startup_stack t ev rec.

Proof.
intros M Fr Buf St Arena B Sa Sz E.
destruct(charge_buffer_stack s t rv ev rec base a b c d h i j k M Fr Buf St Arena B Sa Sz E)as(Debit & _ & Stack);auto.
Qed.
End QaiX.

Module Qdid.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 QcbH Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QaiX QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Theorem returning_charge_bank {F}(origin s t:state 64 F) rv ev rec base a b c d h i j k:
mapped s ->frame_record ev ->placed_frame_buffer s ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->guest_arenas s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\ bank_words origin t ev rec.


Proof.
intros M Fr Buffer Gap ((Stack & Bank & Rc) & Old) Arena Bs Sa Sz Run.
destruct(memory_charge_stack s t rv ev rec base a b c d h i j k M Fr Buffer Stack Arena Bs Sa Sz Run)as(Debit & St).
split;[exact Debit|].
destruct Stack as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
destruct Buffer as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(memory_charge_debit s t rv ev (load_table(memory s)ev 24)(load_table(memory s)ev 32)(load_table(memory s)ev 40)
fp top base a b c d h i j k M Fr V Bs Sa Sz (load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)
Fp Sp Fit Order Count Before Run)as(_ & _ & _ & Keys & Words).
destruct Bank as(base' & capacity & tp & B & C & T & BT & Apart);rewrite Sp in T;injection T as <-.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Watch:forall addr,record_observation ev rec addr ->memory t addr=memory s addr).
{ intros addr Ob;pose proof(observation_outside ev rec addr Gap Ob)as Away;apply Words;
try(apply separated_live_slot;[exact Away|exact Room|lia]).
destruct Ob as[(o & Small & ->)|Far];[rewrite frame_slot_offset by lia|];lia. }
assert(Record:forall o,o<64 ->gas_cell t rec o=gas_cell s rec o).
{ intros o H;apply Watch;left;exists o;auto. }
assert(Operands:forall o,o=8 \/ o=232 ->gas_cell t ev o=gas_cell s ev o).
{ intros o [->| ->];apply Words;first[rewrite frame_slot_offset by lia;lia|
intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by lia;lia]. }
destruct Rc as(ev' & rec' & V' & Cur' & _ & Low & _ & Tag);unfold active_child in V,V';rewrite V in V';injection V' as <-;rewrite Cur in Cur';injection Cur' as <-.
split;[split;[exact St|split]|].
- exists base',capacity,top;rewrite !Operands by auto;rewrite Keys by(cbn;auto 9);auto.
- exists ev,rec;unfold active_child;rewrite !Keys by(cbn;auto 9).
split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite Record by lia|right].
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !Record by lia.
- intros addr Ob;rewrite Watch by exact(proj1 Ob);exact(Old addr Ob).
Qed.
End Qdid.

Module Qaju.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QRr Qjj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qnb.
Import Qqr QjC QjD QxC.
Import Qag Qac Qce Q8A Q3F.
Import QbK7 QPx Qbl.
Lemma arithmetic_error_bind {F} key sh f es q fuel:arithmetic_reader fuel f=true ->
@error_preserves_frame F q ->@error_preserves_frame F (DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E].
destruct(lookup_code _ _ _) as[[b[ls rt]]|] eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s))) as[[r|]z] eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_ && _)%bool in E;[|discriminate E];destruct(evaluate(q,_)) as[o u] eqn:Q in E;injection E as -> <-.
pose proof(Safe (set_var key v(set_locals(locals s)z)) u x (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Q) as End.
exact(eq_trans End (arithmetic_reader_sound fuel f Pure _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B)).
- injection E as -> -> <-;exact(arithmetic_reader_sound fuel f Pure _ _ _ _ L (set_locals ls(dec_clock s)) z _ C B).
Qed.

Lemma gas_error_before_safe_suffix {F} es q:@avoids_evm_error F q ->
@error_preserves_frame F (Seq(Call(Some(None,None))(strlit "charge_gas")es)q).
Proof.
intros Safe s t err C E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Call _ _ _,s))as[[r|]z]eqn:Call.
- injection E as -> <-.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;destruct(extra.OPT_MMAP _ _)as[vs|]in Call;[|discriminate Call].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(evaluate(_,set_locals ls(dec_clock s)))as[[o|]u]eqn:Body in Call;[destruct o|];try discriminate Call.
+ destruct(negb _)in Call;discriminate Call.
+ injection Call as -> -> <-;exact(charge_exception_unchanged (set_locals ls(dec_clock s)) u _ err C Body).
- exfalso;exact(Safe z t err (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) E).
Qed.
Theorem memory_charge_exception_unchanged {F}:@error_preserves_frame F (function_body guestFn_charge_with_memory).
Proof.
apply(arithmetic_error_bind _ _ _ _ _ 12);[vm_compute;reflexivity|].
apply(arithmetic_error_bind _ _ _ _ _ 1);[vm_compute;reflexivity|].
apply gas_error_before_safe_suffix, (evm_error_free_sound _ (@evm_safe_callee_sound F 6));vm_compute;reflexivity.
Qed.
End Qaju.

Module Qaix.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 QcbH Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QaiX QiD QhB QiZ Qnw QnS Qdm QnF Qfc.

Import Qdid Qaju QhF Qab Qe5 QJ Qag Qa4.
Lemma charge_lookup_inputs {F}(s:state 64 F) args p ls rt:
mapped s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
p=function_body guestFn_charge_with_memory /\ exists base a b c d h i j k:word 64,
FLOOKUP ls(strlit "base")=Some(ValWord base) /\
FLOOKUP ls(strlit "start")=Some(call_value a b c d) /\ FLOOKUP ls(strlit "size")=Some(call_value h i j k).
Proof.
intros M (vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,One)=shape_of ?v |- _=>destruct v as[[base]| |];try discriminate H end.
repeat match goal with H:snd(_,quad_shape)=shape_of ?v |- _=>
let a:=fresh "a" in let b:=fresh "b" in let c:=fresh "c" in let d:=fresh "d" in
destruct(shape_is_quad v(eq_sym H))as(a & b & c & d & ->);clear H end.
split;[reflexivity|];do 9 eexists;repeat split;reflexivity.
Qed.
Lemma memory_charge_invocation {F}(origin s t:state 64 F) ev rec args p ls rt r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena Enter Run Flow.
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(proj2(returning_charge_bank origin entry t rv ev rec base a b c d h i j k M Fr Buf Gap Bank Arena Base Start Size Run)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(bank_words_data origin s t ev rec (memory_charge_exception_unchanged entry t ex (proj1 M) Run) Bank).
Qed.
Import Qnc QgD.
Lemma buffered_charge_invocation {F}(s t:state 64 F) ev rec args p ls rt r:
mapped s ->frame_record ev ->buffered_stack s ev rec ->guest_arenas s ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->buffered_stack t ev rec.
Proof.
intros M Fr (St & Buf) Arena Enter Run Flow.
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(en:=set_locals ls(dec_clock s))in Run.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct(charge_buffer_stack en t rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & Layout & Stack);split;assumption.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(buffered_same_data s t ev rec (memory_charge_exception_unchanged en t ex (proj1 M) Run)(conj St Buf)).
Qed.
End Qaix.

Module QJB.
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
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import Qxl QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import QaiX Qcq Qay Qaa5 QdR QbE QPs Qlk QZ QeK.
Definition mload_after_pop:=match function_body guestFn_op_mload with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition mload_after_charge:=match mload_after_pop with Seq _ q=>q|_=>Skip end.
Lemma mload_suffix_neutral:checked_effects(effect_function neutral_stack_call 8)mload_after_charge=true.
Proof. vm_compute;reflexivity. Qed.

Theorem mload_return_debit {F}(s t:state 64 F) ev rec rv:
mapped s ->frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
evaluate(function_body guestFn_op_mload,s)=(Some(panSem.Return rv),t) ->
spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Live Buffer Arena Run.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(Some(panSem.Return rv),t))in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & mid & last & _ & Look & Pop & Body & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct Live as(V & Cur & Empty & St).
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en mid ev sp val V Read Pop)as(G & _ & Cells).
pose proof(stack_pop_placed en mid ev (Some(panSem.Return val)) M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
assert(Gx:globals x=globals s)by exact G.
assert(Sx:startup_stack x ev rec).
{ unfold startup_stack,active_child,empty_word in *;rewrite Gx;auto. }
assert(Ax:guest_arenas x)by exact(globals_give_arenas s x (eq_sym Gx) Arena).
assert(Mx:mapped x)by exact(mapped_preserved _ en _ _ Pop M).
assert(Slots:forall i,List.In i [24;32;40;64;192] ->memory x(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i In;apply Cells;intro Eq;apply offset_equal in Eq;
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try reflexivity;discriminate. }
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx,!Slots by(cbn;auto 8);exact Buffer. }
assert(Bal:spendable x ev=spendable s ev).
{ unfold spendable,QbD.cell_nat,gas_cell;rewrite !Slots by(cbn;auto 8);reflexivity. }
destruct(call_then_return _ _ _ _ _ _ Body)as(args & pc & ls2 & sh & v & post & Args & Lookup & Charge & End).
change(evaluate(mload_after_charge,set_locals(locals x)post)=(Some(panSem.Return rv),last))in End.
cbn[extra.OPT_MMAP eval]in Args;change(locals x)with(locals s |+ (strlit "start",val))in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_ && _)%bool eqn:Ok in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _ (_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,quad_shape)=shape_of val |- _=>destruct(shape_is_quad val(eq_sym H))as(a & b & c & d & ->)end.
lazymatch type of Charge with evaluate(_,?q)=_=>set(entry:=q)in Charge end.
destruct(memory_charge_stack entry post v ev rec (n2w 3) a b c d (n2w 32)(n2w 0)(n2w 0)(n2w 0)
Mx Fr Bx Sx Ax eq_refl eq_refl eq_refl Charge)as(Pay & Placed).
pose proof(neutral_stack_phrase mload_after_charge (set_locals(locals x)post) last ev rec 8 _ mload_suffix_neutral
(mapped_preserved _ entry _ _ Charge Mx) Fr Placed End Logic.I)as(_ & Eq).
change(spendable last ev=spendable post ev)in Eq.
change(spendable post ev+3<=spendable x ev)in Pay.
change(spendable last ev+3<=spendable s ev);lia.
Qed.

Import Qug QhS Qpx.
Theorem mload_event_debit {F}(s t:state 64 F)(b:word 8) price ev rec:
w2n b=81 ->mapped s ->frame_record ev ->startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
event_step s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr St Buf Arena (pc & z & rv & Pc & Fetch & Grade & Body & End).
set(en:=dispatch_entry(frame_call_state(before_selection s)pc)(w2w b))in Body.
assert(Route:exists cost,dispatch_route(w2w b:word 64)dispatcher=Some(cost,Some(nullary_leaf(strlit "op_mload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;vm_compute;eexists;reflexivity. }
destruct Route as(cost & R);destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);rewrite Eq in Body.
assert(Fn:FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)))by(vm_compute;reflexivity).
destruct(nullary_leaf_returns _ _ en z rv (proj1 M) (nullary_lookup _ _ Fn) Body)as(v & last & E & Mem & G).
pose proof(mload_return_debit (set_locals FEMPTY (dec_clock en)) last ev rec v M Fr St Buf Arena E)as Debit.
change(spendable(state_frame t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,QbD.cell_nat,gas_cell;rewrite Mem;exact Debit.
Qed.
End QJB.

Module QI1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d QcW QhR Qnr QPs.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Qbf.
Import QeR QafI Qea Qel QaiJ.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QsE Qah0 QhS Qug QFu QhV.
Import Qbt.
Import QHO QFZ Q4h Qlo Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

 
Lemma calldata_cell_body input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->scratchStart<=w2n a ->
preserves_phrase QG.entry_call start(fun x=>cellP x ev rec a v)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(phrase_cell p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Ba & Old).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(scratch_frame_slots x y ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply preserves_bound_call;[exact Same| |].
- apply(packet_stack_writer _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(phrase_cell calldata_push_end u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good ||contradiction)).
Qed.

Import Qjt QfD QND Qdm Qbt.
 
Theorem nullary_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec(op:word 64) f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase QG.entry_call start(fun x=>cellP x ev rec a(memory s a))body ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Import QwJ Qer Qhf QaQ Qiy QcQ Qh3.
 
Theorem calldata_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
apply(active_cells_reserved a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Rt.
set(op:=(n2w 53):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:priced_stack_at a op)by(left;right;right;right;left;reflexivity).
exact(proj1(placed_runtime a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)).
- exact(proj2(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Out Hand Ba.
exact(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hand(conj Sx(conj Ba eq_refl))Call).
Qed.

Import QwD QpQ Qpg QAk.
 
Lemma active_cell_shape_hp {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
w2n a+8<=w2n hp \/(w2n rec+104<=w2n a /\w2n a<w2n ev /\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;exact H|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;exact H2|right;left;lia].
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Lemma calldata_body_place input ctxt s0 k ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase QG.entry_call start(fun x=>placeP x ev rec l)(function_body guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Same:forall x y,memory_globals y=memory_globals x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase QG.entry_call start P p).
{ intros p Ch x r y At(W & Pl & L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(executing_stack_phrase p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(stack_phrase_placement p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W & Pl & L88).
assert(Sl:forall i,i<=232 ->gas_cell y ev i=gas_cell x ev i)by exact(scratch_frame_slots x y ev Fr K).
split;[exact(proj1(scratch_frame_bank x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply preserves_bound_call;[exact Same| |].
- apply(placement_stack_writer _ start ev rec l M Fr Gap _(strlit "stack_pop")[] eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(calldata_after_rule input ctxt s0 k P D Same Scr _).
intros u z r Mu(W & Pl & L88)Push Good.
assert(Ch:checked_effects(effect_function stack_effect 2)calldata_push_end=true)by(vm_compute;reflexivity).
assert(Fl:launch_flow r)by(destruct r;exact Good ||contradiction).
split;[exact(executing_stack_phrase calldata_push_end u z ev rec 2 r Ch Mu Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Push Fl)|].
exact(stack_phrase_placement calldata_push_end u z ev rec l 2 r Ch Mu Fr Gap W Pl L88 Push Fl).
Qed.

 
Theorem nullary_place input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec l(op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
preserves_phrase QG.entry_call start(fun x=>placeP x ev rec l)body ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import Qro QIr Ql7 Qih QGD.
 
Theorem calldata_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(frame_dispatch_call,a)=(None,out) ->
xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
destruct calldata_nullary_route as(R & Fn).
destruct(nullary_place input ctxt s0 k a out ev rec l _ _ _ D R Fn(calldata_body_place input ctxt s0 k ev rec l D Fe Gap)Site Fetch M Fe Gap
(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & _ & R0 & _).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp & Hp & Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a frame_opcode_fetch=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:priced_stack_at a op)by(left;right;right;right;left;reflexivity).
destruct(priced_dispatch_footprint a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_ & Keys & Wlow).
pose proof(proj2(calldata_frame_bank input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B & S & C & Size & Limit & Lw & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
bank_apart a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:kept_class ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:handler_outside ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(nullary_cell input ctxt s0 k a out ev rec _ _ _ x D R Fn(calldata_cell_body input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(reserved_allocated a p q b len x(full_pair a p q(Tl p q In))Rs Cw)as(h & H & Lo2 & _).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;exact(Wlow x Lo2).
Qed.
End QI1.

Module QaiK.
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
Import Qlp Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import Qxl QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import QaiX Qcq Qay Qaa5 QdR QbE QPs Qlk QZ QeK.

Import Qaix Qaf3 QafI QJB Q50 QHO QiD Qdm QhB QeR.
Definition mload_charge:=match mload_after_pop with Seq p _=>p|_=>Skip end.
Lemma mload_banked_tail {F}(origin x t:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin x ev rec ->
placed_frame_buffer x ev ->guest_arenas x ->
evaluate(mload_after_pop,x)=(r,t) ->launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena E Flow.
change(evaluate(Seq mload_charge mload_after_charge,x)=(r,t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Charge:forall o z,evaluate(mload_charge,x)=(o,z) ->launch_flow o ->bank_words origin z ev rec).
{ intros o z;apply(discard_flow (fun y=>bank_words origin y ev rec)(fun a b=>bank_words_data origin a b ev rec)).
intros b ls sh result u Enter Body Good;exact(memory_charge_invocation origin x u ev rec _ b ls sh result M Fr Gap Bank Buf Arena Enter Body Good). }
destruct(evaluate(mload_charge,x))as[[res|]z]eqn:C in E.
- injection E as <- <-;exact(Charge _ z C Flow).
- pose proof(Charge _ z C I)as Bz;pose proof(mapped_preserved _ x z _ C M)as Mz.
refine(bank_regions mload_after_charge z origin ev rec (fun _=>false) 8 Mz Fr Gap ltac:(intros q H;discriminate H)
mload_after_charge _ z r t (reached_root _ _) Bz E Flow).
apply checked_leaf_node;vm_compute;reflexivity.
Qed.
Theorem mload_banked {F}(origin s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->bank_words origin s ev rec ->
placed_frame_buffer s ev ->guest_arenas s ->evaluate(function_body guestFn_op_mload,s)=(r,t) ->
launch_flow r ->bank_words origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(r,t) ->launch_flow r ->bank_words origin t ev rec).
apply(binding_flow (fun y=>bank_words origin y ev rec)(fun a b=>bank_words_data origin a b ev rec)).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(node:=DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop).
split.
- intros v u z o Pop End Flow.
assert(Bu:bank_words origin u ev rec).
{ exact(banked_stack_invocation node s origin ev rec node (strlit "stack_pop") [] M Fr Gap eq_refl
(conj eq_refl eq_refl) s _ ls rt _ u (reached_root _ _) Bank Enter Pop I). }
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
pose proof(proj1(proj1(proj1 Bank)))as V.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);exact Buf. }
exact(mload_banked_tail origin x z ev rec o (mapped_preserved _ en u _ Pop M) Fr Gap
(bank_words_data origin u x ev rec eq_refl Bu) Bx (globals_give_arenas s x (eq_sym Gx) Arena) End Flow).
- intros ex u Pop;exact(banked_stack_invocation node s origin ev rec node (strlit "stack_pop") [] M Fr Gap eq_refl
(conj eq_refl eq_refl) s _ ls rt _ u (reached_root _ _) Bank Enter Pop eq_refl).
Qed.
End QaiK.

Module Qagh.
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
Import Qa70 Qa5s QabN QaT Qac.
 
Theorem charge_low_debit {F}(s t:state 64 F) rv ev(mem len cap fp sp base:word 64) a b c d h i j k:
mapped s ->frame_record ev ->active_child s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
gas_cell s ev 24=Word mem ->gas_cell s ev 32=Word len ->gas_cell s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
scratchStart<=w2n mem ->guest_arenas s ->
evaluate(function_body guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev /\
(guest_arenas s ->placed_frame_buffer s ev ->placed_frame_buffer t ev) /\
(guest_arenas s ->guest_arenas t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Floor Arena0 Run.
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
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn;reflexivity).
pose proof(charge_spendable gen z2 ev tot v2 (mapped_preserved _ aen z _ Add Mm) Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in *;change(w2n gas_ceiling_word)with 18446744073709551615;lia.
- destruct(nonsaturated_add_extent aen z base f (ValWord tot) Ha Hb Add NE)as(sum & Eq & Ext);injection Eq as <-;lia. }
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
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(ordered_expansion_high een z3 ev mem len cap dl fp sp (Some(panSem.Return v3)) (proj1 Me) E X);
try exact Cr3;try assumption;try (rewrite Ge;assumption);
try (unfold gas_cell;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/ o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z3 addr=memory een addr).
{ pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(dl=n2w 0))as[Z|NZ].
- subst dl;intros addr _;pose proof(zero_expansion_frame een z3 _ X Cr3)as Zf.
change(memory(state_frame z3)addr=memory(state_frame een)addr);rewrite Zf;reflexivity.
- assert(Bm:gas_cell een ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Mem).
assert(Ln:gas_cell een ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Len).
assert(Cp:gas_cell een ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;unfold gas_cell;rewrite Ne by auto;exact Cap).
assert(Sz':has_word een(strlit "expand_by")(n2w(w2n dl)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n dl)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
assert(Ae:guest_arenas een)by exact(globals_give_arenas s een(eq_sym Ge)Arena0).
assert(Fe:FLOOKUP(globals een)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Se:FLOOKUP(globals een)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Ge;exact Sp).
destruct(N.le_gt_cases(w2n len+w2n dl)(w2n cap))as[Within|Grow].
+ assert(Lim:w2n mem+w2n cap<=w2n ev)by lia.
exact(proj1(within_expansion_memory een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)v3 Me Fr E Bm Ln Cp Sz' NZ' Floor Within Lim Cr3)).
+ assert(Safe:w2n len+w2n dl+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(growing_expansion_memory een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)fp sp v3 Me Fr E Ae Bm Ln Cp Sz' NZ' Fe Se Order Before Floor Fit Grow Safe Cr3)). }
destruct(ret_state _ _ _ _ Tail4)as(Mt & Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,QbD.cell_nat,gas_cell;rewrite Mtl,Elast.
change (spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,QbD.cell_nat,gas_cell.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,QbD.cell_nat,gas_cell in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,QbD.cell_nat,gas_cell;lia.
- split.
{ intros Arena Buffer.
apply(buffer_data_transfer z3 t ev).
- unfold memory_globals;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(bounded_expansion_buffer een z3 ev dl v3 fp sp Me Fr E
(globals_give_arenas s een (eq_sym Ge) Arena) _ _ Order Before _ X ltac:(lia) Cr3).
+ now rewrite Ge.
+ now rewrite Ge.
+ apply(buffer_fields_transfer s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(globals_give_arenas z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(globals_give_arenas s een (eq_sym Ge) Arena). }
split.
+ intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(expansion_export een z3 key v3 Key (proj1 Me) Cr3);now rewrite Ge.
+ split.
* intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
* intros addr Small;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Low by exact Small.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
change(memory z2 addr=memory s addr);rewrite Mz2;[now rewrite Mgen| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qagh.

Module QQQ.
Import Base.
Import panSem.
Import Qad QHq QaQ.

Theorem combine_runtime_regions {F}(s:state 64 F)bs tx msg fence first left right:
runtime_tables_owning s bs tx msg fence first left ->
runtime_tables_owning s bs tx msg fence first right ->
runtime_tables_owning s bs tx msg fence first(fun b len=>left b len \/right b len).
Proof.
intros(h & os & fs & ws & H & A & Max & Bs & Tx & Fence & Msg & Top & B & T & O & R & W & Group & Unique & Bounds)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold heap_ptr_at in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(bound_reusable_rows_unique s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(bound_reusable_rows_unique s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(bound_reusable_rows_unique s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _ (or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _ (or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len [I|I];[apply Bounds|apply Bounds'];assumption]].
split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len d size [L|R0] Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)b len d size R0 Seg)].
Qed.
End QQQ.

Module Qb3y.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qak QQ Qah QaV Qdc Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QLz QbzJ Qvw Qbr QcL Qbl Qan QJ QmC QpA QbP Qa4.
Import QdW Qasv QMy Qbv Qbb Qe7 QaP Qcb Q09 Qlr QcS QkR Qbq Qav Qn5 QaG.
Definition tload_tail:=match function_body guestFn_op_tload with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition word_key_binding(p:prog 64):=match p with
|Dec k One (Var Global key) (Seq (panLang.Call _ f [Var Local va;Var Local dest]) _)=>
bool_decide(k=strlit "key") &&bool_decide(key=strlit "evm_key_buf") &&bool_decide(f=strlit "u256_to_be32") &&bool_decide(dest=strlit "key")
|_=>false end.
Definition before_word_key f:=before_driver_init f &&
negb(existsb(fun k=>bool_decide(f=k))(map strlit["op_dispatch";"op_sload";"op_sstore";"op_tload";"op_tstore"])).
Example word_key_after_init:
forallb(cut_entry tail_marker word_key_binding before_word_key)(functions guestAst)=true /\
before_cut tail_marker word_key_binding before_word_key QG.entry_call=true /\
before_cut tail_marker word_key_binding before_word_key tload_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_word_key_regions input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start tload_tail s ->
exists kb sk,FLOOKUP(globals s)evm_key_name=Some(ValWord kb) /\w2n kb+32<=scratchStart /\
w2n sk+52<=scratchStart /\forall p x,reached tload_tail s p x ->FLOOKUP(globals x)sk_key=Some(ValWord sk).
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct word_key_after_init as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
destruct(initialized_block_after_evm_key input ctxt s0 k st D Reach)as(bs & kb & Al & B & Key & Space).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hp & Heap & Hi & base & tab & B0 & _ & _ & Gap & Fit & _).
rewrite B in B0;injection B0 as <-.
destruct(initialized_tail_storage_key start st M (declaration_base _ _ _ D) Reach)as(sk & Sk & hp2 & H2 & SkEnd & Hi2).
change(w2n heap_limit)with scratchStart in Hi,Hi2.
exists kb,sk;split;[rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ s Cs eq_refl From));exact Key|].
split;[lia|split;[lia|]];intros p x At;destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ Keeps _ st _ x Cs Stable (reached_trans _ _ _ _ _ _ From At)));exact Sk.
Qed.
End Qb3y.

Module QcyB.
Import Base Classical.
Import list.
Import alist.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qak QQ Qah QaV Qdc Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import QLz QbzJ Qvw Qbr QcL Qan QJ QmC QpA QbP Qa4.
Import QdW Qasv QMy Qbb Qe7 QaP Qcb Q09 Qav Qn5 QaG.
Import Qao QU QjB Qa7 Qyt QbC Qb3y QcS ProtectedGlobal Qbq Qag Qel Qbl Qea QaZ Qlr Qna QlY QaLZ QhG QkR QjC.
Definition scratch_cells_same {F}(x z:state 64 F):=globals z=globals x /\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Lemma transient_key_scratch {F} root(start:state 64 F) sk x p ls rt args o z:
mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->
forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->
calls_here site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->finish_or_error o ->
scratch_cells_same x z.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in *.
pose proof(path_code _ _ (proj1 M) _ _ Visit)as C.
assert(D:FLOOKUP guest_table(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(function_body guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];eapply called_run || eapply bound_run;exact En]. }
set(P:=scratch_cells_same x).
assert(T:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _ (G & W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:checked_effects skcall(function_body guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(checked_effects_sound root start P T _ _ M _ Ch en o z At (conj eq_refl(fun _ _=>eq_refl)) Run _).
- intros q f argv Selected Calls s b l sh r t Reach (G & W) Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(path_code _ _ (proj1 M) _ _ Reach)as Cs.
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv & _ & Ll & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+ destruct(storage_key_range entry t sk ret Cs (Key q s Reach) ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Body)as(Gl & Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by(right;lia);exact(W a A)].
+ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_sk_make) ltac:(vm_compute;reflexivity) entry t _ Cs Body).
- destruct o;exact Good ||contradiction.
Qed.

Lemma tload_key_window {F}(e u:state 64 F)q args kb:
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach tload_tail e q u ->calls_here q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof. intros G R Here;unfold tload_tail in R;cbn[function_body guestFn_op_tload body]in R;kb_finish R Here G. Qed.
Lemma tload_key_write {F}(e x z:state 64 F) q args p ls rt r kb:
code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach tload_tail e q x ->calls_here q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_cells_same x z.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(tload_key_window e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=guest_table)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Run)as(Gl & W).
split;[exact Gl|intros addr High;apply W;right;lia].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (function_body guestFn_u256_to_be32) ltac:(vm_compute;reflexivity) _ z _ Ce Run).
Qed.
End QcyB.

Module QbW3.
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
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d Qav Qak QcW QhR Qnr Q4h QPs QhV QbD.
Import QaiW Qbt Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Q50 Qbf QhS.
Import Qrb Qnw QhB QFX QiD QeR QafI Qea Qel QaiJ.
Import QHO QcyB Qb3y QaLZ QlY Qa7 Qna Qag Qbq.
Definition transient_tail_call f:=neutral_stack_call f || bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "get_transient_storage").
Example transient_tail_checked:invariant_check neutral_statement transient_tail_call tload_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma transient_tail_rule input ctxt s0 k (P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall x y,scratch_cells_same x y ->P x ->P y) ->
(forall s,mapped s ->forall site f args,neutral_stack_call f=true ->calls_here site f args ->preserves_invocation tload_tail s P site f args) ->
preserves_phrase QG.entry_call start P tload_tail.
Proof.
intros D start Same Scratch Neutral s r z At Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(initialized_word_key_regions input ctxt s0 k s D At)as(kb & sk & Kb & Fit & SkFit & Sk).
refine(checked_lexical_exit tload_tail s P (fun x y H _ _=>Same x y H) transient_tail_call _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+ apply lexical_invocation_from_reached;exact(Neutral s Ms site f args Ch Here).
+ apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(tload_key_write s x y site args p ls rt o kb (proj1 Ms) Kb Fit Reach Here En Run Good)Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(transient_key_scratch tload_tail s sk x p ls rt args o y Ms SkFit Sk site (lreach_reached _ _ _ _ Reach) En Here Run Good)Px).
Qed.
Lemma tload_bank_body input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
frame_record ev ->w2n rec+104<=w2n ev ->
preserves_phrase QG.entry_call start(fun x=>bank_words origin x ev rec)(function_body guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>bank_words origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Ord:forall p,checked_effects(effect_function stack_effect 2)p=true ->preserves_phrase QG.entry_call start P p).
{ intros p Ch. apply(bank_regions _ start origin ev rec (fun _=>false) 2 M Fr Gap ltac:(intros q H;discriminate H)).
apply checked_leaf_node;exact Ch. }
apply preserves_bound_call;[exact(fun s t=>bank_words_data origin s t ev rec)| |].
- apply(banked_stack_invocation _ start origin ev rec _ (strlit "stack_pop") [] M Fr Gap eq_refl);split;reflexivity.
- apply preserves_seq.
+ apply Ord;vm_compute;reflexivity.
+ refine(transient_tail_rule input ctxt s0 k P D (fun x y=>bank_words_data origin x y ev rec) _ _).
* intros x y (G & H);exact(scratch_frame_bank origin x y ev rec Fr Gap G H).
* intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key & Member & Id);apply bool_decide_spec in Id;subst key.
apply(banked_stack_invocation _ x origin ev rec site f args Mx Fr Gap);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma tload_gas_body input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_op_tload)s ->mapped s ->frame_record ev ->startup_stack s ev rec ->
evaluate(function_body guestFn_op_tload,s)=(Some(panSem.Return rv),t) ->spendable t ev+100=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=charge_first(strlit "charge_gas")(n2w 100)tload_tail).
change(evaluate(DecCall(strlit "kv")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(pop_bind_gas_reached _ start _ _ fee s t ev rec rv At M Fr St E)as(x & z & Mx & Sx & Bs & Bt & Site & Body).
rewrite <-Bs,<-Bt;refine(charged_reached_debit _ start (n2w 100) tload_tail x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@swap_gas_state HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps ((V & Cur & Empty & Stack) & Bal);split;[|rewrite(scratch_frame_spendable x1 x2 ev Fr Keeps);exact Bal].
unfold startup_stack,active_child,empty_word in *;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !(scratch_frame_slots x1 x2 ev Fr Keeps) by lia;now rewrite G. }
refine(proj2(transient_tail_rule input ctxt s0 k P D (fun x z=>swap_gas_data x z _ _ _) _ _ y _ u Reach (conj Sy eq_refl) End I)).
- intros st z0 (G & H);exact(Scratch st z0 G H).
- intros st Match;exact(neutral_stack_invocation tload_tail st ev rec (spendable y ev) Match Fr).
Qed.
End QbW3.

Module QMC.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QHO QsE Qah0 QhS Qug QFu QhV.
Import QFZ QbW3.
Import QaiK QJB Qcq Qay.
Theorem mload_dispatch_bank {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Fetch M Fr Gap Live Buf Arena Call.
apply(frame_call_banked s t ev rec (n2w 81) Fetch M Fr Gap);[|exact Call].
set(en:=dispatch_entry s(n2w 81));intros z r Run Good.
assert(Route:exists c,dispatch_route(n2w 81)dispatcher=Some(c,Some(nullary_leaf(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r Route (nullary_lookup _ _ Fn) eq_refl M (fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(mload_banked s (set_locals FEMPTY(dec_clock en)) y ev rec o M Fr Gap (conj Live(fun _ _=>eq_refl)) Buf Arena Body);destruct o;exact Flow ||contradiction.
Qed.
End QMC.

Module QXT.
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
Import Qef QJa QKP Qct.
Import QgM QbDA QcW Qmi QYC.
Import QcQO QaJ QWL QbP QhG QpA Qa3 Qb8 Qa2.
Import QMt QrQ Qlo Qqd Q4h QfD Qjt QND Qdm QmC QFu QaT QkX Qbb.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma anc_cell_writer {F}(start s:state 64 F) ev rec a v bs site f args:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(packet_stack_writer frame_dispatch_call s ev rec a v Ms Fr Gap Cls site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(ancestor_return_word_frame en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Ba & Old).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+ rewrite(proj2(ancestor_return_word_frame en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.

Lemma anc_place_writer {F}(start s:state 64 F) ev rec l bs site f args:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
ancestor_boundary f=true ->calls_here site f args ->preserves_invocation frame_dispatch_call s(fun x=>placeP x ev rec l)site f args.
Proof.
intros M Root Fr Gap Bs Lb Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(placement_stack_writer frame_dispatch_call s ev rec l Ms Fr Gap site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(path_code _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G & _).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(ancestor_return_word_frame en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W & Pl & L88).
split;[exact(proj1(scratch_frame_bank x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+ intros base cap Bb Cb;rewrite(scratch_frame_slots x z ev Fr K 8 ltac:(lia))in Bb;rewrite(scratch_frame_slots x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+ rewrite(scratch_frame_slots x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem anc_dispatch_cell {F}(start s t:state 64 F) ev rec a bs op:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport ancestor_boundary
(fun site f args B H=>anc_cell_writer start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem anc_dispatch_place {F}(start s t:state 64 F) ev rec l bs op:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros M Root Check Fetch Fr Gap Bs Lb Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->P z).
{ intros z r Body Good.
unfold ancestor_dispatch_check,opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:has_word en(strlit "op")op)by reflexivity.
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(dispatch_route_sound _ _ _ Path en O)as(_ & Eq & _);rewrite Eq in Body.
refine(checked_effects_sound frame_dispatch_call s P Transport _(checked_function_invocation _ _ P Transport ancestor_boundary
(fun site f args B H=>anc_place_writer start s ev rec l bs site f args M Root Fr Gap Bs Lb B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 Ms)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.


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
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj Qcr QcU QaX.
Import Qam Qb8 QaH Qaw Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaQ QQQ Qhq Qbe Qbh QaiI QaS.
 
Lemma anc_runtime {F}(s t:state 64 F)bs tx msg fence first owns P:
runtime_tables_owning s bs tx msg fence first owns ->runtime_tables_owning s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall hp,heap_ptr_at s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Kh Kb Kt Dom Byte Fields W0.
pose proof(combine_runtime_regions s bs tx msg fence first owns P Ro Rp)as RU.
apply(runtime_table_restriction t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(table_segment_above_block s hp r bs b len Ready Seg Away).
pose proof Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold contained_word in *;lia.
Qed.
Import QpK Qr6 QcW QhR QcJ QjX QQ QG QN QT Qak Qav QJ Qad Qae.
Import Parameters.
Import QHu Qxl QOz Qel Qea QdZ Qlp Qaqx Qir QdP Qct QaW QpA QmC QY Qaq QZ Qbz Qbt Qab Qaa Qac Qag Qaj QaF Qao QU Qah ProtectedGlobal QaK QaT Qbf Qaf Qa4 QbO Qar QcY QaM Qbq Qb6 Qan.
Import QalK.
 
Theorem anc_interval_dispatch {F}(start s t:state 64 F) ev rec op bs:
mapped start ->reached QG.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n bs+72<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _(w2n bs+72)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec(w2n bs+72)).
intros z r Run Good.
refine(checked_opcode_effects frame_dispatch_call s P
(fun x y D0 _ _=>catalog_interval_data s x y ev rec(w2n bs+72)D0)ancestor_boundary _ Ms 5 op
(dispatch_entry s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(stack_call_catalog_observation frame_dispatch_call s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(path_code _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G & _).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->gas_cell u ev off0=gas_cell x ev off0).
{ intros off0 H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 Qam QpQ Qhf Qiy Qh3 QcQ.
Import SourceSemantics.
 
Lemma anc_active_cell(ev rec x:word 64):
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
((w2n rec+104<=w2n x /\w2n x<w2n ev /\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
kept_class ev rec x /\handler_outside ev rec x /\scratchStart<=w2n x.
Proof.
intros Fe Low Gap X.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
split;[|split;[split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]|exact Sa]].
split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
Qed.

 
Theorem anc_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->ancestor_dispatch_check op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(anc_dispatch_place start a out ev rec l bs op Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(anc_interval_dispatch start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
pose proof(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S1 S2).
Qed.

Import Qb8.
 
Theorem anc_reserved_witness input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->ancestor_dispatch_check op=true ->priced_arithmetic_byte op=true ->
eval a frame_opcode_fetch=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(frame_dispatch_call,a)=(None,out) ->
(exists P,runtime_tables_owning a bs tx msg fence first P /\P(n2w 88)(w2n bs+80-88)) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P & Rp & Pfx) C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(anc_interval_dispatch start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_reserved a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(anc_runtime a out bs tx msg fence first owns P Ro Rp Pfx);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(Cls:kept_class ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:handler_outside ev rec x).
{ pose proof Fe as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:bank_apart a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;left;lia).
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
+ intros hp Hp addr A1 A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
exact(Wint addr ltac:(lia)ltac:(lia)).
- exact(proj2(arithmetic_frame_banks input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
exact(anc_dispatch_cell start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hand Bs Lb Rm(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QXT.

Module Qx6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d QcW QhR Qnr QPs.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Qbf.
Import QeR QafI Qea Qel QaiJ.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QsE Qah0 QhS Qug QFu QhV.
Import Qbt.
Import QHO QFZ Q4h Qlo Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import Qaa5 QdR QbE QPs Qlk QZ QeK.

Import Qaf3 QafI QJB Q50 QHO QiD Qdm QhB QeR.

Import QI1 QaiK Qagh Qaix QaiX Qaju Qcq Qay Qqd Qlo Qrb Qxl Q4t Qlp QHu Qqn QvO.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma mload_body_rule {F}(s t:state 64 F) ev(P:state 64 F->Prop) r:
mapped s ->frame_record ev ->active_child s ev ->placed_frame_buffer s ev ->guest_arenas s ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall root site,calls_here site(strlit "stack_pop")[] ->preserves_invocation root s P site(strlit "stack_pop")[]) ->
(forall x args p ls rt o u,mapped x ->P x ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->P u) ->
(forall x o z,mapped x ->P x ->evaluate(mload_after_charge,x)=(o,z) ->launch_flow o ->P z) ->
P s ->evaluate(function_body guestFn_op_mload,s)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Fr V Buf Arena Same PopR ChR TailR Ps.
change(evaluate(DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop,s)=(r,t) ->launch_flow r ->P t).
apply(binding_flow P Same).
intros b ls rt Enter;pose proof Enter as(vs & Args & Look & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup Look)as ->.
set(node:=DecCall(strlit "start")quad_shape(strlit "stack_pop")[]mload_after_pop).
split.
- intros v u z o Pop End Flow.
assert(Pu:P u)by exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop I).
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(active_frame_read en ev 16 M Fr V ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en u ev sp v V Read Pop)as(G & _ & Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:placed_frame_buffer x ev).
{ unfold placed_frame_buffer,load_table in *;cbn zeta in *;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply offset_equal in Eq;try reflexivity;discriminate);exact Buf. }
assert(Px:P x)by exact(Same u x eq_refl Pu).
assert(Mx:mapped x)by exact(mapped_preserved _ en u _ Pop M).
assert(Ax:guest_arenas x)by exact(globals_give_arenas s x(eq_sym Gx)Arena).
change(evaluate(Seq mload_charge mload_after_charge,x)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall o' z',evaluate(mload_charge,x)=(o',z') ->launch_flow o' ->P z').
{ intros o' z';apply(discard_flow P Same).
intros b' ls' sh result u' Enter' Body Good;exact(ChR x _ b' ls' sh result u' Mx Px Bx Ax Enter' Body Good). }
destruct(evaluate(mload_charge,x))as[[res|]z']eqn:C in End.
+ injection End as <- <-;exact(Charge _ z' C Flow).
+ pose proof(Charge _ z' C I)as Pz;pose proof(mapped_preserved _ x z' _ C Mx)as Mz.
exact(TailR z' o z Mz Pz End Flow).
- intros ex u Pop;exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop eq_refl).
Qed.

 
Lemma charge_facts {F}(x u:state 64 F) ev rec args p ls rt o:
mapped x ->frame_record ev ->startup_stack x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->
startup_stack u ev rec /\(forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals x)k) /\
(forall top,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord top) ->forall a,w2n top<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) /\
(forall a,w2n a+8<=scratchStart ->memory u a=memory x a).
Proof.
intros M Fr St Buf Arena Enter Run Flow.
destruct(charge_lookup_inputs x args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(entry:=set_locals ls(dec_clock x))in Run.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof St as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
pose proof Buf as(fp' & Fp' & Floor & Count & Fit);rewrite Fp in Fp';injection Fp' as <-.
destruct(charge_buffer_stack entry u rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_ & _ & Su).
destruct(charge_low_debit entry u rv ev(load_table(memory x)ev 24)(load_table(memory x)ev 32)(load_table(memory x)ev 40)fp top base a b c d h i j k M Fr V Base Start Size
(load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)Fp Sp Fit Order Count Before Floor Arena Run)as(_ & _ & _ & Keys & High & Low).
split;[exact Su|split;[exact Keys|split;[|exact Low]]].
intros top' Sp' addr A N32 N40 N64 N184;rewrite Sp in Sp';injection Sp' as <-;exact(High addr A N32 N40 N64 N184).
- change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(memory_charge_exception_unchanged entry u ex(proj1 M)Run)as E.
split;[exact(startup_stack_data x u ev rec E St)|split;[intros k0 _;rewrite(f_equal snd E:globals u=globals x);reflexivity|split]].
+ intros top _ addr _ _ _ _ _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
+ intros addr _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
Qed.

 
Lemma charge_slot {F}(x u:state 64 F)(ev rec top:word 64)(q:N):
frame_record ev ->w2n rec+104<=w2n ev ->w2n top<=w2n rec ->q<=232 ->q<>32 ->q<>40 ->q<>64 ->q<>184 ->
(forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) ->
gas_cell u ev q=gas_cell x ev q.
Proof.
intros Fr Gap Tr Q N32 N40 N64 N184 Hu.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
unfold gas_cell;apply Hu;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
Qed.

Lemma mload_cell_run {F}(e y:state 64 F) ev rec a v o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(packet_stack_writer root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+ rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(phrase_cell mload_after_charge x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.

Lemma mload_place_run {F}(e y:state 64 F) ev rec l o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->placeP e ev rec l ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(mload_body_rule e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live Run Flow).
- intros root site Here;exact(placement_stack_writer root e ev rec l M Fr Gap site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(W & Pl & L88)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
split;[exact Wu|split].
+ intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
+ rewrite(charge_slot x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
- intros x o' z Mx(W & Pl & L88)E Fl.
assert(Ch:checked_effects(effect_function stack_effect 8)mload_after_charge=true)by(vm_compute;reflexivity).
split;[exact(executing_stack_phrase mload_after_charge x z ev rec 8 o' Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(stack_phrase_placement mload_after_charge x z ev rec l 8 o' Ch Mx Fr Gap W Pl L88 E Fl).
Qed.


 
Theorem nullary_cell_run {F}(s t:state 64 F) ev rec(op:word 64) f body a:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->cellP y ev rec a(memory s a)) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem nullary_place_run {F}(s t:state 64 F) ev rec l(op:word 64) f body:
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->placeP y ev rec l) ->
eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros(cost & R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

 
Definition mload_keys:=map strlit["heap_ptr";"bs";"ts";"ev";"cur_cont";"evm_empty"].
Definition mload_low {F}(origin x:state 64 F)ev rec:=
startup_stack x ev rec /\(forall k,List.In k mload_keys ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma mload_low_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->mload_low origin x ev rec ->mload_low origin y ev rec.
Proof.
intros D(St & Kx & W);split;[exact(startup_stack_data x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma expansion_catalog_keys k:List.In k mload_keys ->List.In k catalog_leaf_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma mload_expansion_keys k:List.In k mload_keys ->List.In k expansion_global_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma low_stack_writer {F} root(st origin:state 64 F)ev rec:
mapped st ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root st(fun x=>mload_low origin x ev rec)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
destruct(stack_call_catalog_observation root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(expansion_catalog_keys k I))(Kx k I))(fun a A=>eq_trans(Wu a A)(Wx a A)))).
Qed.
Lemma mload_low_run {F}(origin e y:state 64 F) ev rec o:
mapped e ->frame_record ev ->placed_frame_buffer e ev ->guest_arenas e ->mload_low origin e ev rec ->
evaluate(function_body guestFn_op_mload,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros M Fr Buf Arena Live Run Flow.
set(P:=fun x=>mload_low origin x ev rec).
assert(T2:forall x z,memory_globals z=memory_globals x ->P x ->P z)by(intros x z E;exact(mload_low_data origin x z ev rec E)).
assert(T4:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z)by(intros x z E _ _;exact(T2 x z E)).
refine(mload_body_rule e y ev P o M Fr(proj1(proj1 Live))Buf Arena T2 _ _ _ Live Run Flow).
- intros root site Here;exact(low_stack_writer root e origin ev rec M Fr site(strlit "stack_pop")[] eq_refl Here).
- intros x args p ls rt o' u Mx(Sx & Kx & Wx)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o' Mx Fr Sx Bx Ax En Ru Fl)as(Su & Ku & _ & Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(mload_expansion_keys k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
- intros x o' z Mx L E Fl.
assert(Ch:checked_effects(effect_function stack_effect 8)mload_after_charge=true)by(vm_compute;reflexivity).
exact(checked_effects_sound mload_after_charge x P T4 _(checked_function_invocation _ _ P T4 stack_effect(low_stack_writer mload_after_charge x origin ev rec Mx Fr)Mx 8)Mx _ Ch x o' z(reached_root _ _)L E Fl).
Qed.

Lemma mload_route:(exists c,dispatch_route(n2w 81)dispatcher=Some(c,Some(nullary_leaf(strlit "op_mload")))) /\
FLOOKUP guest_table(strlit "op_mload")=Some([],(function_body guestFn_op_mload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Theorem mload_dispatch_cell {F}(s t:state 64 F) ev rec a:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_cell_run s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(mload_cell_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.

Theorem mload_dispatch_place {F}(s t:state 64 F) ev rec l:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct mload_route as(Route & Fn).
apply(nullary_place_run s t ev rec l(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(mload_place_run (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec l o M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem mload_low_dispatch {F}(s t:state 64 F) ev rec:
eval s frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
startup_stack s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Buf Arena Call;set(en:=dispatch_entry s(n2w 81))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;destruct mload_route as(Route & Fn).
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r Route(nullary_lookup _ _ Fn)eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(mload_low_run s (set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 81)))) y ev rec o M Fr Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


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
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj Qcr QcU QaX.
Import QaH Qaw Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI QaQ QQQ Qhq Qbh Qbe QaS Qb8 QMC.
Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 Qam QpQ Qhf Qiy Qh3 QcQ.
Import QXT.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Theorem active_cells_narrow {F}(a out:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,runtime_tables_owning a bs tx msg fence first owns ->runtime_tables_owning out bs tx msg fence first owns) ->
observed_equal a out ev rec ->
(forall x,(w2n x=w2n ev+136 \/(w2n rec+104<=w2n x /\w2n x+8<=w2n ev)) ->scratchStart<=w2n x ->kept_class ev rec x ->x<>(ev+n2w 0)%w ->handler_outside ev rec x ->
bank_apart a ev x ->memory out x=memory a x) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns & Rt & Res).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab & keys & nodes & ord & tcap & size & stride & T136 & _ &(O1 & O2 & O3 & O4 & O5) & _ & Rord & G & _).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev & Cur & Empty & Placed) & _ & _).
pose proof Placed as(b0 & h0 & c0 & fp & top & B & Hh & C & Size & Limit & Floor & Fit & _).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x /\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i & I & ->)];[left;apply Off;lia|right;rewrite frame_slot_offset by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W as[W|W];[left;exact W|right;split;nia].
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as <-;rewrite C in Cb;injection Cb as <-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five a out ev tab b len T136);[|intros i Ii|exact Seg].
+ apply KeepA;left;reflexivity.
+ apply KeepA;right;exists i;auto.
- destruct(nested_records_above _ _ _ _ _ N p r I)as(Above & Fr).
pose proof Ps as(_ & Tl2 & _).
pose proof(full_pair a p r(Tl2 p r I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fr as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(relocated_back_five a out p tab' b len Q136);[|intros i Ii|exact Seg].
+ apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Lemma mload_runtime {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)) ->
(forall hp,heap_ptr_at s hp ->forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros Ro Kh Kb Kt Dom Byte Fields W0.
destruct Ro as(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at in *;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
pose proof Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' & Pos & End').
apply W;unfold contained_word in *;lia.
Qed.

Theorem mload_xinv(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(mload_dispatch_place a out ev rec l Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(mload_low_dispatch a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
pose proof(proj2(mload_dispatch_bank a out ev rec Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(mload_dispatch_cell a out ev rec x Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem mload_reserved(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first:
eval a frame_opcode_fetch=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(mload_low_dispatch a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(mload_dispatch_bank a out ev rec Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(mload_dispatch_cell a out ev rec x Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qx6.

Module QKT.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Qac QN QT Qlk Qmb QcxA.
Open Scope N_scope.

Definition returned_offset_test(test:N->bool)(r:option(result 64)):bool:=
match r with
|Some(panSem.Return(RStruct[Val(Word a);Val(Word b);Val(Word c);Val(Word d)]))=>
test(w2n(saturated_operand a b c d))
|_=>false
end.



 



Local Opaque evaluate guest_table guestAst.
Lemma reflected_pop_test_sound {F}(s:state 64 F) test:
returned_offset_test test(fst(evaluate(function_body guestFn_stack_pop,state_frame s)))=true ->
forall z a b c d,evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(call_value a b c d)),z) ->
test(w2n(saturated_operand a b c d))=true.
Proof.
intros Check z a b c d Run.
destruct(evaluate(function_body guestFn_stack_pop,state_frame s))as[r last]eqn:Test.
destruct r as[r|];[destruct r|];try discriminate Check.
lazymatch type of Test with _=(?res,_) =>
assert(Good:res<>Some panSem.TimeOut)by discriminate;
pose proof(evaluate_add_clock_eq (function_body guestFn_stack_pop)(state_frame s) res last (clock(dec_clock s))(conj Test Good))as Lift
end.
change (set_clock(clock(state_frame s)+clock(dec_clock s))(state_frame s))
with (set_locals FEMPTY(dec_clock s)) in Lift.
rewrite Run in Lift;injection Lift as Eq _;subst.
exact Check.
Qed.








Import Parameters.
Import string.
Import mlstring.
Import QbE QZ QaK.
Definition active_capacity {F}(s:state 64 F):N:=
match FLOOKUP(globals s)(strlit "ev")with Some(Val(Word ev))=>w2n(load_table(memory s)ev 40)|_=>0 end.
Lemma active_capacity_cell {F}(s:state 64 F) ev:
active_child s ev ->active_capacity s=w2n(load_table(memory s)ev 40).
Proof. intro Ev;unfold active_capacity;rewrite Ev;reflexivity. Qed.
Definition bank_offset_check {F} wide (s:state 64 F) (cur:word 64):=
returned_offset_test (fun off=>(off+(if wide:bool then 32 else 1)<=?w2n cur) || (off+32<=?dimword 64+active_capacity s))
(fst(evaluate(function_body guestFn_stack_pop,state_frame s))).
Definition bank_store_ready {F} wide(s:state 64 F)(cur gas:word 64):=
w2n gas<18446744073709551615 \/ (if wide:bool then bank_offset_check true s cur=true else True).
Lemma wide_bank_ready_sound {F}(s:state 64 F) ev cur gas:
active_child s ev ->
bank_store_ready true s cur gas ->w2n gas<18446744073709551615 \/ (forall z a b c d,
evaluate(function_body guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(call_value a b c d)),z) ->
w2n(saturated_operand a b c d)+32<=w2n cur \/ (w2n(saturated_operand a b c d)+32<=dimword 64+w2n(load_table(memory s)ev 40) /\ True)).
Proof.
intros Ev [Low|Checked];[now left|right;intros z a b c d Run].
pose proof(reflected_pop_test_sound s _ Checked z a b c d Run)as Fits.
apply Bool.orb_true_iff in Fits;destruct Fits as[Fits|Fits];apply N.leb_le in Fits;[now left|right;split;[rewrite <-(active_capacity_cell s ev Ev);exact Fits|exact I]].
Qed.
End QKT.

Module Qakz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qay QcD QMd QiV QG4 QaU Qat QU.
Open Scope N_scope.
Import Qau Qag Qce QZ3.
Local Opaque guest_table evaluate.

Import QpG QanZ Q1r QVh QaoE Q3s Qe2 QZ QaqK QaB Q3F.

Import Qag5 QaxB Qae QZR.
Import QS4 QqH QfP Qnk QawO QaM Qfn QaZ Qgr.
Import asm.
Import lemmas.
Import QOe QdV QdQ QaEe Qkv Qhv.
Import SourceSemantics.
Import alignment.
Import QGU QbQ.
Import Qkv QJ.
Import SourceSemantics Parameters.
Lemma written_byte_in_arena {F} dst rhs(s t:state 64 F) addr:
mapped s -> eval s dst=Some(ValWord addr) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
sourceBase<=w2n addr<heapEnd.
Proof.
intros M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s rhs)as[[[v]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _)as[D|];try discriminate E.
apply ordinary_byte;rewrite <-(proj2 M);exact D.
Qed.
Lemma written_byte_wraps {F} dst rhs(s t:state 64 F)(base off:word 64):
mapped s -> eval s dst=Some(ValWord(base+off)%w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
heapEnd<=w2n off ->dimword 64<=w2n base+w2n off.
Proof.
intros M A E High;pose proof(written_byte_in_arena _ _ _ _ _ M A E)as(_ & Limit).
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap];[|lia].
unfold word_add in Limit;rewrite w2n_n2w,N.mod_small in Limit by exact Small;lia.
Qed.
End Qakz.

Module Qagi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import asm.
Import extra.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Lemma reached_byte_store_frames_in_range {F}(origin en s t:state 64 F) ev rec cur gas q:
mapped en ->frame_record ev ->active_child en ev ->
gas_cell en ev 32=Word cur ->gas_cell en ev 64=Word gas ->
bank_store_ready false en cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached ms_body en q s ->mem_ptr_mark q=true ->
w2n rec+104<=w2n ev ->bank_words origin s ev rec ->placed_frame_buffer s ev ->
evaluate(q,s)=(None,t) ->
bank_words origin t ev rec /\placed_frame_buffer t ev /\ spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark Gap Bank Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(mapped_byte_offset en s q ev cur gas M Fr Ev Len Gas Al Limit At Mark)as(-> & len & off & L32 & Off & Bound).
destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Run.
set(mem:=load_table(memory s)ev 24).
assert(B:gas_cell s ev 24=Word mem)by apply load_cell_word.
pose proof(frame_slot_read s ev 24 mem (proj1(proj1(proj1 Bank)))(scalar_frame_access s ev 24 Ms Fr ltac:(lia) eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[frame_slot 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(frame_slot 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Bound as[Bound|Wrap].
2:{ exact(byte_below_record_frames origin s t ev rec (mem+off)%w _ _ Fr Gap Bank Buf Dst (wrapped_base_below_record origin s ev rec off Bank Buf (written_byte_wraps _ _ s t mem off Ms Dst Run Wrap)) Run). }
refine(buffer_byte_frames origin s t ev rec off _ _ Fr Gap Bank Buf Dst _ Run).
unfold load_table;unfold gas_cell in L32;rewrite L32;exact Bound.
Qed.
End Qagi.

Module QAd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import asm.
Import extra.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QcbH Qaix Qaju Qaa5 QyP QeR Qea QdZ QeK QbC Qa4 Qaf3 QHO Qct Qbt QCa Qao QaW Qb5 ProtectedGlobal Qhl QiH Qan Qlp QdP QpA QLi QJB Qag.
Definition store_banks {F}(origin x:state 64 F) ev rec:=
bank_words origin x ev rec /\placed_frame_buffer x ev /\guest_arenas x.
Lemma store_banks_data {F}(origin x y:state 64 F)ev rec:
memory_globals y=memory_globals x ->store_banks origin x ev rec ->store_banks origin y ev rec.
Proof.
intros D (B & P & A);split;[exact(bank_words_data origin x y ev rec D B)|split].
- exact(buffer_data_transfer x y ev D P).
- exact(globals_give_arenas x y (eq_sym(f_equal snd D)) A).
Qed.

Lemma store_charge_call {F}(origin s t:state 64 F)ev rec args p ls rt r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks origin s ev rec ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->store_banks origin t ev rec.
Proof.
intros M Fr Gap (Bank & Buf & Arena) Enter E Flow.
split;[exact(memory_charge_invocation origin s t ev rec args p ls rt r M Fr Gap Bank Buf Arena Enter E Flow)|].
split;[exact(proj2(buffered_charge_invocation s t ev rec args p ls rt r M Fr (conj(proj1(proj1 Bank))Buf) Arena Enter E Flow))|].
destruct(charge_lookup_inputs s args p ls rt M Enter)as(-> & base & a & b & c & d & h & i & j & k & Base & Start & Size).
set(en:=set_locals ls(dec_clock s))in E.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct Buf as(fp & Fp & Floor & Count & Fit).
destruct Bank as(( (Ev & _ & _ & b0 & h0 & cap & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & Roof) & _) & _).
rewrite Fp in Fp';injection Fp' as <-.
destruct(memory_charge_debit en t rv ev (load_table(memory s)ev 24)(load_table(memory s)ev 32)(load_table(memory s)ev 40)
fp top base a b c d h i j k M Fr Ev Base Start Size (load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)
Fp Sp Fit Ord Count Roof E)as(_ & _ & A & _);exact(A Arena).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(globals_give_arenas en t (eq_sym(f_equal snd(memory_charge_exception_unchanged en t ex (proj1 M) E))) Arena).
Qed.
Definition store_helper f:=member_name(map strlit ["stack_pop";"pc_add";"charge_with_memory"])f.


Lemma store_helper_keys {F}(s t:state 64 F) f args p ls rt r:
(f=strlit "stack_pop" \/ f=strlit "pc_add") ->mapped s ->guest_arenas s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->guest_arenas t.
Proof.
intros Name M (hp & fp & sp & (Hp & Fp & Sp) & Order) (vs & _ & L & _) E.
rewrite(proj1 M)in L;exists hp,fp,sp;split;[|exact Order].
assert(K:forall key:mlstring,List.In key(map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;refine(preserves_key_sound key 5 f _ vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
Qed.

Lemma store_banked_helper {F} root(start origin:state 64 F) ev rec site f args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->store_helper f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>store_banks origin x ev rec)site f args.
Proof.
intros M Fr Gap H Here x p ls rt r y At Live Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply member_name_in in H;destruct H as[<-|[<-|[<-|[]]]].
- pose proof Live as(B & Buf & A);split.
+ exact(banked_stack_invocation root start origin ev rec site (strlit "stack_pop") args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+ split;[|exact(store_helper_keys x y _ args p ls rt r (or_introl eq_refl) Mx A Enter E)].
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) stack_lookup L)as ->.
exact(pop_buffer (set_locals ls(dec_clock x)) y ev r Mx Fr (proj1(proj1(proj1 B))) E Flow Buf).
- pose proof Live as(B & Buf & A);split.
+ exact(banked_stack_invocation root start origin ev rec site (strlit "pc_add") args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+ split;[exact(slot_buffer x y (strlit "pc_add") args p ls rt ev r eq_refl Mx (proj1(proj1(proj1 B))) Enter E Buf)|
exact(store_helper_keys x y _ args p ls rt r (or_intror eq_refl) Mx A Enter E)].
- exact(store_charge_call origin x y ev rec args p ls rt r Mx Fr Gap Live Enter E Flow).
Qed.

Import Qagi.
Import QKT.
Lemma mstore8_writer_in_range {F}(origin s:state 64 F) ev rec cur gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready false s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,mem_ptr_mark q=true ->forall x res y,reached ms_body s q x ->
store_banks origin x ev rec ->evaluate(q,x)=(res,y) ->launch_flow res ->
store_banks origin y ev rec /\spendable y ev=spendable x ev.
Proof.
intros M Fr Gap Ev L G Fund Align Roof.
intros q Mark x res y At (B & Buf & A) Step Good.
pose proof(mapped_byte_offset s x q ev cur gas M Fr Ev L G Align Roof At Mark)as(Shape & _).
subst q;pose proof Step as Raw;destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QLi.storebyte_no_return x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 0) ms_store eq_refl x y _ (proj1(path_mapped _ _ _ _ M At)) Raw). }
subst res;destruct(reached_byte_store_frames_in_range origin s x y ev rec cur gas ms_store M Fr Ev
L G Fund Align Roof At Mark Gap B Buf Raw)as(Keep & Layout & GasSame).
split;[|exact GasSame];split;[exact Keep|split;[exact Layout|]].
rewrite (evaluate_eqn(StoreByte _ _)) in Step;cbn[evaluate_body]in Step.
repeat match type of Step with context[match ?v with _=>_ end]=>destruct v in Step;try discriminate end;
injection Step as <-;exact A.
Qed.
End QAd.

Module QcyC.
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
Import Qaw Qco Qbk QQ ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QdP.
Import Qbl Qp1 Qg1 QeK Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QmG QoZ Qo1 Qo3 Qp8 Qig Qon Qpn.
Import Qkq SiteEm Qn6 Qo6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qgf Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3 Qnn QhG Qa9 QiK QoM QoL QeT Qa4 Qpf QjB Qeu Qaj QaC QaI Qba QkN Qac QCG Qat QaB Qcj QmY.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
 
Import QkR Qakz Qkv QaC Qau QGU Qdk.
Import Parameters.
Lemma first_word_store_bound {F}(s t:state 64 F) key w p x tail ret:
mapped s ->has_word s key p ->has_word s w x ->
evaluate(Seq(panLang.Store(Var Local key)(Var Local w))tail,s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M A X E;destruct(return_after_store _ _ _ _ _ _ E)as(u & W & _).
destruct(stored_word s u (Var Local key)(Var Local w) p x A X W)as(D & _);rewrite(proj2 M)in D;pose proof(ordinary_cell _ D);lia.
Qed.
Lemma after_bswap_bound {F}(s t:state 64 F) key arg p tail ret:
mapped s ->has_word s key p ->key<>strlit "w" ->
evaluate(DecCall(strlit "w") One(strlit "bswap64")[arg]
(Seq(panLang.Store(Var Local key)(Var Local(strlit "w")))tail),s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M P Ne E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & sh & rv & z & u & _ & L & Call & Run & _).
assert(Fn:FLOOKUP guest_table(strlit "bswap64")=Some([(strlit "x",One)],(function_body guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(bswap64_word _ _ _ Call)as(x & ->).
lazymatch type of Run with evaluate(_,?st)=_=>eapply(first_word_store_bound st _ key _ p x);[exact(mapped_preserved _ _ _ _ Call M)|apply bind_other;[congruence|exact P]|apply bind_same|exact Run]end.
Qed.
Lemma call_output_bound {F} f body(s t:state 64 F) dst value tail ret p:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
mapped s ->eval s dst=Some(ValWord p) ->
(forall (u z:state 64 F) rv,mapped u ->has_word u(strlit "p")p ->evaluate(body,u)=(Some(panSem.Return rv),z) ->w2n p<heapEnd) ->
evaluate(Seq(Call(Some(None,None))f [dst;value])tail,s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros Fn M D Bound E;destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Bound en z rv M eq_refl Call)end.
Qed.
Lemma st_be32_bound {F}(s t:state 64 F) p rv:
mapped s ->has_word s(strlit "p")p ->evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;unfold function_body in E;cbn[guestFn_st_be32 body]in E.
lazymatch type of E with evaluate(Seq(StoreByte ?dst ?v)_,_)=_ =>
destruct(seq_return_after _ _ _ _ _ (fun a b r R=>byte_assign_exit (StoreByte dst v) eq_refl a b _ R) E)as(u & Write & _);
exact(proj2(written_byte_in_arena dst v s u p M P Write))end.
Qed.
Lemma st_be64_bound {F}(s t:state 64 F) p rv:
mapped s ->has_word s(strlit "p")p ->evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P Run;cbv[function_body guestFn_st_be64 body]in Run;fold aligned_store64 in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(aligned_store64,s))as[[r|]z]eqn:R in Run.
+ injection Run as -> ->;exact(after_bswap_bound s t (strlit "p") _ p _ rv M P ltac:(discriminate) R).
+ exfalso;exact(return_binding_exits _ _ _ _ _ _ _ _ _ R).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
eapply(call_output_bound _ _ s t (Var Local(strlit "p")) _ _ rv p store32_lookup M P);[intros; eapply st_be32_bound;eassumption|exact Run].
Qed.
Theorem emitted_address_bound {F}(s t:state 64 F) p rv:
mapped s ->has_word s output_key p ->evaluate(be32_emitter,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;change(evaluate(Seq fast_output slow_output,s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(fast_output,s))as[o u]eqn:H.
pose proof H as H0;cbv[fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as <- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(aligned_part,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(after_bswap_bound s t output_key _ p _ rv M P ltac:(discriminate) H0)|].
exfalso;cbv[aligned_part fast_output be32_emitter function_body guestFn_u256_to_be32 body]in H0;refine(deccall_no_fall _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as <- <-.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
eapply(call_output_bound _ _ s t (Var Local output_key) _ _ rv p Fn M P);[intros;eapply st_be64_bound;eassumption|exact E].
Qed.
End QcyC.

Module QcyD.
Import Base.
Import words.
Import lemmas.
Import Parameters.
Open Scope N_scope.

Lemma wide_wrapped_capacity (base off:word 64) cap:
heapEnd<=w2n off ->w2n(base+off)%w<heapEnd ->
w2n off+32<=dimword 64+cap ->w2n(base+off)%w+32<=w2n base+cap.
Proof.
intros Big Mapped Span;pose proof(w2n_lt base)as B;pose proof(w2n_lt off)as O.
unfold word_add in *;rewrite w2n_n2w in *.
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap].
- rewrite N.mod_small in Mapped by exact Small;lia.
- replace(w2n base+w2n off)with((w2n base+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
End QcyD.

Module QcyE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import asm.
Import extra.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QAd QaiU QajM QkR QhG QjB QpA Qau Qa4 QbC Qag.
Local Opaque evaluate guest_table guestAst.
Lemma frame_capacity_writes {F}(origin s t:state 64 F) ev rec start size:
frame_record ev ->w2n rec+104<=w2n ev ->store_banks origin s ev rec ->
start+size<=w2n(load_table(memory s)ev 24)+w2n(load_table(memory s)ev 40) ->writes_in s t start size ->
store_banks origin t ev rec /\spendable t ev=spendable s ev.
Proof.
intros Fr Gap (Live & Buf & Arena) To (G & W).
pose proof Buf as(fp & Fp & Floor & Length & Fit).
pose proof Live as(((_ & _ & _ & base & height & capacity & other & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Ord & _) & (unused & cap & top' & _ & _ & Sp' & Side & _) & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Sp';injection Sp' as <-.
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros;apply High;rewrite frame_slot_offset;[lia|];destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[split;[exact(continuation_frame_bank origin s t ev rec Fr Gap G High Live)|split]|].
- apply(buffer_fields_transfer s t ev);[now rewrite G|intros i I;apply Field;unfold buffer_offset in I;lia|exact Buf].
- exact(Qaa5.globals_give_arenas s t (eq_sym G) Arena).
- unfold spendable,QbD.cell_nat;rewrite !Field by lia;reflexivity.
Qed.



Import QKT QcyC QcyD.
Lemma mstore_writer_in_range {F}(origin s:state 64 F) ev rec cur gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready true s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,wide_mark q=true ->forall y r fin,reached wide_body s q y ->
store_banks origin y ev rec ->evaluate(q,y)=(r,fin) ->launch_flow r ->
store_banks origin fin ev rec /\spendable fin ev=spendable y ev.
Proof.
intros M Fr Gap Ev Len Gas Funds Align Limit q Check y r fin Y Live Body Flow.
destruct(classified_wide_offset (fun _=>True) s y q ev cur gas M Fr Ev Len Gas (wide_bank_ready_sound s ev cur gas Ev Funds) Align Limit Y Check)as(-> & len & off & L32 & Off & Bound).
pose proof Live as(L & Buf & _).
set(mem:=load_table(memory y)ev 24).
assert(B:gas_cell y ev 24=Word mem)by apply load_cell_word.
pose proof(path_mapped _ _ _ _ M Y)as My.
pose proof(frame_slot_read y ev 24 mem (proj1(proj1(proj1 L)))(scalar_frame_access y ev 24 My Fr ltac:(lia) eq_refl)B)as Rmem.
assert(Dst:eval y(Op asm.Add[frame_slot 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(frame_slot 24)as lhs eqn:Def;assert(R:eval y lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 7) wide_store ltac:(vm_compute;reflexivity) y fin _ (proj1 My) Body). }
destruct(ordinary_call_exit _ _ _ _ _ Body RunNormal)as(vs & p & ls & rt & rv & endStore & Args & Look & Emit & -> & ->).
assert(Sign:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(be32_emitter,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval y)[Var Local(strlit "value");Op asm.Add[frame_slot 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval y(Var Local(strlit "value")));try discriminate Args;injection Args as <-;eauto. }
destruct Values as(v & ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(AtOut:has_word entry output_key (mem+off)%w)by(unfold entry,output_key,has_word;cbn;reflexivity).
assert(LenW:load_table(memory y)ev 32=len)by(unfold load_table;unfold gas_cell in L32;rewrite L32;reflexivity).
pose proof(emitted_address_bound entry endStore (mem+off)%w rv My AtOut Emit)as MappedDst.
assert(Inside:w2n(mem+off)%w+32<=w2n mem+w2n(load_table(memory y)ev 40)).
{ destruct Bound as[Inside|(Huge & Span & _)].
- assert(Sum:w2n(mem+off)%w=w2n mem+w2n off).
{ rewrite <-(n2w_w2n off) at 1;apply frame_slot_offset.
destruct Buf as(fp & _ & _ & LenOk & CapOk);rewrite LenW in LenOk;unfold mem;pose proof(w2n_lt fp);lia. }
rewrite Sum;destruct Buf as(fp & _ & _ & LenOk & CapOk);rewrite LenW in LenOk;lia.
- exact(wide_wrapped_capacity mem off _ Huge MappedDst Span). }
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(change Parameters.heapEnd with 33806089704 in MappedDst;change(dimword 64)with 18446744073709551616;lia).
pose proof(u256_writes entry endStore (mem+off)%w rv (proj1 My) AtOut Fit Emit)as Write.
exact(frame_capacity_writes origin y (set_locals(locals y)endStore) ev rec _ _ Fr Gap Live Inside Write).
Qed.
End QcyE.

Module QajN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QdR QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Open Scope N_scope.

Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import asm.
Import extra.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QAd QaiU QajM QkR QhG QjB QpA Qau Qa4 QbC Qag.
Local Opaque evaluate guest_table guestAst.
Import QcyE QyP Qbt.
Definition store_op_body (wide:bool):=if wide then wide_body else ms_body.
Definition store_op_mark (wide:bool):=if wide then wide_mark else mem_ptr_mark.
Definition store_width (wide:bool):word 64:=if wide then n2w 32 else n2w 1.
Definition store_payment wide:=panLang.Call(Some(None,None))(strlit "charge_with_memory")
[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(store_width wide);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]].
Definition store_after_charge (wide:bool):=if wide then wide_t3 else ms_t3.
Definition store_after_value wide:=Seq(store_payment wide)(store_after_charge wide).
Definition store_after_start wide:=DecCall(strlit "value")quad(strlit "stack_pop")[](store_after_value wide).
Lemma store_op_shape wide:store_op_body wide=DecCall(strlit "start")quad(strlit "stack_pop")[](store_after_start wide).
Proof. destruct wide;reflexivity. Qed.
Import QKT.
Lemma store_op_writer_in_range {F} wide(origin s:state 64 F) ev rec cur gas:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,store_op_mark wide q=true ->forall y r fin,reached (store_op_body wide) s q y ->
store_banks origin y ev rec ->evaluate(q,y)=(r,fin) ->launch_flow r ->
store_banks origin fin ev rec /\spendable fin ev=spendable y ev.
Proof. destruct wide;[apply mstore_writer_in_range|apply mstore8_writer_in_range]. Qed.



Theorem store_op_banks_in_range {F} wide(origin s t:state 64 F) ev rec cur gas r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->store_banks origin s ev rec ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(store_op_body wide,s)=(r,t) ->launch_flow r ->store_banks origin t ev rec.
Proof.
intros M Fr Gap Live L G Fund Align Roof E Flow.
pose proof Live as(Bank & _).
set(P:=fun x=>store_banks origin x ev rec).
refine(checked_extra_effects_sound (store_op_body wide) s P (fun x y D _ _=>store_banks_data origin x y ev rec D)
store_helper (fun q f args=>store_banked_helper _ s origin ev rec q f args M Fr Gap) M (store_op_mark wide) _
(store_op_body wide) ltac:(destruct wide;vm_compute;reflexivity) s r t (reached_root _ _) Live E Flow).
intros q Mark x res y At B Step Good.
exact(proj1(store_op_writer_in_range wide origin s ev rec cur gas M Fr Gap (proj1(proj1(proj1 Bank))) L G Fund Align Roof q Mark x res y At B Step Good)).
Qed.
End QajN.

Module QCC.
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
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import SourceSemantics.

Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QHO QsE Qah0 QhS Qug QFu QhV.
Import QFZ QbW3.
Import QaiK QJB Qcq Qay.
Import QAd QXc Qyo Qnc.
Import QajN.
Definition memory_store_byte(wide:bool):N:=if wide then 82 else 83.
Definition memory_store_name(wide:bool):=if wide then strlit "op_mstore" else strlit "op_mstore8".
Lemma memory_store_route wide:exists c,dispatch_route(n2w(memory_store_byte wide))dispatcher=Some(c,Some(nullary_leaf(memory_store_name wide))).
Proof. destruct wide;vm_compute;eexists;reflexivity. Qed.
Lemma memory_store_code wide:FLOOKUP guest_table(memory_store_name wide)=Some([],(store_op_body wide,One)).
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QKT.
Theorem store_op_dispatch_bank_in_range {F} wide(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w(memory_store_byte wide))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
bank_store_ready wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof.
intros Fetch M Fr Gap L Buf Arena Len Gas Cap Al Limit Call.
set(en:=dispatch_entry s(n2w(memory_store_byte wide))).
pose proof(memory_store_route wide)as Route;pose proof(memory_store_code wide)as Fn.
assert(Body:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->store_banks s z ev rec).
{ intros z r Run Good.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>store_banks s x ev rec)r Route (nullary_lookup _ _ Fn) eq_refl M (fun x y=>store_banks_data s x y ev rec));[|exact Run|exact Good].
intros y o E Flow.
apply(store_op_banks_in_range wide s (set_locals FEMPTY(dec_clock en)) y ev rec cur gas o M Fr Gap
(conj(conj L(fun _ _=>eq_refl))(conj Buf Arena)) Len Gas Cap Al Limit E).
destruct o;exact Flow ||contradiction. }
split.
- apply(frame_call_banked s t ev rec (n2w(memory_store_byte wide)) Fetch M Fr Gap);[|exact Call].
intros z r Run Good;exact(proj1(Body z r Run Good)).
- refine(proj2(buffered_handler_frame_call s t ev rec (n2w(memory_store_byte wide)) Fetch M Fr Gap (conj(proj1 L)Buf) _ Call)).
intros z r Run Good;destruct(Body z r Run Good)as((Stack & _) & Layout & _);exact(conj(proj1 Stack)Layout).
Qed.

Theorem store_op_dispatch_bank {F} wide(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w(memory_store_byte wide))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof. intros; eapply (store_op_dispatch_bank_in_range wide s t ev rec cur gas); eauto; now left. Qed.

Theorem mstore8_dispatch_bank {F}(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec /\placed_frame_buffer t ev.
Proof. apply(store_op_dispatch_bank false s t ev rec cur gas). Qed.
End QCC.

Module QzM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d QcW QhR Qnr QPs.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Qbf.
Import QeR QafI Qea Qel QaiJ.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QsE Qah0 QhS Qug QFu QhV.
Import Qbt.
Import QHO QFZ Q4h Qlo Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import Qaa5 QdR QbE QPs Qlk QZ QeK.

Import Qaf3 QafI QJB Q50 QHO QiD Qdm QhB QeR.

Import QI1 QaiK Qagh Qaix QaiX Qaju Qcq Qay Qqd Qlo Qrb Qxl Q4t Qlp QHu Qqn QvO.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qx6 Qagi QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagi QpA QLi.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma buffer_below_rec {F}(x:state 64 F) ev rec:
placed_frame_buffer x ev ->executing_stack_state x ev rec ->
scratchStart<=w2n(load_table(memory x)ev 24) /\w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32)<=w2n rec.
Proof.
intros(fp & Fp & Floor & Length & Cap)((V & Cur & Empty & (b0 & h0 & cap & fp' & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp' & _ & Order & Before)) & (bb & cc & top' & Bb & Cc & T & Tr & _) & _).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in T;injection T as <-.
split;[exact Floor|lia].
Qed.

 
Lemma byte_store_footprint {F}(en s t:state 64 F) ev cur gas q:
mapped en ->frame_record ev ->active_child en ev ->
gas_cell en ev 32=Word cur ->gas_cell en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached ms_body en q s ->mem_ptr_mark q=true ->active_child s ev ->placed_frame_buffer s ev ->
evaluate(q,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n(load_table(memory s)ev 24))(w2n(load_table(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas G2 Al Limit At Mark Vs Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(nonsaturated_byte_offset en s q ev cur gas M Fr Ev Len Gas G2 Al Limit At Mark)as(-> & len & off & L32 & Off & Lt).
destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Run.
set(mem:=load_table(memory s)ev 24).
assert(B:gas_cell s ev 24=Word mem)by apply load_cell_word.
pose proof(frame_slot_read s ev 24 mem Vs(scalar_frame_access s ev 24 Ms Fr ltac:(lia) eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[frame_slot 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(frame_slot 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof Buf as(fp & Fp & Floor & Length & Cap).
assert(LenW:load_table(memory s)ev 32=len)by(unfold load_table;unfold gas_cell in L32;rewrite L32;reflexivity).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite <-(n2w_w2n off) at 1;apply frame_slot_offset;pose proof(w2n_lt fp);unfold mem in *;lia).
assert(Range:w2n mem<=w2n(mem+off)%w<w2n mem+w2n(load_table(memory s)ev 32))by(rewrite Sum,LenW;lia).
destruct(byte_write_range _ _ s t(mem+off)%w(w2n mem)(w2n(load_table(memory s)ev 32))Dst Range Run)as(_ & G & W).
exact(conj G W).
Qed.

 
Lemma byte_store_rule {F}(s t:state 64 F) ev rec origin cur gas(P:state 64 F->Prop) r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall root site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->P u) ->
(forall x y,globals y=globals x ->unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec ->P x ->P y) ->
P s ->store_banks origin s ev rec ->evaluate(ms_body,s)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x /\store_banks origin x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px & Bx);exact(conj(Same x y D Px)(store_banks_data origin x y ev rec D Bx))).
assert(Fund:bank_store_ready false s cur gas)by(left;lia).
refine(proj1(checked_extra_effects_sound ms_body s Q T store_helper _ M mem_ptr_mark _ ms_body ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px & Bx)Enter Run Fl.
split;[|exact(store_banked_helper ms_body s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply member_name_in in H';destruct H' as[<-|[<-|[<-|[]]]].
+ exact(HS ms_body site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HS ms_body site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px & Bx)Step Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Bx as(Bk & Buf & A).
pose proof(mstore8_writer_in_range origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By & _).
destruct(mapped_byte_offset s x q ev cur gas M Fr Ev L G Al Roof At Mark)as(Shape & _).
subst q;pose proof Step as Raw;destruct ms_shape as(_ & _ & _ & _ & _ & _ & Store & _);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QLi.storebyte_no_return x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 0) ms_store eq_refl x y _ (proj1 Mx) Raw). }
subst res.
destruct(byte_store_footprint s x y ev cur gas ms_store M Fr Ev L G G2 Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Raw)as(Gl & W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

 
Lemma cell_charge {F}(x u:state 64 F) ev rec a v args p ls rt o:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
cellP x ev rec a v ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W & Ba & Old)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma place_charge {F}(x u:state 64 F) ev rec l args p ls rt o:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->placeP x ev rec l ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->placeP u ev rec l.
Proof.
intros Mx Fr Gap(W & Pl & L88)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_ & _ & Hu & _).
pose proof(proj1(memory_charge_invocation x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb & cc & top & Bb & Cc & T & Tr & _).
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(charge_slot x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(charge_slot x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
- rewrite(charge_slot x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
Qed.
Lemma low_charge {F}(origin x u:state 64 F) ev rec args p ls rt o:
mapped x ->frame_record ev ->mload_low origin x ev rec ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->mload_low origin u ev rec.
Proof.
intros Mx Fr(Sx & Kx & Wx)Bx Ax En Ru Fl.
destruct(charge_facts x u ev rec args p ls rt o Mx Fr Sx Bx Ax En Ru Fl)as(Su & Ku & _ & Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(mload_expansion_keys k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
Qed.

 
Lemma frame_fields_write {F}(x y:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->forall q,q<=232 ->gas_cell y ev q=gas_cell x ev q.
Proof.
intros Fr Gap W Buf Sx q Q.
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
unfold gas_cell;apply W;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cell_buffer_write {F}(x y:state 64 F) ev rec a v:
frame_record ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->
globals y=globals x ->unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Ra G W Buf Sx Sy(_ & Ba & Old).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
pose proof(frame_fields_write x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite W by(right;lia);exact Old]].
Qed.
Lemma place_buffer_write {F}(x y:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->
globals y=globals x ->unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap G W Buf Sx Sy(_ & Pl & L88).
pose proof(frame_fields_write x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma low_buffer_write {F}(origin x y:state 64 F) ev rec:
globals y=globals x ->unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec ->mload_low origin x ev rec ->mload_low origin y ev rec.
Proof.
intros G W Buf Sx Sy(_ & Kx & Wx).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo & Hi).
split;[exact(proj1 Sy)|split;[intros k I;rewrite G;exact(Kx k I)|intros a A;rewrite W by(left;lia);exact(Wx a A)]].
Qed.

Lemma byte_cell_run {F}(e y:state 64 F) ev rec a v cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(ms_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(byte_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(packet_stack_writer root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(cell_charge x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma byte_place_run {F}(e y:state 64 F) ev rec l cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(ms_body,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(byte_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(placement_stack_writer root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(place_charge x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(place_buffer_write x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma byte_low_run {F}(origin e y:state 64 F) ev rec cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
mload_low origin e ev rec ->evaluate(ms_body,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(byte_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>mload_low_data origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(low_stack_writer root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(low_charge origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(low_buffer_write origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem byte_store_dispatch_cell {F}(s t:state 64 F) ev rec a cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(nullary_cell_run s t ev rec(n2w 83)_ _ a(memory_store_route false)(memory_store_code false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(byte_cell_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem byte_store_dispatch_place {F}(s t:state 64 F) ev rec l cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(nullary_place_run s t ev rec l(n2w 83)_ _(memory_store_route false)(memory_store_code false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(byte_place_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 83))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem byte_store_low_dispatch {F}(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=dispatch_entry s(n2w 83))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;pose proof(memory_store_route false)as Route;pose proof(memory_store_code false)as Fn.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r Route(nullary_lookup _ _ Fn)eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(byte_low_run s(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 83))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.
Import QMC QaQ.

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
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import Qbe Qb8 QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam.
Import QXT.
 
Theorem byte_store_xinv(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
eval a frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(byte_store_dispatch_place a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(byte_store_low_dispatch a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(proj1(mstore8_dispatch_bank a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(byte_store_dispatch_cell a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem byte_store_reserved(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
eval a frame_opcode_fetch=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(byte_store_low_dispatch a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(mstore8_dispatch_bank a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(byte_store_dispatch_cell a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QAd QhG QjB QpA Qau Qa4 QbC Qag.
Import QKT QcyC QcyD.
Import QajM QcyE QaiU QkR.
 
Lemma wide_store_footprint {F}(en s t:state 64 F) ev cur gas q r:
mapped en ->frame_record ev ->active_child en ev ->
gas_cell en ev 32=Word cur ->gas_cell en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached wide_body en q s ->wide_mark q=true ->active_child s ev ->placed_frame_buffer s ev ->
evaluate(q,s)=(r,t) ->launch_flow r ->
globals t=globals s /\unchanged_around_bytes s t(w2n(load_table(memory s)ev 24))(w2n(load_table(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas GM Align Limit At Check Vs Buf Body Flow.
destruct(classified_wide_offset(fun _=>False)en s q ev cur gas M Fr Ev Len Gas(or_introl GM)Align Limit At Check)as(-> & len & off & L32 & Off & Bound).
destruct Bound as[Bound|(_ & _ & [])].
pose proof(path_mapped _ _ _ _ M At)as My.
set(mem:=load_table(memory s)ev 24).
assert(B:gas_cell s ev 24=Word mem)by apply load_cell_word.
pose proof(frame_slot_read s ev 24 mem Vs(scalar_frame_access s ev 24 My Fr ltac:(lia) eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[frame_slot 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(frame_slot 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 7) wide_store ltac:(vm_compute;reflexivity) s t _ (proj1 My) Body). }
destruct(ordinary_call_exit _ _ _ _ _ Body RunNormal)as(vs & p & ls & rt & rv & endStore & Args & Look & Emit & -> & ->).
assert(Sign:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(be32_emitter,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "value");Op asm.Add[frame_slot 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(Var Local(strlit "value")));try discriminate Args;injection Args as <-;eauto. }
destruct Values as(v & ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(AtOut:has_word entry output_key (mem+off)%w)by(unfold entry,output_key,has_word;cbn;reflexivity).
assert(LenW:load_table(memory s)ev 32=len)by(unfold load_table;unfold gas_cell in L32;rewrite L32;reflexivity).
pose proof Buf as(fp & Fp & Floor & Length & Cap).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite <-(n2w_w2n off) at 1;apply frame_slot_offset;pose proof(w2n_lt fp);unfold mem in *;lia).
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(rewrite Sum;pose proof(w2n_lt fp);unfold mem in *;lia).
destruct(u256_writes entry endStore (mem+off)%w rv (proj1 My) AtOut Fit Emit)as(G & W).
split;[exact G|].
intros a A;rewrite LenW in A;apply W;rewrite Sum;unfold mem in *;lia.
Qed.

 
Lemma wide_store_rule {F}(s t:state 64 F) ev rec origin cur gas(P:state 64 F->Prop) r:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->active_child s ev ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,memory_globals y=memory_globals x ->P x ->P y) ->
(forall root site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->finish_or_error o ->P u) ->
(forall x y,globals y=globals x ->unchanged_around_bytes x y(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec ->P x ->P y) ->
P s ->store_banks origin s ev rec ->evaluate(wide_body,s)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x /\store_banks origin x ev rec).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px & Bx);exact(conj(Same x y D Px)(store_banks_data origin x y ev rec D Bx))).
assert(Fund:bank_store_ready true s cur gas)by(left;lia).
refine(proj1(checked_extra_effects_sound wide_body s Q T store_helper _ M wide_mark _ wide_body ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px & Bx)Enter Run Fl.
split;[|exact(store_banked_helper wide_body s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply member_name_in in H';destruct H' as[<-|[<-|[<-|[]]]].
+ exact(HS wide_body site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HS wide_body site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+ exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px & Bx)Step Good.
pose proof Bx as(Bk & Buf & A).
pose proof(mstore_writer_in_range origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By & _).
assert(GM:w2n gas<18446744073709551615)by lia.
destruct(wide_store_footprint s x y ev cur gas q res M Fr Ev L G GM Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Step Good)as(Gl & W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

Lemma wide_cell_run {F}(e y:state 64 F) ev rec a v cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(wide_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(packet_stack_writer root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(cell_charge x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma wide_place_run {F}(e y:state 64 F) ev rec l cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(wide_body,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(wide_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(placement_stack_writer root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(place_charge x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(place_buffer_write x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma wide_low_run {F}(origin e y:state 64 F) ev rec cur gas o:
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
mload_low origin e ev rec ->evaluate(wide_body,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(wide_store_rule e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>mload_low_data origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(low_stack_writer root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(low_charge origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(low_buffer_write origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem wide_store_dispatch_cell {F}(s t:state 64 F) ev rec a cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(nullary_cell_run s t ev rec(n2w 82)_ _ a(memory_store_route true)(memory_store_code true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(wide_cell_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem wide_store_dispatch_place {F}(s t:state 64 F) ev rec l cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(nullary_place_run s t ev rec l(n2w 82)_ _(memory_store_route true)(memory_store_code true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(wide_place_run(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 82))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem wide_store_low_dispatch {F}(s t:state 64 F) ev rec cur gas:
eval s frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=dispatch_entry s(n2w 82))in *.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;pose proof(memory_store_route true)as Route;pose proof(memory_store_code true)as Fn.
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r Route(nullary_lookup _ _ Fn)eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(wide_low_run s(set_locals FEMPTY(dec_clock(dispatch_entry s(n2w 82))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem wide_store_xinv(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
eval a frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(wide_store_dispatch_place a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(wide_store_low_dispatch a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(proj1(store_op_dispatch_bank true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(wide_store_dispatch_cell a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem wide_store_reserved(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
eval a frame_opcode_fetch=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(wide_store_low_dispatch a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(store_op_dispatch_bank true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(wide_store_dispatch_cell a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QzM.

Module QP0.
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
Import QeH Qjn Qee QbM Qff QaF QaN.
Import Qaj QeK Qiu Qa4 QiA QiG Qeg QY QZ.
Import Qwz QBf Qgc Qg1.
Import Q1u Qmy Qef QdP Qaq Qa8.
Import Qag Qc7 Qbz Qel Qcq QiU QbE Qir.
Import QgD.
Lemma slot_buffer_word {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros Name M Ev Enter Run.
destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *;pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i [24;32;40] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;assert(Away:forall j,List.In j mark_safe_slots ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply offset_equal in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(frame_slots_separate p en ev _ _ _ (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en _ (proj1 M) Safe (p,en)(reached_root _ _) (Qbo.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run). }
intros i [->|[->| ->]];apply Keep;cbn;auto.
Qed.
Lemma pop_buffer_word {F}(s t:state 64 F)ev r:mapped s ->frame_record ev ->active_child s ev ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->forall i,buffer_offset i ->gas_cell t ev i=gas_cell s ev i.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(gas_cell s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read s ev 16 sp Ev);[apply(scalar_frame_access s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(stack_pop_frame s t ev sp rv Ev Read Run)as(Gl & _ & Rest).

intros i I;unfold gas_cell;apply Rest;intro Eq;apply offset_equal in Eq;unfold buffer_offset in I;change(dimword 64)with 18446744073709551616 in *;intuition lia.
- intros i _;unfold gas_cell;rewrite(f_equal fst(pop_exception_memory s t tag ex (proj1 M)Run):memory t=memory s);reflexivity.
Qed.
End QP0.

Module QqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d QcW QhR Qnr QPs.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Qbf.
Import QeR QafI Qea Qel QaiJ.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QsE Qah0 QhS Qug QFu QhV.
Import Qbt.
Import QHO QFZ Q4h Qlo Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import Qaa5 QdR QbE QPs Qlk QZ QeK.

Import Qaf3 QafI QJB Q50 QHO QiD Qdm QhB QeR.

Import QI1 QaiK Qagh Qaix QaiX Qaju Qcq Qay Qqd Qlo Qrb Qxl Q4t Qlp QHu Qqn QvO.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qx6 Qagi QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagi QpA QLi.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL QyP Q7n QgD Qaky.
Import Qabx Qyo Qnc Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.

Import QzM Qagh QqX Q7U Qafx Qbbm Qa70 Qa5s Qa9j Q4t QIF Qajf QhH Qjj.
Local Opaque guest_table guestAst evaluate dispatcher.





Example output_nullary rev:exists c,dispatch_route(n2w(output_byte rev))dispatcher=Some(c,Some(nullary_leaf(output_name rev))).
Proof. destruct rev;vm_compute;eexists;reflexivity. Qed.

 
Lemma expand_facts {F}(u z:state 64 F) ev rec amount rv:
mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->guest_arenas u ->placed_frame_buffer u ev ->executing_stack_state u ev rec ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->
executing_stack_state z ev rec /\placed_frame_buffer z ev /\guest_arenas z /\
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k) /\
(forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory z a=memory u a) /\
(forall a,w2n a+8<=scratchStart ->memory z a=memory u a).
Proof.
intros M Fr Gap Arena Buf Sx Arg Small Run.
pose proof Sx as(St & Bx & Rx).
pose proof St as(V & Cur & Empty & (b0 & h0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & _ & Order & Before)).
pose proof Buf as(fp' & Fp' & Floor & Length & Cap);rewrite Fp in Fp';injection Fp' as <-.
pose proof Bx as(bb & cc & top' & Bb & Cc & T & Tr & Side);rewrite Sp in T;injection T as <-.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k)by(intros k I;exact(expansion_export u z k rv I(proj1 M)Run)).
assert(High:forall addr,w2n top<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z addr=memory u addr).
{ apply(ordered_expansion_high u z ev(load_table(memory u)ev 24)(load_table(memory u)ev 32)(load_table(memory u)ev 40)amount fp top _(proj1 M)V Arg
(load_cell_word _ _ _)(load_cell_word _ _ _)(load_cell_word _ _ _)Fp Sp Cap Order Length Before ltac:(change scratchEnd with 2965299200;lia)Small Run). }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory u addr).
{ destruct(classic(amount=n2w 0))as[Z|NZ].
- subst amount;intros addr _;pose proof(zero_expansion_frame u z _ Arg Run)as Zf.
change(memory(state_frame z)addr=memory(state_frame u)addr);rewrite Zf;reflexivity.
- set(mem:=load_table(memory u)ev 24)in *;set(len:=load_table(memory u)ev 32)in *;set(cp:=load_table(memory u)ev 40)in *.
assert(Bm:gas_cell u ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Ln:gas_cell u ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Cp:gas_cell u ev 40=Word(n2w(w2n cp)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word u(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cp))as[Within|Grow].
+ assert(Lim:w2n mem+w2n cp<=w2n ev)by lia.
exact(proj1(within_expansion_memory u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)rv M Fr V Bm Ln Cp Sz' NZ' Floor Within Lim Run)).
+ assert(Safe:w2n len+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(growing_expansion_memory u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)fp top rv M Fr V Arena Bm Ln Cp Sz' NZ' Fp Sp Order Before Floor Cap Grow Safe Run)). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Field:forall q,q<=232 ->q<>32 ->q<>40 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q N1 N2;unfold gas_cell;apply High;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
assert(Rec:forall o,o<104 ->gas_cell z rec o=gas_cell u rec o).
{ intros o O;unfold gas_cell;assert(Ro:w2n(rec+n2w o)%w=w2n rec+o)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
apply High;[lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite Ro,Off in E by lia;lia. }
assert(Safe0:w2n(load_table(memory u)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[split;[|split]|split;[|split;[|split;[exact Keys|split;[intros a A N32 N40;apply High;[lia|exact N32|exact N40]|exact Low]]]]].
- exact(buffered_expansion_stack u z ev rec amount rv M Fr Arena Buf Arg Safe0 St Run).
- exists bb,cc,top;rewrite !Field by lia;rewrite Keys by(vm_compute;tauto);auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag).
unfold active_child in V,Ae;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
exists ev,rec;unfold active_child;rewrite !Keys by(vm_compute;tauto).
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold load_table in *;change(memory z(rec+n2w 48)%w)with(gas_cell z rec 48);change(memory z(rec+n2w 56)%w)with(gas_cell z rec 56).
rewrite !Rec by lia;exact Tw.
- exact(bounded_expansion_buffer u z ev amount rv fp top M Fr V Arena Fp Sp Order Before Buf Arg Small Run).
- exact(expansion_arenas u z rv M Arena Run).
Qed.

 
Definition five_out:=[64;104;120;128;184].
Definition out_kept {F}(x y:state 64 F)(ev:word 64):=globals y=globals x /\
forall a,(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->memory y a=memory x a.
Lemma out_kept_slot {F}(x y:state 64 F) ev q:
frame_record ev ->out_kept x y ev ->q<=232 ->(forall i,List.In i five_out ->q+8<=i \/i+8<=q) ->gas_cell y ev q=gas_cell x ev q.
Proof.
intros Fr(G & W)Q Away;pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
unfold gas_cell;apply W;intros i I;unfold outside_interval;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct(Away i I);[left|right];lia.
Qed.
Lemma out_kept_below {F}(x y:state 64 F) ev a:out_kept x y ev ->w2n a+8<=w2n ev+64 ->memory y a=memory x a.
Proof. intros(G & W)A;apply W;intros i I;unfold outside_interval;cbn in I;repeat destruct I as[<-|I];try contradiction;left;lia. Qed.
Lemma five_away q:List.In q[8;16;24;32;40;88;168;176;232] ->forall i,List.In i five_out ->q+8<=i \/i+8<=q.
Proof. intros Q i I;cbn in Q,I;repeat destruct Q as[<-|Q];try contradiction;repeat destruct I as[<-|I];try contradiction;lia. Qed.
Lemma out_kept_startup {F}(x y:state 64 F) ev rec:frame_record ev ->out_kept x y ev ->startup_stack x ev rec ->startup_stack y ev rec.
Proof.
intros Fr K Stack;pose proof K as(G & _).
pose proof Stack as(Ev & Cur & Empty & base & height & cap & fp & top & B & H & C & Rest).
assert(Keep:forall j,j=8 \/j=16 \/j=232 \/j=168 \/j=176 ->gas_cell y ev j=gas_cell x ev j).
{ intros j J;apply(out_kept_slot x y ev j Fr K);[destruct J as[->|[->|[->|[->| ->]]]];lia|apply five_away;cbn;destruct J as[->|[->|[->|[->| ->]]]];tauto]. }
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Keep by intuition;rewrite G;tauto.
Qed.
Lemma out_kept_exec {F}(x y:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->out_kept x y ev ->executing_stack_state x ev rec ->executing_stack_state y ev rec.
Proof.
intros Fr Gap K(St & Bx & Rx);pose proof K as(G & W).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Rec:forall o,o<104 ->gas_cell y rec o=gas_cell x rec o).
{ intros o O;unfold gas_cell;apply(out_kept_below x y ev _ K);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(out_kept_startup x y ev rec Fr K St)|split].
- destruct Bx as(bb & cc & top & Bb & Cc & T & Tr & Side);exists bb,cc,top.
rewrite(out_kept_slot x y ev 8 Fr K ltac:(lia)(five_away 8 ltac:(cbn;tauto))),(out_kept_slot x y ev 232 Fr K ltac:(lia)(five_away 232 ltac:(cbn;tauto))),G;auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag);exists ev',rec'.
pose proof St as(V & Cur & _).
unfold active_child in V,Ae|-*;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
rewrite G;split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold load_table in *;change(memory y(rec+n2w 48)%w)with(gas_cell y rec 48);change(memory y(rec+n2w 56)%w)with(gas_cell y rec 56).
rewrite !Rec by lia;exact Tw.
Qed.
Lemma out_kept_buffer {F}(x y:state 64 F) ev:frame_record ev ->out_kept x y ev ->placed_frame_buffer x ev ->placed_frame_buffer y ev.
Proof.
intros Fr K Buf;pose proof K as(G & _).
apply(buffer_fields_transfer x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;unfold buffer_offset in I;apply(out_kept_slot x y ev i Fr K);[destruct I as[->|[->| ->]];lia|apply five_away;cbn;destruct I as[->|[->| ->]];tauto].
Qed.
Lemma out_kept_arenas {F}(x y:state 64 F) ev:out_kept x y ev ->guest_arenas x ->guest_arenas y.
Proof. intros(G & _)A;exact(globals_give_arenas x y(eq_sym G)A). Qed.
Lemma out_kept_cell {F}(x y:state 64 F) ev rec a v:
frame_record ev ->w2n rec+104<=w2n ev ->(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
out_kept x y ev ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Out K(W & Ba & Old);pose proof K as(G & Wk).
split;[exact(out_kept_exec x y ev rec Fr Gap K W)|split;[|rewrite(Wk a Out);exact Old]].
intros b0 c0 B0 C0;rewrite(out_kept_slot x y ev 8 Fr K ltac:(lia)(five_away 8 ltac:(cbn;tauto)))in B0.
rewrite(out_kept_slot x y ev 232 Fr K ltac:(lia)(five_away 232 ltac:(cbn;tauto)))in C0;exact(Ba b0 c0 B0 C0).
Qed.
Lemma out_kept_place {F}(x y:state 64 F) ev rec l:
frame_record ev ->w2n rec+104<=w2n ev ->out_kept x y ev ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap K(W & Pl & L88).
split;[exact(out_kept_exec x y ev rec Fr Gap K W)|split].
- intros b0 c0 B0 C0;rewrite(out_kept_slot x y ev 8 Fr K ltac:(lia)(five_away 8 ltac:(cbn;tauto)))in B0.
rewrite(out_kept_slot x y ev 232 Fr K ltac:(lia)(five_away 232 ltac:(cbn;tauto)))in C0;exact(Pl b0 c0 B0 C0).
- rewrite(out_kept_slot x y ev 88 Fr K ltac:(lia)(five_away 88 ltac:(cbn;tauto)));exact L88.
Qed.
Lemma out_kept_low {F}(origin x y:state 64 F) ev rec:
frame_record ev ->out_kept x y ev ->mload_low origin x ev rec ->mload_low origin y ev rec.
Proof.
intros Fr K(St & Kx & Wx);pose proof K as(G & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf.
split;[exact(out_kept_startup x y ev rec Fr K St)|split;[intros k I;rewrite G;exact(Kx k I)|]].
intros a A;rewrite(out_kept_below x y ev a K ltac:(lia));exact(Wx a A).
Qed.

Import QEs QP0 QAd.
Definition out_bnd f:=bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "charge_gas") || bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").
Example out_bnd_checked rev:checked_extra_effects output_mark(effect_function out_bnd 5)(output_body rev)=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
Lemma pop_charge_keys {F}(s t:state 64 F) f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs & _ & L & _)E key In;rewrite(proj1 M)in L.
refine(preserves_key_sound key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma output_body_rule {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,out_kept x z ev ->P x ->P z) ->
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
assert(KQ:forall x z,out_kept x z ev ->Q x ->Q z).
{ intros x z K(Px & (Bk & Bf & Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(out_kept_exec x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(out_kept_buffer x z ev Fr K Bf)|exact(out_kept_arenas x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(checked_extra_effects_sound(output_body rev)e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M output_mark _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(pop_charge_keys x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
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
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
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
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i five_out)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.


 
Theorem nullary_cell_in input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec(op:word 64) f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(dispatch_entry s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->cellP y ev rec a(memory s a)) ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem nullary_place_in input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec l(op:word 64) f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,dispatch_route op dispatcher=Some(cost,Some(nullary_leaf f))) ->
FLOOKUP guest_table f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(dispatch_entry s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(dispatch_entry s op)))=(o,y) ->launch_flow o ->placeP y ev rec l) ->
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost & R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=dispatch_entry s op).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f [] body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Lemma output_cell_run {F}(start e y:state 64 F)(rev:bool) ev rec a v o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer e ev ->guest_arenas e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(packet_stack_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(out_kept_cell x z ev rec a v Fr Gap Out K Px).
Qed.
Lemma output_place_run {F}(start e y:state 64 F)(rev:bool) ev rec l o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->placeP e ev rec l ->
evaluate(output_body rev,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(placement_stack_writer _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z K Px;exact(out_kept_place x z ev rec l Fr Gap K Px).
Qed.
Lemma output_low_run {F}(start origin e y:state 64 F)(rev:bool) ev rec o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
mload_low origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Live Run Flow.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>mload_low_data origin x z ev rec E)_ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(low_stack_writer _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(mload_expansion_keys k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros x z K Px;exact(out_kept_low origin x z ev rec Fr K Px).
Qed.


Theorem output_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i five_out ->outside_interval(w2n ev+i)8 a) ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w(output_byte rev))(output_name rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(output_cell_run start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
Theorem output_dispatch_place input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer s ev ->guest_arenas s ->placeP s ev rec l ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_place_in input ctxt s0 k s t ev rec l(n2w(output_byte rev))(output_name rev)(output_body rev)D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(output_place_run start _ y rev ev rec l o Cs Inside M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem output_low_dispatch input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Call;pose proof(proj1 Sx)as St;set(en:=dispatch_entry s(n2w(output_byte rev)))in *.
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(output_name rev)[](output_body rev)FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(output_low_run start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals HostMemory.HostMemory)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma output_bank_run {F}(start origin e y:state 64 F)(rev:bool) ev rec o:
panSem.code start=guest_table ->reached QG.entry_call start(output_body rev)e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->
bank_words origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->launch_flow o ->bank_words origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(output_body_rule start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>bank_words_data origin x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(banked_stack_invocation _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z K(Sx & Ob);split;[exact(out_kept_exec x z ev rec Fr Gap K Sx)|].
intros a A;rewrite(proj2 K a).
+ exact(Ob a A).
+ intros i I;unfold outside_interval;cbn in I;destruct A as([(off & L & ->)|Hi] & _).
* left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
* right;repeat destruct I as[<-|I];try contradiction;lia.
Qed.
Theorem output_dispatch_bank input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;set(en:=dispatch_entry s(n2w(output_byte rev))).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost & R);pose proof(output_code rev)as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(output_name rev)[](output_body rev)FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(output_bank_run start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Buf Arena(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction.
Qed.

Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.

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
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import SourceSemantics.
 
Theorem output_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool) root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(output_dispatch_place input ctxt s0 k a out rev ev rec l D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(output_low_dispatch input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_ & Keys & Wint).
pose proof(proj2(output_dispatch_bank input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(output_dispatch_cell input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem output_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool) root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w(output_byte rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(output_low_dispatch input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(output_dispatch_bank input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(output_dispatch_cell input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QqO.

Module Qaoy.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QMe QdS Qa7 Qid QaiV.
Definition rdc_body:=function_body guestFn_op_returndatacopy.
Definition rdc_mark(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f (Op asm.Add [_;Var Local v]::_)=>bool_decide(f=strlit "memcpy") && bool_decide(v=strlit "ms")
|_=>false end.
Lemma rdc_mark_call p:rdc_mark p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold rdc_mark;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite andb_true_iff;intros(E & _);apply bool_decide_spec in E;subst;eauto. Qed.
Definition rdc_helper_names:=Eval vm_compute in grow_preparation 16(source_callees rdc_body).
Definition rdc_member:=Qb5.member_name rdc_helper_names.
Example rdc_scope:forallb(excluded_entry rdc_mark rdc_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)rdc_member)(functions guestAst)=true /\excludes_site(fun _=>false)rdc_member rdc_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example rdc_lookup:FLOOKUP guest_table(strlit "op_returndatacopy")=Some([],(rdc_body,One)).
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:frame_record ev.
Let P:=fun (x:state 64 HostMemory.HostMemory)=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer x ev.
Let transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
buffered_memory_same_data ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,buffer_memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv:=
@buffered_memory_call input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(load_table(memory s)ev 64)<=200000000.
Hypothesis Aligned:len_aligned s ev.




End Dispatch.
End Qaoy.

Module Qamw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qaq QZ QagH QU QgM Qnd Qcq Qef QaK QQ QbE QdR.
Import list.
Import alist.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Theorem buffer_read_entry_frame {F}(u t:state 64 F) args b ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a z:
code u=guest_table ->frame_record ev ->entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32)) ->
linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a z ->placed_frame_buffer u ev ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
linked_frame_state t ev rec bs pl rows n bo arr tx log builder msg fence first a z /\placed_frame_buffer t ev.
Proof.
intros Cu Fr En Ok Live Buf Run.
assert(Db:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _ (_::_) _ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _ [] _ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.

destruct(Ok _ _ _ Av eq_refl eq_refl)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
eapply(active_buffer_writes inner t ev rec bs pl rows n bo arr tx log builder msg fence first a z _ _ Fr From To).
- apply(buffer_read_range inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try (unfold inner,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- exact(linked_frame_transfer u inner ev rec bs pl rows n bo arr tx log builder msg fence first a z eq_refl Live).
- exact Buf.
Qed.
End Qamw.

Module Qapi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Open Scope N_scope.
Import Parameters.
Import Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qbg Qa6 Qa4 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qna Qnp PlacedSites Qp1 QnU Qg1 Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QoL QeT QmG SiteEm Qp8 Qig Qon Qpn.
Import QcbG Qcq QdR QbE QIF QdS Qdy QoM Qn1 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qao Qag QnP QgV Qe5 Qo3 Qc7 Qbz Qjq Qa8 Qax Qa7 Qan.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem copy_output_span {F}(e u:state 64 F) q args bs(ev cur gas:word 64):
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=panSem.Word cur ->gas_cell e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
lreach(function_body guestFn_copy_from_buffer)e q u ->calls_here q(strlit "buffer_read")args ->
placed_frame_buffer u ev ->forall vs dst sz,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 4=Some(ValWord dst) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory u)ev 24)<=w2n dst /\w2n dst+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit Lb R Here Buf.
destruct(gas_cell e ev 16)as[sp0]eqn:S16;destruct(gas_cell e ev 24)as[mem]eqn:M24;destruct(gas_cell e ev 40)as[cap]eqn:M40.
destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold function_body in R;cbn[guestFn_copy_from_buffer body]in R.
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & En1 & E1 & Sh1 & R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1 & S1 & G1).
destruct(shape_is_quad v1 Sh1)as(a & b & c & d & ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R1)as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & En2 & E2 & Sh2 & R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "dstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2 & S2 & G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R2)as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & En3 & E3 & Sh3 & R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3 & S3 & G3).
destruct(shape_is_quad v3 Sh3)as(h & i & j & k & ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite cont_key by discriminate;unfold s2;rewrite cont_key by discriminate;unfold s1;exact(cont_here _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(cont_here _ _ _ _)).
assert(Dsat:FLOOKUP guest_table(strlit "sat_word")=Some([(strlit "v",quad_shape)],(function_body guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R3)as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & En4 & E4 & Sh4 & R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4 & Mz4).
destruct(entry_locals s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(call_value h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R4)as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & En5 & E5 & Sh5 & R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5 & Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !cont_key by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold s5;rewrite cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _)).
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R5)as[(-> & _)|(b6 & ls6 & rt6 & v6 & z6 & En6 & E6 & Sh6 & R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6 & Mz6).
destruct(entry_locals s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply quote_one_size in Q6;[|exact(proj1 W5)];destruct Q6 as(fee & dl & -> & Bd).
assert(Cov:fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5 & M5 & G5 & C24 & C32 & C40).
refine(single_range_fits _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold active_child;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
 
assert(Gas6:gas_cell s6 ev 64=panSem.Word gas).
{ unfold gas_cell,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite cont_key by discriminate;unfold s5;exact(cont_here _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(cont_here _ _ _ _)).
 
destruct(lreach_deccall _ _ _ _ _ _ _ _ R6)as[(-> & _)|(b7 & ls7 & rt7 & v7 & z7 & En7 & E7 & Sh7 & R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7 & Mz7).
assert(Dadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7 & A7 & _ & _).
assert(Lb6:FLOOKUP(locals s6)(strlit "base")=Some(ValWord bs))by(unfold s6,s5,s4,s3,s2,s1;rewrite !cont_key by discriminate;exact Lb).
pose proof A7 as A7o;cbn[extra.OPT_MMAP eval]in A7;rewrite Lb6,Lw6,Lx6 in A7;cbn in A7.
destruct(entry_locals s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7o)as(-> & ->).
injection A7 as <-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:has_word aen(strlit "b")fee)by(unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,has_word aen(strlit "a")xa)by(eexists;unfold aen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa & Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:gas_cell s7 ev 64=panSem.Word gas)by(unfold gas_cell,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> & _)|[Rl|(w8 & E8 & R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8 & ls8 & rt8 & v8 & z8 & En8 & Eb8 & ->).
assert(Dcg:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(entry_locals s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite cont_here;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7 & M7 & G7 & C24_7 & C32_7 & C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:has_word gen(strlit "amount")tot)by(unfold gen,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ apply(frame_slot_read gen ev 64 gas EvG);[exact(scalar_frame_access gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(charge_gas_debit gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after & _ & Debit).
assert(Fin:fee<>gas_ceiling_word).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord gas_ceiling_word))as[Eq|NE].
- injection Eq as ->;change(w2n gas_ceiling_word)with 18446744073709551615 in Debit;lia.
- destruct(nonsaturated_add_extent aen z7 xa gas_ceiling_word(ValWord tot)Ha Hb E7 NE)as(sum & Es & Ex);injection Es as <-.
change(w2n gas_ceiling_word)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(charge_gas_frame gen z8 ev v8 EvG Eb8)as(Gz8 & Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(mapped_preserved _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold gas_cell,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite cont_key by discriminate;exact Lx6).
 
destruct(lreach_seq _ _ _ _ _ R8)as[(-> & _)|[Rl|(w12 & E12 & R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12 & ls12 & rt12 & v12 & z12 & En12 & Eb12 & ->).
assert(Dem:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(function_body guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(entry_locals s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(expand_body,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10 & M10 & G10 & C24_10 & C32_10 & C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:has_word een(strlit "expand_by")dl)by(unfold een,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:gas_cell z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite <-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev (w2n cur)(w2n dl) v12 M10 Fr);[unfold active_child;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:active_child z12 ev).
{ unfold active_child;rewrite(expansion_export een z12 (strlit "ev")v12 ltac:(cbn;auto 12) C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(saturated_operand h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6,s5;rewrite !cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !cont_key by discriminate;unfold s6;rewrite cont_key by discriminate;exact Lm5. }
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> & _)|[Rl|(w13 & E13 & R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> & _)|[Rl|(w14 & _ & Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply lreach_leaf in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_if _ _ _ _ _ _ Rl)as[(-> & _)|(gw & Gw & Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply lreach_leaf in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rb)as[(-> & _)|(b14 & ls14 & rt14 & v14 & z14 & En14 & E14 & Sh14 & R14)];[notsite Here|].
assert(C12:code s12=guest_table)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(entry_locals s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "v",quad_shape)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(call_value a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(sat_word_result _ z14 a b c d v14 FLm E14)as ->.
destruct(reader_keep s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14 & Gz14).
set(s14:=set_var(strlit "ms")_ _)in R14.
assert(C14:code s14=guest_table)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(lreach_deccall _ _ _ _ _ _ _ _ R14)as[(-> & _)|(b15 & ls15 & rt15 & v15 & z15 & En15 & E15 & Sh15 & R15)];[notsite Here|].
destruct(reader_keep s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15 & Gz15).
apply lreach_plain2 in R15;destruct R15 as(-> & ->).
set(u:=set_var(strlit "ds")v15(set_locals(locals s14)z15)).
assert(NZ:saturated_operand h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as <-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(mem_now:=load_table(memory u)ev 24).
assert(U24:gas_cell u ev 24=panSem.Word mem_now)by apply load_cell_word.
assert(U32:gas_cell u ev 32=panSem.Word(cur+dl)%w)by(unfold gas_cell,u;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(unfold u;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(saturated_operand h i j k)))by(unfold u;rewrite cont_key by discriminate;unfold s14;rewrite cont_key by discriminate;exact Ln12).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(saturated_operand a b c d)))by(unfold u;rewrite cont_key by discriminate;unfold s14;exact(cont_here _ _ _ _)).
assert(Cu:code u=guest_table)by(unfold u;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[calls_here]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3 & Y3 & Ea3);rewrite N3 in Y3;injection Y3 as <-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4 & Y4 & Ea4);rewrite N4 in Y4;injection Y4 as <-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as <-.
destruct(add_inputs _ _ _ _ Ea4)as(aa1 & bb1 & L1 & B1 & Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as <-.
assert(End:load_table(memory u)ev 32=(cur+dl)%w)by(unfold load_table;unfold gas_cell in U32;rewrite U32;reflexivity).
change(placed_frame_buffer u ev)in Buf;destruct Buf as(ptr & Ptr & BaseLow & Length & Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+saturated_operand a b c d)%w=w2n mem_now+w2n(saturated_operand a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End Qapi.

Module Qapj.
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
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Import QMe.
Definition copy_leaf (src len:exp 64):prog 64:=Seq (panLang.Call(Some(None,None))(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len])(panLang.Return(panLang.Const(n2w 0))).
Example copy_lookup:FLOOKUP guest_table(strlit "copy_from_buffer")=Some([(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(reader_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma copy_leaf_frame {F}(s t:state 64 F)src len r(P:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->P x ->P y) ->code s=guest_table ->
(forall ls z o,entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]reader_body ls One ->
has_word(set_locals ls(dec_clock s))(strlit "base")(n2w 3) ->evaluate(reader_body,set_locals ls(dec_clock s))=(o,z) ->finish_or_error o ->P z) ->
evaluate(copy_leaf src len,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Frame C Body Run Flow;unfold copy_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
remember [panLang.Const(n2w 3);src;len]as args.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|injection Run as <- <-;contradiction].
assert(Vals:exists x y,vs=[ValWord(n2w 3);x;y]).
{ subst args;cbn[extra.OPT_MMAP eval]in A;destruct(eval s src), (eval s len);try discriminate A;injection A as <-;eauto. }
destruct Vals as(x & y & ->).
unfold lookup_code in Run;rewrite C,copy_lookup in Run.
destruct(_ && _)%bool eqn:Ok in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(reader_body,set_locals ?ls (dec_clock s))]=>set(l:=ls)in * end.
assert(En:entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]reader_body l One).
{ exists [ValWord(n2w 3);x;y];split;[now subst args|split;[unfold lookup_code;rewrite C,copy_lookup,Ok;reflexivity|exact Tick]]. }
subst args.
assert(Base:has_word(set_locals l(dec_clock s))(strlit "base")(n2w 3))by reflexivity.
destruct(evaluate(reader_body,set_locals l(dec_clock s)))as[[o|]u]eqn:Inner;[|injection Run as <- <-;contradiction].
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Flow)].
Qed.
End Qapj.

Module Qapk.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import Qel QMe Qamw Qapi Qa7.




Section Dispatch.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:frame_record ev.
Let P:=fun (x:state 64 HostMemory.HostMemory)=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer x ev.
Let transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
buffered_memory_same_data ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,buffer_memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv:=
@buffered_memory_call input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(load_table(memory s)ev 64)<=200000000.
Hypothesis Aligned:len_aligned s ev.


End Dispatch.
End Qapk.

Module QLY.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import Qapk Qapj QMe.
Definition copy_code(data:bool):word 64:=if data then n2w 55 else n2w 57.
Definition copy_name(data:bool):=if data then strlit "op_calldatacopy" else strlit "op_codecopy".
Definition copy_handler(data:bool):=function_body(if data then guestFn_op_calldatacopy else guestFn_op_codecopy).
Definition copy_word(base:exp 64)(off:N):exp 64:=panLang.Load One(Op asm.Add[base;panLang.Const(n2w off)]).
Definition copy_src(data:bool):=if data then copy_word(Var Local(strlit "msg"))88 else frame_slot 48.
Definition copy_length(data:bool):=if data then copy_word(Var Local(strlit "msg"))96 else frame_slot 56.
Example copy_lookup_handler data:FLOOKUP guest_table(copy_name data)=Some([],(copy_handler data,One)).
Proof. destruct data;vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list (stcname * struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:checked_live_saved_pairs start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start frame_dispatch_call s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qar.table_instance.
Hypothesis Fr:frame_record ev.
Let P:=fun (x:state 64 HostMemory.HostMemory)=>linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\placed_frame_buffer x ev.
Let transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
buffered_memory_same_data ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,buffer_memory_boundary g=true ->calls_here st g argv ->preserves_invocation frame_dispatch_call s P st g argv:=
@buffered_memory_call input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(load_table(memory s)ev 64)<=200000000.
Hypothesis Aligned:len_aligned s ev.






End Dispatch.
End QLY.

Module Qxe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 Qa9 QFg Qa8 Qj6.
Import Qxl Qlp Qct.
Import QrG QahW.
Import SourceSemantics.
Import Qr6 Q1d QcW QhR Qnr QPs.
Import QaiW Qbl QJS QaZ QmY QtG Qaiw QMi QahZ Qbf.
Import QeR QafI Qea Qel QaiJ.
Import QvO.
Import QCm Qld.
Import QuD Qoz QsR.
Import Qr5 QbS QaC QfD Qcm Qlt Qct QwQ Qca Qbz.
Import QnF QDa Qfm QcY Qa8.
Import QIi Qwk QnS.
Import QiZ Qnw Qdm Qrb Qkd QbD QcQ Qjt Qfc QEV QFX.
Import QhB Qp7 Qh3 Qdv Qai Qeq Qb1 QG Qaf Qav QbA Qak QdF Qay QbF.
Import QDb QJ0.
Import QIY Qx9 QFY QjC Qnb QEW QpN.
Import QiD Q50 Qqn QYZ.
Import QEE QmC.
Import QsE Qah0 QhS Qug QFu QhV.
Import Qbt.
Import QHO QFZ Q4h Qlo Qqd.
Local Opaque guest_table guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qad Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qld Qj6.
Import Qwz Qg1 Qct Qbo QdP ProtectedGlobal QbM.
Import QahE QRg QhV QbD Qiu QjC.
Import Qaj QhH Qaq Qa8 QhS Qadm Qta Qbf QcY Qec Qdk.
Import QMi Qat QCa QLK Qpx.
Import QaB.
Import QsQ.

Import Qaa5 QdR QbE QPs Qlk QZ QeK.

Import Qaf3 QafI QJB Q50 QHO QiD Qdm QhB QeR.

Import QI1 QaiK Qagh Qaix QaiX Qaju Qcq Qay Qqd Qlo Qrb Qxl Q4t Qlp QHu Qqn QvO.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Qx6 Qagi QAd QajN QCC QyP.
Import QN QT QU Qg3 Q4t QZ QY Qaq QQ QU2 Qlk Qcq QdP QbE QhV Qay Qct QbM QaU Qa8 QhH QaC QaK.
Import QiD QhB QiZ Qnw QnS Qdm QnF Qfc.
Import QgD Qa9 QbD.
Import QaiO QXc QZg Q20 QJ Qaf Qab QdR QaI Qbz QhI Qc7.
Import QKT Qakz.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qagi QpA QLi.
Local Opaque guest_table guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QWL QyP Qjj Q7n QgD Qaky Q7U.
Import Qabx Qajf Qyo Qnc Qbl Qj6 Qiv Qht QiU QdP QaW Qir ProtectedGlobal QbM.

Import Parameters.
Import QT QN QJ Qaq QZ QagH QU QgM QcS QlJ QhG Qnd Qcq Qef QaK QQ QbE QdR.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qai.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3.
Import QadJ QqX.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import QagH QjB QhF Qe5 QaiU QajM Qgf QaZ Qug Qaj Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QdS Qa7 Qid.

Import QqO QzM QlJ QcS Qaoy QaiV QMe.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Lemma memcpy_footprint {F}(u t:state 64 F) args b ls rt rv ev:
panSem.code u=guest_table ->entry_call u(strlit "memcpy")args b ls rt ->
(forall o src sz,extra.OPT_MMAP(eval u)args=Some[ValWord o;ValWord src;ValWord sz] ->
w2n(load_table(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32)) ->
placed_frame_buffer u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u /\unchanged_around_bytes u t(w2n(load_table(memory u)ev 24))(w2n(load_table(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _ (_::_) _ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _ [] _ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
assert(W:unchanged_around_bytes inner t(w2n w1)(w2n w)).
{ apply(copied_range inner t w1(w2n w)rv);[reflexivity|now rewrite n2w_w2n| | |exact Run];
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
split;[exact(memcpy_globals inner t _ Cu Run)|intros a A;apply W;lia].
Qed.

 
Lemma hi_kept_banks {F}(origin x y:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->globals y=globals x ->(forall a,w2n rec<=w2n a ->memory y a=memory x a) ->
store_banks origin x ev rec ->store_banks origin y ev rec.
Proof.
intros Fr Gap G Up(((St & Bx & Rx) & Ob) & Buf & A).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Field:forall q,q<=232 ->gas_cell y ev q=gas_cell x ev q)
by(intros q Q;unfold gas_cell;apply Up;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Rec:forall o,o<104 ->gas_cell y rec o=gas_cell x rec o)
by(intros o O;unfold gas_cell;apply Up;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[split;[split;[|split]|]|split].
- pose proof St as(Ev & Cur & Empty & base & height & cap & fp & top & B & H & C & Rest).
split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Field by lia;rewrite G;tauto.
- destruct Bx as(bb & cc & top & Bb & Cc & T & Tr & Side);exists bb,cc,top;rewrite !Field by lia;rewrite G;auto.
- destruct Rx as(ev' & rec' & Ae & Cc' & Fe' & Lo' & Gp' & Tag).
pose proof St as(V & Cur & _).
unfold active_child in V,Ae;rewrite V in Ae;injection Ae as <-;rewrite Cur in Cc';injection Cc' as <-.
exists ev,rec;unfold active_child;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold load_table in *;change(memory y(rec+n2w 48)%w)with(gas_cell y rec 48);change(memory y(rec+n2w 56)%w)with(gas_cell y rec 56).
rewrite !Rec by lia;exact Tw.
- intros a([(off & L & ->)|Hi] & N);rewrite Up;[exact(Ob _(conj(or_introl(ex_intro _ off(conj L eq_refl)))N))| |exact(Ob a(conj(or_intror Hi)N))|lia].
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(buffer_fields_transfer x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;apply Field;unfold buffer_offset in I;lia.
- exact(globals_give_arenas x y(eq_sym G)A).
Qed.


Import QEs QP0 QAd Qjj QhH Qajf.
Definition copy_bnd f:=bool_decide(f=strlit "stack_pop") || bool_decide(f=strlit "charge_gas") || bool_decide(f=strlit "pc_add") ||
bool_decide(f=strlit "trap_with") || bool_decide(f=strlit "extend_memory").
Example rdc_copy_checked:checked_extra_effects rdc_mark(effect_function copy_bnd 5)rdc_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_keys {F}(s t:state 64 F) f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs & _ & L & _)E key In;rewrite(proj1 M)in L.
refine(preserves_key_sound key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma copy_body_rule {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function copy_bnd 5)body=true ->
panSem.code start=guest_table ->reached QG.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine(proj1(checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T copy_bnd _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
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
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.


 
Lemma rdc_writer {F}(e:state 64 F) ev cur gas:
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
forall q,rdc_mark q=true ->forall x r z,reached rdc_body e q x ->placed_frame_buffer x ev ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)).
Proof.
intros Mx Fr Ev Len Gas FundsU Align Limit q Check y r fin Y Buf Body Flow.
destruct rdc_scope as(Scope & Closed & Root).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Scope Closed Root(proj1 Mx)Y Check)as Lex.
destruct(rdc_mark_call q Check)as(args & ->).
pose proof(returndata_copy_span e y(panLang.Call(Some(None,None))(strlit "memcpy")args)args ev cur gas Mx Fr Ev Len Gas FundsU Align Limit Lex(conj eq_refl eq_refl)Buf)as Span.
pose proof(path_code _ _(proj1 Mx)_ _ Y)as Cy.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)y fin _ Cy Body). }
destruct(ordinary_call_exit _ _ _ _ _ Body Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
destruct(call_none _ _ _ _ Body)as(p & ls & rt & rv & out & En & Copy & ->).
destruct(memcpy_footprint y out args p ls rt rv ev Cy En Span Buf Copy)as(G & W).
exact(conj G W).
Qed.
Example rdc_nullary:exists c,dispatch_route(n2w 62)dispatcher=Some(c,Some(nullary_leaf(strlit "op_returndatacopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Lemma rdc_cell_run {F}(start e y:state 64 F) ev rec a v cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->
evaluate(rdc_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(copy_body_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(packet_stack_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma rdc_place_run {F}(start e y:state 64 F) ev rec l cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP e ev rec l ->
evaluate(rdc_body,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(copy_body_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(placement_stack_writer _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(place_buffer_write x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma rdc_low_run {F}(start origin e y:state 64 F) ev rec cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
mload_low origin e ev rec ->evaluate(rdc_body,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(copy_body_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>mload_low_data origin x z ev rec E)_ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(low_stack_writer _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(mload_expansion_keys k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1 Live)) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(low_buffer_write origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma rdc_bank_run {F}(start origin e y:state 64 F) ev rec cur gas o:
panSem.code start=guest_table ->reached QG.entry_call start rdc_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
bank_words origin e ev rec ->evaluate(rdc_body,e)=(o,y) ->launch_flow o ->bank_words origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(copy_body_rule start e y rdc_body rdc_mark ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>bank_words_data origin x z ev rec E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(banked_stack_invocation _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark x r z At Bx Body Fl;exact(rdc_writer e ev cur gas M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi);destruct A as([(off & L & ->)|Hi'] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Theorem rdc_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer s ev ->guest_arenas s ->cellP s ev rec a(memory s a) ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_cell_in input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy") rdc_body a D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(rdc_cell_run start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem rdc_dispatch_place input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer s ev ->guest_arenas s ->placeP s ev rec l ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(nullary_place_in input ctxt s0 k s t ev rec l(n2w 62)(strlit "op_returndatacopy") rdc_body D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(rdc_place_run start _ y ev rec l cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem rdc_low_dispatch input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=dispatch_entry s(n2w 62))in *.
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->mload_low s z ev rec).
{ intros z r Run Good;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]rdc_body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start rdc_body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>mload_low s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>mload_low_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(rdc_low_run start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow ||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals HostMemory.HostMemory)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem rdc_dispatch_bank input ctxt s0 k(s t:state 64 HostMemory.HostMemory) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 62)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=dispatch_entry s(n2w 62)).
pose proof(reached_dispatch_entry _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost & R);pose proof rdc_lookup as Fn.
pose proof(reached_dispatch_route _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(nullary_lookup _ _ Fn)as Lookup.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Eq & _);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]rdc_body FEMPTY One).
{ exists [];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(nullary_leaf_clock en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start rdc_body (set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(nullary_catalog_dispatch en z _ _ _(fun x=>bank_words s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>bank_words_data s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(rdc_bank_run start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow ||contradiction.
Qed.

Import QsE QEE QI1 Qro QIr Ql7 Qih QGD QAk Qi0 QpQ Qhf Qiy Qh3 QcQ.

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
Import QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import Qbe QaH Qaw Qbh Qfy Qaz Qa9 Qi1.
Import Qnq.
Import QaiI Qam Qb8 QaQ Qx6 QXT.
Import SourceSemantics.
Import QqO.

 
Theorem rdc_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(rdc_dispatch_place input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88)) Lc Gc Gc2 Alc Rfc Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(rdc_low_dispatch input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(rdc_dispatch_bank input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(rdc_dispatch_cell input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl)) Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem rdc_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory) root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(rdc_low_dispatch input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(rdc_dispatch_bank input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(rdc_dispatch_cell input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl)) Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.


Import list.
Import alist.
Import extra.
Import Qamw Qnd Qapi Qapj Qapk QLY.
 
Lemma buffer_read_footprint {F}(u t:state 64 F) args b ls rt rv ev:
panSem.code u=guest_table ->QJ.entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory u)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory u)ev 24)+w2n(load_table(memory u)ev 32)) ->
placed_frame_buffer u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u /\unchanged_around_bytes u t(w2n(load_table(memory u)ev 24))(w2n(load_table(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _ (_::_) _ |- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _ [] _ |- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v |- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av eq_refl eq_refl)as(From & To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp & _ & Floor & Len & Cap).
assert(R:globals t=globals inner /\unchanged_around_bytes inner t(w2n w)(w2n w0)).
{ apply(buffer_read_range inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try(unfold inner,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
destruct R as(G & W);split;[exact G|intros a A;apply W;lia].
Qed.
Lemma reader_call_footprint {F}(e:state 64 F) ev cur gas bs:
mapped e ->frame_record ev ->active_child e ev ->
gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
forall site args x p ls rt r z,reached reader_body e site x ->calls_here site(strlit "buffer_read")args ->placed_frame_buffer x ev ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)).
Proof.
intros Me Fr Ev Len Gas Fu Al Lim Base site args x p ls rt r z Y Here Buf En Body Flow.
assert(Mark:reader_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(buffer_read_lexical e x site(proj1 Me)Y Mark)as Lex.
pose proof(copy_output_span e x site args bs ev cur gas Me Fr Ev Len Gas Fu Al Lim Base Lex Here Buf)as Span.
pose proof(path_code _ _(proj1 Me)_ _ Y)as Cy.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body).
Qed.

Definition copy_bnd_w(w:mlstring)f:=copy_bnd f || bool_decide(f=w).
Example reader_checked:checked_extra_effects(fun _=>false)(effect_function(copy_bnd_w(strlit "buffer_read"))5)reader_body=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma copy_call_rule {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop) o:
checked_extra_effects mark(effect_function(copy_bnd_w w)5)body=true ->
panSem.code start=guest_table ->reached QG.entry_call start body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->store_banks e x ev rec ->evaluate(q,x)=(r,z) ->launch_flow r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->calls_here site w args ->store_banks e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
globals z=globals x /\unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32))) ->
(forall x z,globals z=globals x ->unchanged_around_bytes x z(w2n(load_table(memory x)ev 24))(w2n(load_table(memory x)ev 32)) ->
placed_frame_buffer x ev ->executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px & Bx);exact(conj(Same x z D Px)(store_banks_data e x z ev rec D Bx))).
refine(proj1(checked_extra_effects_sound body e Q T _(checked_function_invocation _ _ Q T(copy_bnd_w w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold copy_bnd_w,copy_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+ apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Sp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
+ apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
* exact(banked_stack_invocation body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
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
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+ apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G & W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px & Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G & W).
pose proof Bx as(Bk & Bf & Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo & Hi).
assert(Bz:store_banks e z ev rec)by(apply(hi_kept_banks e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma reader_cell_run {F}(start e y:state 64 F) ev rec a v cur gas bs o:
panSem.code start=guest_table ->reached QG.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->
evaluate(reader_body,e)=(o,y) ->launch_flow o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(copy_call_rule start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(packet_stack_writer _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W & Ba & Old)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(cell_buffer_write x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma reader_place_run {F}(start e y:state 64 F) ev rec l cur gas bs o:
panSem.code start=guest_table ->reached QG.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->placeP e ev rec l ->
evaluate(reader_body,e)=(o,y) ->launch_flow o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(copy_call_rule start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(placement_stack_writer _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W & Pl & L88)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->gas_cell z ev q=gas_cell u ev q).
{ intros q Q;unfold gas_cell;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(place_buffer_write x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma reader_low_run {F}(start origin e y:state 64 F) ev rec cur gas bs o:
panSem.code start=guest_table ->reached QG.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
mload_low origin e ev rec ->evaluate(reader_body,e)=(o,y) ->launch_flow o ->mload_low origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(copy_call_rule start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>mload_low_data origin x z ev rec E)_ _ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(low_stack_writer _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0 & Ku0 & Wu0)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & Kz & _ & Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(mload_expansion_keys k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1 Live)) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(low_buffer_write origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma reader_bank_run {F}(start origin e y:state 64 F) ev rec cur gas bs o:
panSem.code start=guest_table ->reached QG.entry_call start reader_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer e ev ->guest_arenas e ->gas_cell e ev 32=Word cur ->gas_cell e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
bank_words origin e ev rec ->evaluate(reader_body,e)=(o,y) ->launch_flow o ->bank_words origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf & Roof & _);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(copy_call_rule start e y reader_body(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>bank_words_data origin x z ev rec E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(banked_stack_invocation _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0 & Ob)Su Bu Au Arg Small Body.
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz & _ & _ & _ & Hz & _).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(reader_call_footprint e ev cur gas bs M Fr(proj1(proj1(proj1 Live))) Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo & Hi);destruct A as([(off & L & ->)|Hi'] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


 
Theorem cell_from_action {F}(s t:state 64 F) ev rec(op:word 64) a:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->handler_outside ev rec a ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->cellP z ev rec a(memory s a)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Hand Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz & _ & Az);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem place_from_action {F}(s t:state 64 F) ev rec l(op:word 64):
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->placeP z ev rec l) ->
evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t op kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz & Pz & Lxz);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry u ev rec err v [] eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q [8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(executing_stack_data u t ev rec(f_equal(@memory_globals _)End)(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold gas_cell in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold gas_cell;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem low_from_action {F}(s t:state 64 F) ev rec(op:word 64):
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->mload_low s z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k mload_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_opcode_keys)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K0 & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal(@memory_globals F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma copy_dispatcher_action {F}(s t:state 64 F)(data:bool)(P:state 64 F->Prop) z r:
mapped s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall e o y,state_frame e=state_frame s ->reached frame_dispatch_call s reader_body e ->has_word e(strlit "base")(n2w 3) ->
evaluate(reader_body,e)=(o,y) ->finish_or_error o ->P y) ->
evaluate(dispatcher,dispatch_entry s(copy_code data))=(r,z) ->finish_or_error r ->P z.
Proof.
intros M Fetch Call Frame BodyR Step Flow.
pose proof(reached_dispatch_entry frame_dispatch_call s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(en:=dispatch_entry s(copy_code data))in *.
assert(Route:exists cost,dispatch_route(copy_code data)dispatcher=Some(cost,Some(nullary_leaf(copy_name data))))by(destruct data;eexists;reflexivity).
assert(Look:lookup_code guest_table(copy_name data)(@nil(panSem.v 64))=Some((copy_handler data),(FEMPTY,One)))by exact(nullary_lookup _ _(copy_lookup_handler data)).
assert(LeafRule:forall v o' last,state_frame v=state_frame s ->reached frame_dispatch_call s(copy_leaf(copy_src data)(copy_length data))v ->
evaluate(copy_leaf(copy_src data)(copy_length data),v)=(o',last) ->finish_or_error o' ->P last).
{ intros v o' last Same Hv Run' Fl'.
eapply(copy_leaf_frame v last _ _ o' P Frame(path_code _ _(proj1 M)_ _ Hv));[|exact Run'|exact Fl'].
intros ls fin' out En Base Body' Good'.
apply(BodyR(set_locals ls(dec_clock v))out fin' Same);[|exact Base|exact Body'|exact Good'].
eapply reached_child;[eapply reached_child;[exact Hv|apply seq_left_run]|eapply called_run;exact En]. }
apply(nullary_dispatch_frame en z(copy_code data)(copy_name data)(copy_handler data)r P Frame Route Look eq_refl M);[|exact Step|exact Flow].
intros fin o Tick Body Good.
assert(Entry:QJ.entry_call en(copy_name data)[](copy_handler data)FEMPTY One)
by(exists [];split;[reflexivity|split;[rewrite(proj1 M:panSem.code en=guest_table);exact Look|exact Tick]]).
destruct Route as(cost & R);pose proof(reached_dispatch_route _ _ _ _ _ _ _ R(eq_refl:has_word en(strlit "op")(copy_code data))Dispatch)as Leaf.
set(u:=set_locals FEMPTY(dec_clock en))in *.
assert(Hit:reached frame_dispatch_call s(copy_handler data)u)by(eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exact Entry]).
destruct data.
- change(evaluate(Dec(strlit "msg")One(frame_slot 112)(copy_leaf(copy_src true)(copy_length true)),u)=(o,fin))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;destruct(eval u(frame_slot 112))as[v|]eqn:Val;[|injection Body as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection Body as <- <-;contradiction].
lazymatch type of Body with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r' last]eqn:Body2 end;injection Body as <- <-.
lazymatch goal with |-P ?dest=>apply(Frame last dest eq_refl) end.
apply(LeafRule(set_var(strlit "msg")v u)r' last eq_refl);[|exact Body2|exact Good].
eapply reached_child;[exact Hit|apply dec_run;[exact Val|exact Sh]].
- exact(LeafRule u o fin eq_refl Hit Body Good).
Qed.

 
Ltac copy_entry_facts s e ev Same Buf Arena:=
let MG:=fresh "MG" in let Gs:=fresh "Gs" in
assert(MG:memory_globals e=memory_globals s)by exact(f_equal(@memory_globals _)Same);
assert(Gs:forall q,gas_cell e ev q=gas_cell s ev q)by(intros q;unfold gas_cell;rewrite(f_equal fst MG:memory e=memory s);reflexivity);
let Be:=fresh "Be" in let Ae:=fresh "Ae" in
assert(Be:placed_frame_buffer e ev)by exact(buffer_data_transfer s e ev MG Buf);
assert(Ae:guest_arenas e)by exact(globals_give_arenas s e(eq_sym(f_equal snd MG))Arena).

Theorem copy_dispatch_cell input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->kept_class ev rec a ->handler_outside ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(cell_from_action s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
exact(reader_cell_run start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Theorem copy_dispatch_place input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
placeP s ev rec l ->evaluate(frame_dispatch_call,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(place_from_action s t ev rec l _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>placeP_data x y ev rec l(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
exact(reader_place_run start e y ev rec l cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(placeP_data s e ev rec l MG Live)Body Fl).
Qed.
Theorem copy_low_dispatch input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(low_from_action s t ev rec _ Fetch M Fr Low Gap);[|exact Call].
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>mload_low_data s x y ev rec(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
exact(reader_low_run start s e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap
(executing_stack_data s e ev rec MG Sx)Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base
(mload_low_data s s e ev rec MG(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))Body Fl).
Qed.
Theorem copy_dispatch_bank input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool) ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord(copy_code data)) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
gas_cell s ev 32=Word cur ->gas_cell s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(copy_dispatcher_action s t data _ z r M Fetch Call(fun x y E=>bank_words_data s x y ev rec(f_equal(@memory_globals _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:launch_flow o)by(destruct o;exact Good ||contradiction).
exact(reader_bank_run start s e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(bank_words_data s s e ev rec MG(conj Sx(fun _ _=>eq_refl)))Body Fl).
Qed.

 
Theorem copy_xinv input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool) root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(copy_code data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & Ps & Pl & L88).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(copy_dispatch_place input ctxt s0 k a out data ev rec l cur gas D Root Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo & Plo & L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act & Tl & _).
destruct(copy_low_dispatch input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
pose proof(proj2(copy_dispatch_bank input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev & Cur & Empty & St) & Bank & Rx).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->bank_apart a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as <-;rewrite C0 in Cc;injection Cc as <-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->relocated_segment a p b len ->forall x,contained_word b len x ->
w2n bs+72<=w2n x /\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_ & Mb).
assert(Pp:pair_packet a p r)by(destruct I as[E|I];[injection E as <- <-;exact(full_pair a ev rec Act)|exact(full_pair a p r(Tl p r I))]).
destruct(reserved_allocated a p r b len x Pp Rs Cw)as(h & H & Lo2 & Hb).
unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
unfold contained_word in Cw;split;lia. }
apply(packet_state_precise a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h & H & Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(active_cell_shape_hp a ev rec hp x(full_pair a ev rec Act)Fe Hp A)as[X|X].
+ destruct(packet_heap_reserved a ev rec hp x(full_pair a ev rec Act)Fe Hp A X)as(b & len & Rs & Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1 & S2);exact(Wint x S2).
+ pose proof(bank_misses_packet a ev rec base(w2n cap)hp(full_pair a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P])x A)as Bm.
destruct(anc_active_cell ev rec x Fe Low Gap X)as(Cls & Hd & Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(copy_dispatch_cell input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1 & S2);exact(Wint x S2).
Qed.

Theorem copy_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool) root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(copy_code data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
placed_frame_buffer a ev ->guest_arenas a ->
gas_cell a ev 32=Word cur ->gas_cell a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(frame_dispatch_call,a)=(None,out) ->
reserved_chain a bs tx msg fence first((ev,rec)::tail) ->reserved_chain out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Live as(Sx & _ & _ & _).
pose proof(executing_stack_floor a ev rec Sx)as Low.
pose proof C as(owns0 & Rt0 & _).
pose proof Rt0 as(hp0 & _ & _ & _ & Hp0 & _ & Hi0 & BT & TF & FM & MF & FH & Bs & _).
change(w2n heap_limit)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(copy_low_dispatch input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_ & Keys & Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Sx as((Ev & Cur & Empty & St) & _ & _).
pose proof St as(base & sp & cap & fp & top & B0 & S & C0 & Size & Limit & Lw & Fitb & _).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
apply(active_cells_narrow a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(mload_runtime a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+ intros row In;unfold gas_cell.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply frame_slot_offset;lia).
set(x:=(bs+n2w(record_offset row))%w)in *.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+ intros hp Hp addr A2.
pose proof Ro as(h & _ & _ & _ & H & _ & Hi & _);change(w2n heap_limit)with scratchStart in Hi.
unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(copy_dispatch_bank input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x /\x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i five_out ->outside_interval(w2n ev+i)8 x).
{ intros i I;unfold outside_interval;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(copy_dispatch_cell input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qxe.

Module QIN.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qak Qn5 Qoc Qly Qdg QoN QV6 Q3H Q5e Qvk QCk Q1k Q0h Qpc QBX QZ5 QAO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6c Qoq Qyw QgO Qb0.
Import Qabv.

Import Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Parameters.
Import QD3 Qmz Qef QgM QDE Qoz QrH QpN Qct QaH.
Import Qku.
Import QbY QaV Qcl QbJ Qb1.
Import QtP.
Import Qan Qax Qa0 QcZ QKG QcX QeV QGb QbH.
Import Qqb QLh Qgh Qvk.
Import QgU QeN QcY.
Import QqB QAs QdL QeX Qdj QxG Qah Qcm.
Import QG6 QxC QjD Qbs Qbg Qtc.
Import SourceSemantics.
Import Qtc QeP Qdg Qoh Qak Qav Qai.
Local Opaque guestAst.


Import Q9H.
Import QMt Qabw Qak Qav Qc0 QQ.
Import QabM Q7n Qvw.
Import Qab6 Qab7.
Import Qadu QacS QEs Qadb Qig QJM Qcq QabN Qay Qk3 QbE.
Import QadJ QqX.
Import HostMemory.
Import Qad5 QadK QpA Qa4 Qbt Qan.
Import QmC QYC Qabx Qafx Q7U QyP Qyo Qnc QgD.
Import lemmas.
Import QagH QjB QhF Qe5 QaiU QajM Qgf Qug Qbz Qc7 QdR QhI QPg QhS Qpx QCa QEW QFu QXc QZg QIF QbE Qkp.
Import QMe QdS Qa7 Qid QaiV.
Import QaGy QaG0 QaJt QaJs Qdv QbF QdF QtP Qad QmG QeT Qnn Qaf.
Import QaJu QbC QdP Qbo QeX QJ5.

Import QnO QT QU.
Import QBN QaZ Qa1 QaM QaC QgX QfP QaB QbQ QaU Qdk Qcu QaA QaL QQ.
Import QaLR Qy9 Qau Qg8 Qxz.
Import QaMo QlJ Qa9 QlB Qci.
Import QdG QJC QawQ QazO ProtectedGlobal QaW QGU Qaj QaI QZ.
Import QeJ Qat.
Import QaQy QN.
Import QoO Qvl QyK Qc2 Qes Qao QuK QGx QaG Qae QgQ QcS.
Import QsU.

Import alignment.
Import Qaee QbT Qap QsU QeJ.
Local Opaque guest_table guestAst evaluate dispatcher.

 
Definition keccak_tail:=match function_body guestFn_op_keccak with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ q)))))))=>q
|_=>panLang.Skip end.
Definition keccak_tail_site(p:prog 64):=match p with
|DecCall name _ f [] _=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=keccak_tail)
|_=>false end.
Lemma keccak_tail_site_exact p:keccak_tail_site p=true ->p=keccak_tail.
Proof. unfold keccak_tail_site;destruct p;try discriminate;match goal with |-context[match ?es with []=>_ | _=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_ & E);now apply bool_decide_spec in E. Qed.

 
Lemma keccak_kept_cell {F}(s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
(w2n a+8<=w2n st \/w2n st+200<=w2n a) ->(w2n a+8<=w2n pad \/w2n pad+136<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap F1 F2 Fit R1 R2 R3 E.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap F1 F2 Fit E(word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.


Import Qaf3 QJS Qes Qc2 QbP Qat Qae Qj6 Qgf Qon Qzx QdS QaG0 Qa1.
Lemma seq_split {F}(p q:prog 64)(s t:state 64 F) r:evaluate(Seq p q,s)=(r,t) ->
(exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(r,t)) \/(r<>None /\evaluate(p,s)=(r,t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[rr|]m]eqn:Pe;[right;injection E as <- <-;split;[discriminate|reflexivity]|left;exists m;split;[reflexivity|exact E]].
Qed.

 
Definition kt_after_mark:=match keccak_tail with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition kt_after_out:=match kt_after_mark with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition kt_after_s:=match kt_after_out with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition kt_hash:=match kt_after_s with Seq p _=>p |_=>panLang.Skip end.
Definition kt_after_hash:=match kt_after_s with Seq _ q=>q |_=>panLang.Skip end.
Definition kt_after_v:=match kt_after_hash with DecCall _ _ _ _ q=>q |_=>panLang.Skip end.
Definition kt_release:=match kt_after_v with Seq p _=>p |_=>panLang.Skip end.
Definition kt_push_tail:=match kt_after_v with Seq _ q=>q |_=>panLang.Skip end.
Definition kt_push:=match kt_push_tail with Seq p _=>p |_=>panLang.Skip end.
Definition kt_pc_tail:=match kt_push_tail with Seq _ q=>q |_=>panLang.Skip end.
Definition kt_pc:=match kt_pc_tail with Seq p _=>p |_=>panLang.Skip end.
Definition kt_ret:=match kt_pc_tail with Seq _ q=>q |_=>panLang.Skip end.
Example kt_shapes:
kt_after_v=Seq kt_release kt_push_tail /\kt_push_tail=Seq kt_push kt_pc_tail /\kt_pc_tail=Seq kt_pc kt_ret /\
kt_release=panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")] /\
kt_ret=panLang.Return(panLang.Const(n2w 0)) /\
(exists args,kt_push=panLang.Call(Some(None,None))(strlit "stack_push")args) /\
(exists args,kt_pc=panLang.Call(Some(None,None))(strlit "pc_add")args).
Proof. cbv;repeat split;eexists;reflexivity. Qed.

 
Definition kt_call_ok {F}(root:prog 64)(e0:state 64 F)(R:state 64 F->Prop) f:=forall y args b ls sh o u,R y ->
QJ.reached root e0(panLang.Call(Some(None,None))f args)y ->QJ.entry_call y f args b ls sh ->
evaluate(b,set_locals ls(dec_clock y))=(o,u) ->finish_or_error o ->R u.
 
Lemma binding_flow_at {F}(R:state 64 F->Prop)(RS:forall a b,memory_globals b=memory_globals a ->R a ->R b) root e0 key sh f args tail(s t:state 64 F) r:
QJ.reached root e0(DecCall key sh f args tail)s ->
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->launch_flow o ->R z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->launch_flow r ->R t.
Proof.
intros At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail & Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction];apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))
by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as <- <-;match goal with |-R ?endp=>exact(RS z endp eq_refl(Tail v u z o B AtT Z Flow))end.
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with |-R ?endp=>exact(RS u endp eq_refl(Raised exn u B))end.
Qed.

 
Lemma kt_push_rule {F}(y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F):
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
R y ->QJ.reached root e0 kt_push_tail y ->evaluate(kt_push_tail,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros RS RPush RPc Ry At Run Flow.
destruct kt_shapes as(_ & Ept & Epc & _ & Eret & (pa & Epush) & (ca & Epca)).
rewrite Ept in Run,At;pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_left_run _ _ _))as AtP;rewrite Epush in AtP.
destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- assert(Rm:R m).
{ rewrite Epush in P1;apply(discard_flow R RS(strlit "stack_push")pa y m None);[|exact P1|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl). }
pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtR;rewrite Epc in Rest,AtR.
pose proof(QJ.reached_child _ _ _ _ _ _ AtR(QJ.seq_left_run _ _ _))as AtC;rewrite Epca in AtC.
destruct(seq_split _ _ _ _ _ Rest)as[(m2 & P2 & Last)|(Nn2 & P2)].
+ assert(Rm2:R m2).
{ rewrite Epca in P2;apply(discard_flow R RS(strlit "pc_add")ca m m2 None);[|exact P2|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl). }
rewrite Eret in Last;destruct(ret_state _ _ _ _ Last)as(Mz & Gz).
apply(RS m2 z);[unfold memory_globals;rewrite Mz,Gz;reflexivity|exact Rm2].
+ rewrite Epca in P2;apply(discard_flow R RS(strlit "pc_add")ca m z r);[|exact P2|exact Flow].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl).
- rewrite Epush in P1;apply(discard_flow R RS(strlit "stack_push")pa y z r);[|exact P1|exact Flow].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl).
Qed.


Import Qau QpA.
 
Definition kkept(hp0 a:word 64):=(w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp0) \/w2n hp0+32<=w2n a.
 
Lemma kt_release_rule {F}(x y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 q:
panSem.code y=guest_table ->has_word y(strlit "mark")hp0 ->heap_ptr_at x hp0 ->w2n hp0+32<=w2n heap_limit ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 kt_after_v y ->evaluate(kt_after_v,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_shapes as(Ev & _ & _ & Erel & _ & _ & _).
rewrite Ev in Run,At;destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Erel in P1;destruct(release_mark_effect y m hp0 Cy Mk P1)as(_ & Mm & Gm).
assert(Rm:R m).
{ apply RB;[exact HL32| |].
- apply fmap_eq_flookup;intro key;rewrite Gm,Gy,!FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[<-|Nk];[unfold heap_ptr_at in Hp;rewrite Hp;reflexivity|reflexivity].
- intros a A;rewrite Mm;exact(Ky a A). }
exact(kt_push_rule m z r R root e0 RS RPush RPc Rm AtN Rest Flow).
- rewrite Erel in P1.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(ordinary_call_exit _ _ _ _ _ P1 Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _).
exfalso;exact(Nn Er).
Qed.


Import QpA Qbl.
 
Lemma safe_entry_no_err {F} name args b ls sh(y u:state 64 F) ex:primitive_evm_safe_callee 6 name=true ->panSem.code y=guest_table ->
QJ.entry_call y name args b ls sh ->evaluate(b,set_locals ls(dec_clock y))=(Some(Exception(strlit "EvmErr")ex),u) ->False.
Proof.
intros S C(vs & _ & L & _)E;rewrite C in L.
exact(primitive_evm_safe_callee_sound 6 name S vs b ls sh L(set_locals ls(dec_clock y))u ex C E).
Qed.
Example kt_read_shape:exists sh args,kt_after_hash=DecCall(strlit "v")sh(strlit "u256_from_be")args kt_after_v.
Proof. cbv;do 2 eexists;reflexivity. Qed.
Example u256_safe:primitive_evm_safe_callee 6(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.
Example u256_reader:arithmetic_reader 5(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma kt_read_rule {F}(x y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 q:
panSem.code y=guest_table ->has_word y(strlit "mark")hp0 ->heap_ptr_at x hp0 ->w2n hp0+32<=w2n heap_limit ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 kt_after_hash y ->evaluate(kt_after_hash,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_read_shape as(sh & args & Eh);rewrite Eh in Run,At.
revert Run Flow;apply(binding_flow_at R RS root e0(strlit "v")sh(strlit "u256_from_be")args kt_after_v y z r At);intros b ls rt Enter;split.
2:{ intros ex u E;exfalso;exact(safe_entry_no_err _ _ _ _ _ y u ex u256_safe Cy Enter E). }
intros v u z1 o Rd AtT Tail Fl.
destruct(reader_keep y u(strlit "u256_from_be")_ _ _ _ _ u256_reader Cy Enter Rd)as(Mu & Gu).
apply(kt_release_rule x(set_var(strlit "v")v(set_locals(locals y)u))z1 o R root e0 hp0 q);try assumption.
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Rd);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.


Import ProtectedGlobal Qau Qgf.
 
Lemma keccak_call_globals {F}(s t:state 64 F) args r:panSem.code s=guest_table ->
evaluate(discard "keccak256" args,s)=(r,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_eq_flookup;intro key.
assert(K:routine_keeps_global key 8(strlit "keccak256")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(routine_keeps_global_sound key 8)(discard "keccak256" args)K s t r C E).
Qed.
Example kt_hash_shape:kt_after_s=Seq kt_hash kt_after_hash /\
exists src,kt_hash=discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")].
Proof. cbv;split;[reflexivity|eexists;reflexivity]. Qed.

 
Lemma keccak_n_word {F}(y:state 64 F) src b ls rt:panSem.code y=guest_table ->
QJ.entry_call y(strlit "keccak256")[src;Var Local(strlit "n");Var Local(strlit "out")]b ls rt ->exists nv,has_word y(strlit "n")nv.
Proof.
intros Cu(vs & Av & L & _).
assert(Dk:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[clear L|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
exists nv;unfold has_word.
cbn[extra.OPT_MMAP]in Av;destruct(eval y src)in Av;[|discriminate Av].
cbn[eval]in Av;destruct(FLOOKUP(locals y)(strlit "n"))as[w|]eqn:N in Av;[|discriminate Av].
destruct(FLOOKUP(locals y)(strlit "out"))in Av;[|discriminate Av].
rewrite N;injection Av;intros;subst;reflexivity.
Qed.

 
Lemma kt_hash_rule {F}(x y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 q st pad:
panSem.code y=guest_table ->has_word y(strlit "mark")hp0 ->has_word y(strlit "out")hp0 ->
heap_ptr_at x hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0+32<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 kt_after_s y ->evaluate(kt_after_s,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_hash_shape as(Es & src & Eh);rewrite Es in Run,At.
destruct(seq_split _ _ _ _ _ Run)as[(m & P1 & Rest)|(Nn & P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Eh in P1.
pose proof(call_none _ _ y m P1)as(b0 & ls0 & rt0 & v0 & z00 & En0 & _);destruct(keccak_n_word y src b0 ls0 rt0 Cy En0)as(nv & Mn).
pose proof(keccak_call_globals y m _ None Cy P1)as Gm.
assert(Sty:FLOOKUP(globals y)(strlit "keccak_st")=Some(ValWord st)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact St]. }
assert(Pady:FLOOKUP(globals y)(strlit "keccak_pad")=Some(ValWord pad)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact Pad]. }
assert(Fr:w2n sponge_frontier=2701132496)by reflexivity.
assert(HLv:w2n heap_limit=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Km:forall a,kkept hp0 a ->memory m a=memory y a).
{ intros a A;unfold kkept in A.
apply(keccak_kept_cell y m src(Var Local(strlit "n"))(Var Local(strlit "out"))st pad hp0 nv a Cy Sty Pady Mo Mn As Ap);
[lia|lia|lia|lia|lia|lia|exact P1]. }
destruct(call_none _ _ y m P1)as(b & ls & rt & v & z0 & En & Ev & ->).
refine(kt_read_rule x(set_locals(locals y)z0)z r R root e0 hp0 q _ _ Hp Fit _ _ RB RS RPush RPc AtN Rest Flow).
+ cbn[set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
+ exact Mk.
+ rewrite Gm;exact Gy.
+ intros a A;rewrite(Km a A);exact(Ky a A).
- rewrite Eh in P1;exfalso.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(ordinary_call_exit _ _ _ _ _ P1 Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _).
exact(Nn Er).
Qed.


Import Qao.
Example kt_bind_shapes:
(exists sh args,kt_after_out=DecCall(strlit "s")sh(strlit "sat_word")args kt_after_s) /\
(exists sh,kt_after_mark=DecCall(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]kt_after_out) /\
(exists sh,keccak_tail=DecCall(strlit "mark")sh(strlit "heap_mark")[]kt_after_mark).
Proof. cbv;split;[|split];repeat eexists;reflexivity. Qed.
Example kt_callee_facts:primitive_evm_safe_callee 6(strlit "sat_word")=true /\arithmetic_reader 5(strlit "sat_word")=true /\
primitive_evm_safe_callee 6(strlit "alloc")=true /\primitive_evm_safe_callee 6(strlit "heap_mark")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma kt_s_rule {F}(x y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 q st pad:
panSem.code y=guest_table ->has_word y(strlit "mark")hp0 ->has_word y(strlit "out")hp0 ->
heap_ptr_at x hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0+32<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
globals y=globals x |+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 kt_after_out y ->evaluate(kt_after_out,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as((sh & args & E) & _);destruct kt_callee_facts as(Safe & Rd & _).
rewrite E in Run,At;revert Run Flow;apply(binding_flow_at R RS root e0(strlit "s")sh(strlit "sat_word")args kt_after_s y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(safe_entry_no_err _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Ev AtT Tail Fl.
destruct(reader_keep y u(strlit "sat_word")_ _ _ _ _ Rd Cy Enter Ev)as(Mu & Gu).
refine(kt_hash_rule x(set_var(strlit "s")v(set_locals(locals y)u))z1 o R root e0 hp0 q st pad _ Mk Mo Hp Hf Fit St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.

 
Lemma kt_out_rule {F}(x y z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 st pad:
panSem.code y=guest_table ->has_word y(strlit "mark")hp0 ->
heap_ptr_at x hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
globals y=globals x ->memory y=memory x ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 kt_after_mark y ->evaluate(kt_after_mark,y)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cy Mk Hp Hf Hlim St Pad As Ap Sp Pf Gy My RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_ & (sh & E) & _);destruct kt_callee_facts as(_ & _ & Safe & _).
rewrite E in Run,At;revert Run Flow;apply(binding_flow_at R RS root e0(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]kt_after_out y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(safe_entry_no_err _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Al AtT Tail Fl.
pose proof Enter as(vs & Args & Look & _);rewrite Cy in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as Eb;subst bytes.
destruct(heap_alloc_return(set_locals ls(dec_clock y))u(n2w 32)v Cy Arg Al)as(h & Orig & Room & Limit & -> & Mem & G).
assert(Eh:h=hp0).
{ unfold heap_ptr_at in Hp;rewrite<-Gy in Hp;change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h))in Orig;rewrite Hp in Orig;injection Orig as Eq;exact(eq_sym Eq). }
subst h.
assert(W32:w2n(n2w 32:word 64)=32)by reflexivity.
assert(HL:w2n heap_limit=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
pose proof(Room Hlim)as R0;rewrite W32 in R0.
refine(kt_s_rule x(set_var(strlit "out")(ValWord hp0)(set_locals(locals y)u))z1 o R root e0 hp0(heap_next hp0(n2w 32))st pad _ Mk _ Hp Hf _ St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Al);exact Cy.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- lia.
- cbn[set_var set_locals globals];rewrite G;exact(f_equal(fun g=>g |+ (strlit "heap_ptr",ValWord(heap_next hp0(n2w 32))))Gy).
- intros a _;cbn[set_var set_locals memory];rewrite Mem;change(memory y a=memory x a);rewrite My;reflexivity.
Qed.

 
Lemma keccak_tail_rule {F}(x z:state 64 F) r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F) hp0 st pad:
panSem.code x=guest_table ->
heap_ptr_at x hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
(forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,memory_globals b=memory_globals a ->R a ->R b) ->
kt_call_ok root e0 R(strlit "stack_push") ->kt_call_ok root e0 R(strlit "pc_add") ->
QJ.reached root e0 keccak_tail x ->evaluate(keccak_tail,x)=(r,z) ->launch_flow r ->R z.
Proof.
intros Cx Hp Hf Hlim St Pad As Ap Sp Pf RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_ & _ & (sh & E));destruct kt_callee_facts as(_ & _ & _ & Safe).
rewrite E in Run,At;revert Run Flow;apply(binding_flow_at R RS root e0(strlit "mark")sh(strlit "heap_mark")[]kt_after_mark x z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(safe_entry_no_err _ _ _ _ _ x u ex Safe Cx Enter Ex). }
intros v u z1 o Mkr AtT Tail Fl.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock x))u(Var Global(strlit "heap_ptr"))hp0 v Hp Mkr)as(-> & ->).
refine(kt_out_rule x(set_var(strlit "mark")(ValWord hp0)(set_locals(locals x)(empty_locals(set_locals ls(dec_clock x)))))z1 o R root e0 hp0 st pad _ _ Hp Hf Hlim St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- exact Cx.
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- reflexivity.
- reflexivity.
Qed.


Import QqO.
 
Definition keccak_body:=function_body guestFn_op_keccak.
Lemma keccak_rule_checked:checked_extra_effects keccak_tail_site(effect_function out_bnd 5)keccak_body=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.


 
Definition kkeys:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Lemma kkeys_kept {F}(s t:state 64 F) f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
panSem.code s=guest_table ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key kkeys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name C(vs & _ & L & _)E key In;rewrite C in L.
refine(preserves_key_sound key 8 f _ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
 
Lemma expand_sponge_kept {F}(s t:state 64 F) args p ls rt r:
panSem.code s=guest_table ->QJ.entry_call s(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs & _ & L & _)E key In;rewrite C in L.
refine(preserves_key_sound key 8(strlit "extend_memory")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.


Import QbW Qk8 Qg1.
 
Lemma push_arenas {F}(s t:state 64 F) ret:mapped s ->guest_arenas s ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->guest_arenas t.
Proof. intros M A E;exact(arena_check_sound walk_helpers walk_helpers_sound(function_body guestFn_stack_push)ltac:(vm_compute;reflexivity)s t _ M A E Logic.I). Qed.
 
Lemma push_keys_kept {F}(s t:state 64 F) args p ls rt r:
panSem.code s=guest_table ->QJ.entry_call s(strlit "stack_push")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs & _ & L & _)E key In;rewrite C in L.
refine(preserves_key_sound key 8(strlit "stack_push")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.


Import QdZ QgD QP0 QHO QyP Qxe QiD Qdm Qig QZ Qcq QEs Qea QqO Qab Qbt Qaa QCa QAd Qjj Qay.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate dispatcher.
 
Lemma keccak_body_rule {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop) o:
panSem.code start=guest_table ->reached QG.entry_call start keccak_body e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,memory_globals z=memory_globals x ->P x ->P z) ->
(forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation keccak_body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->executing_stack_state u ev rec ->placed_frame_buffer u ev ->guest_arenas u ->
has_word u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(expand_body,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n heap_limit ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
executing_stack_state x ev rec ->executing_stack_state z ev rec ->P x ->P z) ->
heap_ptr_at e hp0 ->w2n sponge_frontier<=w2n hp0 ->w2n hp0<=w2n heap_limit ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n sponge_frontier ->
P e ->executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(keccak_body,e)=(o,y) ->launch_flow o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0 & Roof & _);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x /\store_banks e x ev rec /\heap_ptr_at x hp0 /\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,memory_globals z=memory_globals x ->Q x ->Q z).
{ intros x z D(Px & Bx & Hx & Sx & Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(store_banks_data e x z ev rec D Bx)|]].
unfold heap_ptr_at in *;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(checked_extra_effects_sound keccak_body e Q T _(checked_function_invocation _ _ Q T out_bnd _ M 5)M keccak_tail_site _ keccak_body keccak_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px & (Bk & Bf & Ba) & Hx & Sx & Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold out_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+ apply bool_decide_spec in Pop;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+ apply bool_decide_spec in Chg;subst f.
pose proof(kkeys_kept x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
* exact(banked_stack_invocation keccak_body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
* apply(buffer_fields_transfer x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
* destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
* unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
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
pose proof(expand_sponge_kept x z args expand_body ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
* destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++ destruct A as([(off & L0 & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++ intro E;destruct A as([(off & L0 & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold heap_ptr_at in *;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px & Bx & Hx & Sx & Dx)Body Fl;apply keccak_tail_site_exact in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n heap_limit=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n heap_limit ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:store_banks e y' ev rec)by(apply(hi_kept_banks e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold heap_ptr_at in *;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:kt_call_ok keccak_body e Q(strlit "stack_push")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(banked_stack_invocation keccak_body e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(push_keys_kept y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs & _ & L & _);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(preserves_key_sound(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(stack_push_entry_width y0 args b ls sh(proj1 My)Enter)as(-> & Width).
pose proof(proj1(proj1 Bk))as(Vy & _ & _ & Sty).
pose proof(push_buffer(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(push_arenas(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold heap_ptr_at in *;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base & sp & cap & fp & top & B8 & S16 & C232 & Le & (Pos & Le1024) & _).
destruct(caught_stack_push(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_ & _ & Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:kt_call_ok keccak_body e Q(strlit "pc_add")).
{ unfold kt_call_ok;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py & (Bk & Bf & Ba) & Hy & Sy & Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:calls_here(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(kkeys_kept y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(banked_stack_invocation keccak_body e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(buffer_fields_transfer y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(slot_buffer_word y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold heap_ptr_at in *;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(keccak_tail_rule x z r Q keccak_body e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QIN.

Module Q1m.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QpR QLT Qhf Qih QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

 
Definition frozen_lookup {F}(en:state 64 F)(hp0:word 64) bs tx msg owns a:=exists old fresh warm,
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row en tx)tx_rows fresh /\List.Forall2(represents_block_row en msg)message_access_rows warm /\
reusable_instance_group en hp0 owns((old++fresh)++warm) /\lookup_layout_cell bs tx msg((old++fresh)++warm)a.

Lemma frozen_lookup_below {F}(en:state 64 F) hp0 bs tx msg fence first owns:
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
forall a,frozen_lookup en hp0 bs tx msg owns a ->w2n a+8<=w2n hp0.
Proof.
intros(h & old0 & fresh0 & warm0 & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr0 & Unique & Bounds) Ptr.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
intros a(old & fresh & warm & B0 & T0 & W0 & Gr & [B|[T|[Msg|(r & b & n & I & Seg & Cell)]]]);unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments en hp0 _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
Qed.

 
Lemma chain_from_entry {F}(en x:state 64 F) hp0 stop bs tx msg fence first frames owns:
runtime_tables_owning en bs tx msg fence first owns ->
(forall p r,List.In(p,r)frames ->forall b len,relocated_segment en p b len ->owns b len /\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->full_packet en p r) ->
heap_ptr_at en hp0 ->heap_ptr_at x stop ->aligned 3 stop ->w2n hp0<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs x=memaddrs en ->be x=be en ->
(forall a,frozen_lookup en hp0 bs tx msg owns a ->memory x a=memory en a) ->
(forall p r,List.In(p,r)frames ->forall tab,gas_cell en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w) ->
reserved_chain x bs tx msg fence first frames.
Proof.
intros Rt Res Full H0 Hx Al Span BG TG Dom Be Kl Five.
exists owns;split.
- apply(reserved_tables_across_layout_frame en x bs tx msg fence first hp0 stop owns Rt H0 Hx Al Span BG TG Dom Be).
intros o f w B T W G a A;apply Kl;exists o,f,w;auto.
- intros p r I b len Seg.
destruct(Full p r I)as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
destruct(Five p r I tab P136)as(K136 & Kh).
exact(Res p r I b len(relocated_back_five en x p tab b len P136 K136 Kh Seg)).
Qed.
End Q1m.

Module Qzn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QKk Qxl Qqd Qro QIr Qiy Qbt QXS.
Import QpR Qhf Ql7 Qxq QaQ Qbk.
Import Qae QbP Qat Qhx QIN QpA.
Local Opaque guest_table guestAst evaluate.

 
Lemma xinv_heap_update {F}(x y:state 64 F) root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->memory y=memory x ->memaddrs y=memaddrs x ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall low,allocated_through low(globals x) ->allocated_through low(globals y)) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Mem Dom Gk Grow(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
split;[|split;[apply(packet_state_precise x y root stack ev rec tail hp N Px Hp Dom Grow);intros;rewrite Mem;reflexivity|]].
- unfold executing_stack_state,executing_record,startup_stack,active_child,empty_word,placed_stack,bank_excludes_record,gas_cell in *.
rewrite !Gk by(intro E;discriminate E);rewrite ?Mem;exact Sx.
- unfold bank_placement,gas_cell in *;rewrite ?Mem;exact(conj Plx L88).
Qed.

 




Import QdS Qbl Qxe QgD Qrb Qay.
Import QP0 QHO QyP QiD Qdm Qig QZ Qcq QEs Qea QqO Qab Qaa QCa QAd Qjj.
Local Opaque guest_table guestAst evaluate.
 
Lemma reader_invocation {F} root(start:state 64 F)(Q:state 64 F->Prop) f:
arithmetic_reader 5 f=true ->(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
mapped start ->forall site args,calls_here site f args ->preserves_invocation root start Q site f args.
Proof.
intros Rd Same M site args Here x p ls rt r t At Qx Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(reader_keep x t f args p ls rt r Rd(proj1 Mx)Enter Body)as(Mt & Gt).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
apply(Same x t);[unfold memory_globals;rewrite Mt,Gt;reflexivity|exact Dom|exact Be|exact Qx].
Qed.
Lemma log_reader_names:arithmetic_reader 5(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma buffer_arenas_stack_invocation {F} root(start:state 64 F) ev rec:
mapped start ->frame_record ev ->forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->calls_here site f args ->
preserves_invocation root start(fun x=>executing_stack_state x ev rec /\placed_frame_buffer x ev /\guest_arenas x)site f args.
Proof.
intros M Fr site f args Name Here x p ls rt r t At(Sx & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Se:stack_effect f=true)by(destruct Name as[->|[->| ->]];reflexivity).
pose proof(executing_stack_writer root start ev rec M Fr site f args Se Here x p ls rt r t At Sx Enter Body Fl)as St.
pose proof(copy_keys x t f args p ls rt r Name Mx Enter Body)as K.
pose proof(proj1(proj1 Sx))as Vx.
split;[exact St|split].
- apply(buffer_fields_transfer x t ev);[apply K;cbn;tauto| |exact Bf].
destruct Name as[->|[->| ->]].
+ pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)stack_lookup Look)as ->.
exact(pop_buffer_word(set_locals ls(dec_clock x))t ev r Mx Fr Vx Body Fl).
+ exact(slot_buffer_word x t(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
+ exact(slot_buffer_word x t(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & Order);exists hp,fp,sp;split;[|exact Order].
unfold arena_pointers;rewrite !K by(cbn;auto);auto.
Qed.


Import Qh3.
Local Opaque guest_table guestAst evaluate.
Lemma static_check_reader:arithmetic_reader 5(strlit "require_not_static")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma extend_reserved_invocation {F}(start e:state 64 F) body rootf stack ev rec tail l bs tx msg fence first:
panSem.code start=guest_table ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,calls_here site(strlit "extend_memory")args ->
preserves_invocation body e(fun x=>(xinv ev rec tail l x /\reserved_chain x bs tx msg fence first((ev,rec)::tail)) /\placed_frame_buffer x ev /\guest_arenas x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N site args Here x p ls rt r t At((Lx & (owns & Rt & Res)) & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx & Px & Plx & L88).
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & Asep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(executing_stack_floor x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a /\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A & B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,owned_packet_cell x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(active_cell_shape x ev rec hp a(full_pair x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,allocated_through low(globals x) ->allocated_through low(globals t)).
{ intros low(h & H & B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(packet_state_precise x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(reserved_allocated x pp q b len a(full_pair x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply Keep;left;lia.
- unfold bank_placement,gas_cell in *;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Rt as(h & old & fresh & warm & H & Ah & Hi & _).
exists owns;split.
+ apply(reserved_tables_across_older_frame x t bs tx msg fence first h h owns Rt H);
[unfold heap_ptr_at in *;rewrite(Kh _(or_introl eq_refl));exact H|exact Ah|lia
|exact(Kh _(or_intror(or_introl eq_refl)))|exact(Kh _(or_intror(or_intror(or_introl eq_refl))))|exact Dom|exact Be|].
intros a A;apply Lz;change(w2n heap_limit)with scratchStart in Hi;lia.
+ intros pp q[E|I]b len Seg.
* injection E as E1 E2;subst pp q.
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(relocated_back_five x t ev tab b len P136);[|intros i Ii|exact Seg].
-- apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
-- apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
* destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(relocated_back_five x t pp tab' b len Q136);[|intros i Ii|exact Seg].
-- apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
-- apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


 
Lemma alloc_buffer_arenas_invocation {F} root(start:state 64 F) ev:
mapped start ->forall site args,calls_here site(strlit "alloc")args ->
preserves_invocation root start(fun x=>placed_frame_buffer x ev /\guest_arenas x)site(strlit "alloc")args.
Proof.
intros M site args Here x p ls rt r t At(Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h & Orig & Room & Limit & _ & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h))in Orig.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split.
- apply(buffer_fields_transfer x t ev);[apply Gk;intro E;discriminate E|intros i _;unfold gas_cell;rewrite Mem;reflexivity|exact Bf].
- destruct Ba as(hp & fp & sp & (Hp & Fp & Spp) & (O1 & O2 & O3 & O4 & O5 & A1 & A2 & A3)).
rewrite Orig in Hp;injection Hp as <-.
change(w2n heap_limit)with scratchStart in Room,Limit.
pose proof(Room O2)as Up.
exists(heap_next h bytes),fp,sp;split;[split;[exact Gq|split;[rewrite Gk by(intro E;discriminate E);exact Fp|rewrite Gk by(intro E;discriminate E);exact Spp]]|].
repeat split;try lia;[exact(aligned_heap_next h bytes)|exact A2|exact A3].
Qed.
End Qzn.

Module Q7e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QpR QLT Qhf Qih QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

Import QKk Qxl Qqd Qro QIr Qiy Qbt Ql7 Qxq.
Import Q1m QXS Qzn.
Local Opaque guest_table guestAst evaluate.

 
Definition five_frozen {F}(en x:state 64 F)(frames:list(word 64*word 64)):=forall p r,List.In(p,r)frames ->forall tab,gas_cell en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w.
Definition log_frozen {F}(en x:state 64 F) hp0 bs tx msg owns(frames:list(word 64*word 64)):=
(forall a,frozen_lookup en hp0 bs tx msg owns a ->memory x a=memory en a) /\five_frozen en x frames.

 
Lemma frozen_stack_invocation {F} root(start en:state 64 F) rootf stack ev rec tail l hp0 bs tx msg fence first owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start(fun x=>xinv ev rec tail l x /\log_frozen en x hp0 bs tx msg owns((ev,rec)::tail))site f args.
Proof.
intros M N Ren H0 site f args Se Here x p ls rt r t At(Lx & (Fl & Ff))Enter Body Fl0.
split;[exact(xinv_stack_invocation root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl0)|].
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof Lx as(Sx & Px & Plx & L88).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & _).
pose proof Sx as((Ev & Cur & Empty & Stk) & Bank & Rx).
pose proof Stk as(base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hpt & Lo & Floor & Ordered & Top).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(stack_call_catalog_observation root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl0)as(_ & _ & Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->bank_apart x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as <-;rewrite C in Cc;injection Cc as <-;exact X. }
assert(KeepC:forall a,kept_class ev rec a ->bank_apart x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(packet_stack_writer root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl0))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->kept_class ev rec a).
{ intros a [X|(X & Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in * by lia;lia. }
assert(Owned:forall a,owned_packet_cell x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(bank_misses_packet x ev rec base(w2n cap)hp(full_pair x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as <-;exact P|right;exact P]) a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(active_cell_shape x ev rec hp a(full_pair x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+ apply Kc;left;exact X.
+ apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+ split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold heap_ptr_at in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n heap_limit)with scratchStart in Hi0.
split.
- intros a A;rewrite(Words a ltac:(pose proof(frozen_lookup_below en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fl a A).
- intros pp q I tab T;destruct(Ff pp q I tab T)as(K136 & Kh).
assert(Tx:gas_cell x pp 136=panSem.Word tab)by(unfold gas_cell in *;rewrite K136;exact T).
destruct I as[E|I].
+ injection E as E1 E2;subst pp q.
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
rewrite Tx in Q136;injection Q136 as <-.
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh i Ii);apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Lemma frozen_mem_same {F}(en x y:state 64 F) hp0 bs tx msg owns frames:
memory y=memory x ->log_frozen en x hp0 bs tx msg owns frames ->log_frozen en y hp0 bs tx msg owns frames.
Proof. intros Mem(Fl & Ff);split;[intros a A;rewrite Mem;exact(Fl a A)|intros p r I tab T;rewrite !Mem;exact(Ff p r I tab T)]. Qed.

 
Lemma frozen_frame {F}(en x y:state 64 F) hp0 bs tx msg fence first owns frames:
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
(forall p r,List.In(p,r)frames ->frame_record p /\full_packet en p r) ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
log_frozen en x hp0 bs tx msg owns frames ->log_frozen en y hp0 bs tx msg owns frames.
Proof.
intros Ren H0 Fr Keep(Fl & Ff);split.
- intros a A;rewrite Keep by(left;exact(frozen_lookup_below en hp0 bs tx msg fence first owns Ren H0 a A));exact(Fl a A).
- intros p r I tab T;destruct(Ff p r I tab T)as(K136 & Kh).
destruct(Fr p r I)as(Fp & Pk).
pose proof Pk as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite T in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof Fp as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n p)in Pf.
split;[rewrite Keep by(right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);exact K136|].
intros i Ii;rewrite Keep by(right;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia);exact(Kh i Ii).
Qed.


Import QdS Qbl Qxe QgD QP0 Qrb Qay QHO QyP QiD Qdm Qig QZ Qcq QEs Qea QqO Qab Qaa QCa QAd Qjj Qh3.
Import QpA QIN Qae QbP Qat Qhx Qbk.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.
 
Lemma extend_frozen_invocation {F}(start e en:state 64 F) body rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=guest_table ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
forall site args,calls_here site(strlit "extend_memory")args ->
preserves_invocation body e(fun x=>(xinv ev rec tail l x /\log_frozen en x hp0 bs tx msg owns((ev,rec)::tail)) /\placed_frame_buffer x ev /\guest_arenas x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N Ren H0 site args Here x p ls rt r t At((Lx & (Fz & Ff)) & Bf & Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx & Px & Plx & L88).
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & Kz & Hz & Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Px as(Act & Tl & Asep).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(executing_stack_floor x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a /\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A & B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,owned_packet_cell x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(active_cell_shape x ev rec hp a(full_pair x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,allocated_through low(globals x) ->allocated_through low(globals t)).
{ intros low(h & H & B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(packet_state_precise x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(reserved_allocated x pp q b len a(full_pair x pp q(Tl pp q In))Rs Cw)as(h & _ & Lo2 & Hb).
change(w2n heap_limit)with scratchStart in Hb.
apply Keep;left;lia.
- unfold bank_placement,gas_cell in *;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold heap_ptr_at in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n heap_limit)with scratchStart in Hi0.
split.
+ intros a A;rewrite(Lz a ltac:(pose proof(frozen_lookup_below en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fz a A).
+ intros pp q I tab T;destruct(Ff pp q I tab T)as(K136 & Kh5).
assert(Tx:gas_cell x pp 136=panSem.Word tab)by(unfold gas_cell in *;rewrite K136;exact T).
destruct I as[E|I].
* injection E as E1 E2;subst pp q.
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh5 i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
* destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair x pp q(Tl pp q I))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & _ & Order' & _ & Rb' & _).
rewrite Tx in Q136;injection Q136 as <-.
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh5 i Ii);apply KH;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Import QI1 QGD Qi0.
Local Opaque guest_table guestAst evaluate.
 
Lemma frame_xinv {F}(en x y:state 64 F) root stack ev rec tail l hp0:
nested_frames root stack((ev,rec)::tail) ->heap_ptr_at en hp0 ->packet_state en ev rec tail ->
five_frozen en x((ev,rec)::tail) ->globals y=globals x ->memaddrs y=memaddrs x ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N H0 Pen Five G Dom Keep(Sx & Px & Plx & L88).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor x ev rec Sx)as Low.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(KS:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
split;[exact(executing_stack_high_data x y ev rec Fe Gap G(fun a A=>KS a ltac:(lia))Sx)|split].
- destruct(packet_hp x ev rec tail Px)as(hp & Hp).
pose proof Pen as(ActE & TlE & _).
pose proof Px as(Act & Tl & _).
apply(packet_state_precise x y root stack ev rec tail hp N Px Hp Dom).
+ intros low L;unfold allocated_through in *;rewrite G;exact L.
+ intros a A.
pose proof ActE as(tabE & ke & ne & oe & ce & se & ste & PE & _).
destruct(Five ev rec(or_introl eq_refl)tabE PE)as(K136 & Kh).
assert(Tx:gas_cell x ev 136=panSem.Word tabE)by(unfold gas_cell in *;rewrite K136;exact PE).
pose proof Act as(tab0 & keys & nodes & ord & cp & size & stride & P136 & _ & Order & Own & _).
rewrite Tx in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct A as[(tab & T & D)|(l0 & Lw & i & Ii & ->)].
* rewrite Tx in T;injection T as <-.
destruct D as[->|[->|[(Lo1 & Hi1)|(nds & cpp & Cb & N40 & C80 & Lo2 & Hi2)]]].
-- apply KS;rewrite Off by lia;lia.
-- apply KS;rewrite Off by lia;lia.
-- apply KS;lia.
-- assert(OwnE:owned_packet_cell en ev a).
{ left;exists tabE;split;[exact PE|right;right;right;exists nds,cpp].
split;[exact Cb|split;[|split;[|split;[exact Lo2|exact Hi2]]]];unfold gas_cell in *.
- rewrite<-(Kh 40 ltac:(cbn;tauto));exact N40.
- rewrite<-(Kh 80 ltac:(cbn;tauto));exact C80. }
destruct(active_cell_shape_hp en ev rec hp0 a(full_pair en ev rec ActE)Fe H0 OwnE)as[X|[X|[->| ->]]].
++ apply Keep;left;exact X.
++ apply KS;lia.
++ apply KS;rewrite Off by lia;lia.
++ apply KS;rewrite Off by lia;lia.
* destruct Own as(l1 & data & count & c & L1 & _ & Sl & Lp & _).
rewrite Lw in L1;injection L1 as <-.
apply KS;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;apply KS;lia.
+ intros pp q b len In Rs a Cw.
pose proof(TlE pp q In)as Pq.
pose proof Pq as(tq & kq & nq & oq & cq & sq & stq & Q136 & _).
destruct(Five pp q(or_intror In)tq Q136)as(K136 & Kh).
pose proof(relocated_back_five en x pp tq b len Q136 K136 Kh Rs)as RsE.
destruct(reserved_allocated en pp q b len a(full_pair en pp q Pq)RsE Cw)as(h & Hh & Lo & Hi).
unfold heap_ptr_at in H0;rewrite H0 in Hh;injection Hh as <-.
apply Keep;left;lia.
- unfold bank_placement,gas_cell in *;rewrite !KS by(rewrite Off by lia;lia);exact(conj Plx L88).
Qed.

Lemma frame_buffer_arenas {F}(x y:state 64 F) ev:
frame_record ev ->globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->
placed_frame_buffer x ev ->guest_arenas x ->placed_frame_buffer y ev /\guest_arenas y.
Proof.
intros Fe G KS Bf Ba.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split;[apply(buffer_fields_transfer x y ev);[rewrite G;reflexivity| |exact Bf]|unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba].
intros i I;unfold gas_cell;apply KS;unfold buffer_offset in I;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Q7e.

Module QUK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QpR QLT Qhf Qih QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

Import QKk Qxl Qqd Qro QIr Qiy Qbt Ql7 Qxq.
Import Q1m QXS Qzn.
Local Opaque guest_table guestAst evaluate.

Import Q7e ProtectedGlobal.
Import QbE QnS Qh3.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

 
Lemma executing_stack_keys {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall i,i<=232 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
(forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros(Lo & Roof & _) Gap Kg Mev Mrec((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i)by(intros i Small;unfold gas_cell;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold active_child;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in *;now rewrite Gemp|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gsp;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off)by(intros off Small;unfold gas_cell;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.

 
Definition append_kept_keys:=map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr";"bs";"ts"].
Lemma append_keeps_key {F}(s t:state 64 F) r key:panSem.code s=guest_table ->List.In key append_kept_keys ->
evaluate(function_body guestFn_log_append,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C In E.
assert(K:ProtectedGlobal.globals_check key(routine_keeps_global key 8)(function_body guestFn_log_append)=true)
by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(routine_keeps_global_sound key 8)_ K s t r C E).
Qed.


Import Qad3 Qt6 QF5 QaG QwD Qxq Qao4 QdT Qatx Qb3t Qfq Qih QAk QGD Qi0 Ql7 QI1.
Local Opaque guest_table guestAst evaluate.

 
Definition heap_frozen {F}(en:state 64 F) hp0 bs tx msg owns(tail:list(word 64*word 64)) a:=
frozen_lookup en hp0 bs tx msg owns a \/exists p r b len,List.In(p,r)tail /\relocated_segment en p b len /\contained_word b len a.
 
Definition append_slot_apart {F}(en s:state 64 F) ev hp0 bs tx msg owns tail:=forall l data count cap,
gas_cell s ev 88=panSem.Word l ->vector_words s l data count cap ->w2n data+8*cap<=w2n l ->w2n data<scratchStart ->
w2n data+8*cap<=scratchStart /\forall a,heap_frozen en hp0 bs tx msg owns tail a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a.

Lemma heap_frozen_below {F}(en:state 64 F) hp0 bs tx msg fence first owns ev rec tail:
runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->packet_state en ev rec tail ->
forall a,heap_frozen en hp0 bs tx msg owns tail a ->w2n a+8<=w2n hp0.
Proof.
intros Ren H0 Pen a[A|(p & r & b & len & In & Rs & Cw)];[exact(frozen_lookup_below en hp0 bs tx msg fence first owns Ren H0 a A)|].
pose proof Pen as(_ & TlE & _).
destruct(reserved_allocated en p r b len a(full_pair en p r(TlE p r In))Rs Cw)as(h & Hh & Lo & Hi).
unfold heap_ptr_at in H0;rewrite H0 in Hh;injection Hh as <-;exact Lo.
Qed.


 
Definition append_keep {F}(en s:state 64 F) ev rec tab hp0 bs tx msg owns tail a:=
deletion_log_cells s tab ev a \/(exists off,off<64 /\a=(rec+n2w off)%w) \/heap_frozen en hp0 bs tx msg owns tail a \/w2n ev<=w2n a.

Lemma append_big_owned {F}(en s:state 64 F) ev rec tail hp0 bs tx msg fence first owns tab:
frame_record ev ->scratchStart<=w2n rec ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->packet_state en ev rec tail ->
full_packet s ev rec ->gas_cell s ev 136=panSem.Word tab ->
append_slot_apart en s ev hp0 bs tx msg owns tail ->
owned_merge_log s ev(append_keep en s ev rec tab hp0 bs tx msg owns tail).
Proof.
intros Fe Rlo Ren H0 Pen Pk T Apart.
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold heap_ptr_at in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n heap_limit)with scratchStart in Hi0.
pose proof(heap_frozen_below en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
destruct Pk as(tab0 & keys & nodes & ord & cap & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
rewrite T in P136;injection P136 as <-.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply frame_slot_offset;cbn in I;change(dimword 64)with 18446744073709551616 in *;intuition lia).
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Hd|Sd].
- destruct(Apart l data count c L88 Words Span Hd)as(DEnd & DSep).
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[D|[(off & Off & E)|[Hf|Hev]]].
+ exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+ apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+ pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+ rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+ exact(Disj a D(or_intror(conj Dlo Dhi))).
+ subst a;rewrite Ro in * by assumption;lia.
+ destruct(DSep a Hf)as[X|X];lia.
+ lia.
- assert(Small:c<dimword 64)by lia.
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1 & _).
pose proof(S1 Sd)as Td.
intros a X W;destruct W as[(i & Ii & ->)|(Dlo & Dhi)];destruct X as[D|[(off & Off & E)|[Hf|Hev]]].
+ exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+ apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+ pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+ rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+ exact(Disj a D(or_intror(conj Dlo Dhi))).
+ subst a;rewrite Ro in * by assumption;lia.
+ pose proof(Below _ Hf);lia.
+ lia.
Qed.


Import QiV QgD Qay QXS.
Import Qcq QIP Qiy Qro QIr.
Local Opaque guest_table guestAst evaluate.
 
Lemma append_body_step {F}(en s t:state 64 F) root stack ev rec tail l hp0 bs tx msg fence first owns entry cursor rv:
nested_frames root stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->packet_state en ev rec tail ->
mapped s ->has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->heap_ptr_at s cursor ->w2n hp0<=w2n cursor ->w2n cursor<=w2n heap_limit ->aligned 3 cursor ->
xinv ev rec tail l s ->placed_frame_buffer s ev ->guest_arenas s ->log_frozen en s hp0 bs tx msg owns((ev,rec)::tail) ->
append_slot_apart en s ev hp0 bs tx msg owns tail ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
(forall a,(exists off,off<64 /\a=(rec+n2w off)%w) \/w2n ev<=w2n a ->memory t a=memory s a) /\
xinv ev rec tail l t /\placed_frame_buffer t ev /\guest_arenas t /\log_frozen en t hp0 bs tx msg owns((ev,rec)::tail) /\
(forall k,List.In k append_kept_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s /\be t=be s /\
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n cursor<=w2n stop<=w2n heap_limit.
Proof.
intros N Ren H0 Pen M E Log Hc Hge Lim Ac(Sx & Px & Plx & L88)Bf Ba(Fz & Ff)Apart Run.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(executing_stack_floor s ev rec Sx)as Rlo.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act & Tl & Asep).
pose proof Act as(tab & keys & nodes & ord & cp & size & stride & P136 & Rd & Order & Own & Rb & Lh & Cl).
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof Ren as(h0 & _ & _ & _ & H0' & _ & Hi0 & _).
unfold heap_ptr_at in H0,H0';rewrite H0 in H0';injection H0' as <-.
change(w2n heap_limit)with scratchStart in Hi0,Lim.
pose proof(heap_frozen_below en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
set(P:=append_keep en s ev rec tab hp0 bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off & O & ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(deletion_log_band s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:owned_merge_log s ev P)by exact(append_big_owned en s ev rec tail hp0 bs tx msg fence first owns tab Fe Rlo Ren H0 Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n heap_limit)in Lim.
destruct(append_scratch_protected s t ev entry cursor rv P M Fe Hc Lim Band P88 Hbig E Log Run)as(_ & Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall k,List.In k append_kept_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(append_keeps_key s t _ k(proj1 M)I Run)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
 
assert(Al0:allocated_through(w2n cursor)(globals s))by(exists cursor;split;[exact Hc|lia]).
destruct(log_append_floor(w2n cursor)s t _ M Al0 Run Logic.I)as(stop & Hst & Lo1 & Hi1).
destruct Own as(l0 & data & count & c & L0 & Words & Sl & Lp & Pos & Fit & Span & _).
assert(Fls:frame_log_storage s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[change scratchStart with(w2n heap_limit);exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(append_frame_log s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop' & Fl' & _ & _ & Alg & _).
pose proof Fl' as(d' & n' & c' & Hst' & _).
unfold heap_ptr_at in Hst';rewrite Hst in Hst';injection Hst' as <-.
pose proof(Alg Ac)as Ast.
assert(Grow:forall low,allocated_through low(globals s) ->allocated_through low(globals t)).
{ intros low(h & Hh & L1 & U1);exists stop;split;[exact Hst|unfold heap_ptr_at in Hc;rewrite Hc in Hh;injection Hh as <-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,gas_cell s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w /\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as <-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _ & Oq & _ & Rq & _).
rewrite T in Q136;injection Q136 as <-.
pose proof Oq as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Frq as(_ & Roofq & _);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[intros a[A|A];[apply Keep;right;left;exact A|exact(Kev a A)]|].
split;[split;[|split;[split;[|split]|split]]|].
- apply(executing_stack_keys s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact(full_log_append s t ev rec entry cursor rv Act M Fe Hc Lim E Log Run).
- intros pp q I;apply(full_packet_frame s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(nested_records_above _ _ _ _ _ N pp q I)as(Above & Frq).
destruct(packet_hp s ev rec tail Px)as(hps & Hps).
pose proof(full_pair s pp q(Tl pp q I))as(tq0 & ok0 & on0 & oo0 & oc0 & sz0 & st0 & Q0 & _ & Oq0 & _ & Rq0 & _).
pose proof Oq0 as(Q01 & Q02 & Q03 & Q04 & Q05).
pose proof Hps as Hq;unfold heap_ptr_at in Hq,Hc;rewrite Hc in Hq;injection Hq as <-.
destruct(active_cell_shape_hp s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+ destruct(packet_heap_reserved s pp q cursor a(full_pair s pp q(Tl pp q I))Frq Hps A X)as(b & len & Rs & Cw).
pose proof(Tl pp q I)as(tq & ok & on & oo & oc & sz & st & Q136 & _).
pose proof Pen as(_ & TlE & _).
pose proof(TlE pp q I)as(te & ke & ne & oe & ce & se & ste & QE & _).
destruct(Ff pp q(or_intror I)te QE)as(K136 & Kh).
apply Keep;right;right;left;right;exists pp,q,b,len;split;[exact I|split;[|exact Cw]].
apply(relocated_back_five en s pp te b len QE K136 Kh Rs).
+ apply Kev;lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply Kev;pose proof Frq as(Fq & Rq' & _);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:gas_cell s ev 136=panSem.Word tb)by(unfold gas_cell in *;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab i=gas_cell s tab i).
{ intros i I0;unfold gas_cell;apply Keep;left;right;right;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(clear_transfer s t tab sd a Hdr).
assert(T8:gas_cell s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(full_pair s pp q(Tl pp q I))as(tq & ok & on & oo & oc & sz & st & Q136 & _).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136 & Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(relocated_back_five s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold gas_cell in *;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold gas_cell in *;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(buffer_fields_transfer s t ev);[apply Kg;cbn;tauto|intros i I;unfold gas_cell;apply Kev;unfold buffer_offset in I;rewrite Off by lia;lia|exact Bf]|].
split.
+ destruct Ba as(hb & fb & sb & (Hb & Fb & Sb) & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8)).
rewrite Hc in Hb;injection Hb as <-.
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
change(w2n heap_limit)with scratchStart in Hi1;repeat split;try lia;assumption.
+ split;[split;[intros a A;rewrite Keep by(right;right;left;left;exact A);exact(Fz a A)|]|].
* intros pp q I tp T;destruct(Ff pp q I tp T)as(K136 & Kh).
assert(Ts:gas_cell s pp 136=panSem.Word tp)by(unfold gas_cell in *;rewrite K136;exact T).
destruct(Kfive pp q I tp Ts)as(J136 & Jh).
split;[rewrite J136;exact K136|intros i Ii;rewrite Jh by exact Ii;exact(Kh i Ii)].
* split;[exact Kg|split;[exact Dom|split;[exact Be|exists stop;split;[exact Hst|split;[exact Ast|lia]]]]].
Qed.
End QUK.

Module Qach.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrU Qtg QT Qcj QavO Qaf QJ QaP QaDL Qaa QN Qa7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Import finite_map.
Import Q3J Qame QLm QlU Qax Qid Qb5 QU.
Definition log_writer_helpers:=Eval vm_compute in grow_preparation 16(source_callees log_body).
Definition log_writer_member:=member_name log_writer_helpers.
Definition log_input_shape:lexical_env:=FEMPTY |+ (strlit "ntopics",One).
Lemma log_record_shapes:
forallb(excluded_entry log_record_store log_writer_member)(functions guestAst)=true /\
scalar_store_scope log_record_store log_writer_member log_input_shape log_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem log_store_value {F}(en st:state 64 F) nt addr rhs:
code en=guest_table ->has_word en(strlit "ntopics")nt ->
reached log_body en (Store addr rhs) st ->log_record_store(Store addr rhs)=true ->
forall v,eval st rhs=Some v ->exists w,v=ValWord w.
Proof.
intros C Nt R Mark;destruct log_record_shapes as(Closed & Scopes).
apply(scoped_stores_scalar _ _ Closed _ _ Scopes en st addr rhs C);[|exact R|exact Mark].
intros k sh Look;unfold log_input_shape in Look;rewrite FLOOKUP_UPDATE in Look.
destruct(decide _)as[E|N];[subst k;injection Look as <-;unfold slot_shape,has_word in *;rewrite Nt;reflexivity|discriminate Look].
Qed.



Import Qeg.
Import Parameters.
Theorem log_store_words {F}(en st z:state 64 F) nt floor off rhs r:
code en=guest_table ->allocated_through floor(globals en) ->has_word en(strlit "ntopics")nt ->
lreach log_body en (Store(increment(strlit "log")off)rhs) st ->w2n off<=32 ->
evaluate(Store(increment(strlit "log")off)rhs,st)=(r,z) ->
globals z=globals st /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory st a.
Proof.
intros C A Nt At Off Run.
assert(Test:log_record_store(Store(increment(strlit "log")off)rhs)=true).
{ change((true && (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Off. }
destruct(log_record_layout en st floor _ C A At Test)as(base & Ptr & _).
pose proof(increment_eval st _ base off Ptr)as Read.
destruct(log_store_address en st floor off rhs _ C A At Off Read)as(Low & High).
destruct(bounded_store_effect _ _ st z r _ 8 Read
ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Val;destruct(log_store_value en st nt _ _ C Nt(lreach_reached _ _ _ _ At) Test v Val)as(w & ->);cbn;lia) Run)as(G & W).
split;[exact G|intros a Side;apply W;unfold outside_interval;lia].
Qed.
End Qach.

Module Qaai.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrU Qtg QT Qcj QavO Qaf QJ QaP QaDL Qaa QN Qa7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Import Qach Q3J QyP Qax Qb5.
Definition log_special (p:prog 64):bool:=log_record_store p ||match p with
|panLang.Call(Some(None,None)) f [Var Local k;_;_]=>bool_decide(f=strlit "memcpy") && (bool_decide(k=strlit "log_address") ||bool_decide(k=strlit "data"))
|panLang.Call(Some(None,None)) f [Var Local k;_]=>bool_decide(f=strlit "u256_to_be32") &&bool_decide(k=strlit "t")
|panLang.Call(Some(None,None)) f [Var Global k;Var Local l]=>bool_decide(f=strlit "log_append") &&bool_decide(k=strlit "ev") &&bool_decide(l=strlit "log")
|_=>false end.
Definition log_boundary:=member_name(List.map strlit ["stack_pop";"extend_memory_cost1";"charge_gas";"alloc";"extend_memory";"require_not_static";"pc_add"]).
Example log_effects_checked:
checked_extra_effects log_special log_boundary log_body=true.
Proof. vm_compute;reflexivity. Qed.
Example log_evidence_lexical:
forallb(excluded_entry log_special log_writer_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)log_writer_member)(functions guestAst)=true /\excludes_site(fun _=>false)log_writer_member log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QMe Qbt QQ QgN QU Qag QbC Qan.
Import panProps.
Import Parameters.
Theorem log_effects_from_calls {F}(en:state 64 F)nt floor (P:state 64 F->Prop):
mapped en ->has_word en(strlit "ntopics")nt ->allocated_through floor(globals en) ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,log_boundary f=true ->calls_here site f args ->preserves_invocation log_body en P site f args) ->
(forall target f args x r y,log_special(panLang.Call target f args)=true ->lreach log_body en (panLang.Call target f args)x ->
P x ->evaluate(panLang.Call target f args,x)=(r,y) ->launch_flow r ->P y) ->
preserves_phrase log_body en P log_body.
Proof.
intros M Nt A Same Frame Calls Special.
apply(checked_extra_effects_sound log_body en P Same log_boundary Calls M log_special);[|exact log_effects_checked].
intros p Hit x r y At Px Run Flow.
destruct log_evidence_lexical as(Closed & Helpers & Root).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Closed Helpers Root (proj1 M) At Hit)as Lex.
destruct p;try discriminate Hit;try solve[eapply Special;eassumption].
change(log_record_store(Store e e0) || false=true)%bool in Hit;rewrite Bool.orb_false_r in Hit.
unfold log_record_store in Hit;solve_mark_match Hit;apply andb_true_iff in Hit as(Key & Small).
apply bool_decide_spec in Key;subst;apply N.leb_le in Small.
destruct(log_store_words en x y nt floor _ _ r (proj1 M) A Nt Lex Small Run)as(G & W).
apply(Frame x y G);[exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact W|exact Px].
Qed.
End Qaai.

Module Qdie.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qdy QT QU QoQ QaV QZ QdS Qaf Qan QJ QN Qa7.

Open Scope N_scope.
Local Abbreviation log_body:=(function_body guestFn_op_log).
Local Opaque evaluate guest_table.

Local Definition allocates_log_data(p:prog 64):bool:=
match p with DecCall key One f _ _=>bool_decide(key=strlit "data") &&bool_decide(f=strlit "alloc")|_=>false end.

Definition log_data_binding:prog 64:=Eval vm_compute in
hd panLang.Skip(collect_sites allocates_log_data log_body).

Definition copies_log_data(p:prog 64):bool:=
match p with
| panLang.Call _ f [Var Local key;_;Var Local bytes] =>
bool_decide(f=strlit "memcpy") &&bool_decide(key=strlit "data") &&bool_decide(bytes=strlit "n")
| _=>false end.

Local Definition log_data_copy_args: list(exp 64):=
[Var Local(strlit "data");
Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 24)]);Var Local(strlit "s")];
Var Local(strlit "n")].

Local Example log_data_binding_shape:
exists tail,
log_data_binding =
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]
(DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")log_data_copy_args)tail)) /\
allcalls(strlit "memcpy")tail=[].
Proof. unfold log_data_binding;eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.

Corollary log_data_allocation:
exists tail, log_data_binding =
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]tail.
Proof.
destruct log_data_binding_shape as(tail & Binding & _).
eexists;exact Binding.
Qed.

Local Fixpoint log_data_phase(known:bool)(p:prog 64):bool:=
(negb(copies_log_data p) ||known) &&
match p with
| Seq a b|If _ a b=>log_data_phase known a &&log_data_phase known b
| While _ b|Dec _ _ _ b=>log_data_phase known b
| DecCall _ _ _ _ b=>log_data_phase(known ||allocates_log_data p)b
| panLang.Call(Some(_,Some(_,(_,handler)))) _ _=>log_data_phase known handler
| _=>true
end.

Local Example log_data_phase_checked:
log_data_phase false log_body=true /\
collect_sites allocates_log_data log_body=[log_data_binding].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma lexical_data_clause {F}(en site:state 64 F)p:
lreach log_body en p site ->allocates_log_data p=true ->p=log_data_binding.
Proof.
intros At Mark.
assert(Found:forall q,List.In q(collect_sites allocates_log_data p) ->
List.In q(collect_sites allocates_log_data log_body)).
{ clear Mark;induction At as[|a s b t Prefix IH Edge];[auto|].
intros q InSite;apply IH;destruct Edge;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
assert(I:List.In p(collect_sites allocates_log_data p)).
{ destruct p;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity. }
specialize(Found p I);rewrite(proj2 log_data_phase_checked)in Found;destruct Found as[<-|[]];reflexivity.
Qed.

Theorem log_copy_comes_after_allocation {F}(en caller:state 64 F)q:
lreach log_body en q caller ->copies_log_data q=true ->
exists before,lreach log_body en log_data_binding before /\lreach log_data_binding before q caller.
Proof.
intros At Copy.
assert(Track:exists known,log_data_phase known q=true /\
(known=true ->exists before,lreach log_body en log_data_binding before /\
lreach log_data_binding before q caller)).
{ clear Copy;induction At as[|p s q t Prefix (known & Check & Prior) Edge].
- exists false;split;[exact(proj1 log_data_phase_checked)|discriminate].
- pose proof Edge as Forward.
assert(Advance:known=true ->exists before,lreach log_body en log_data_binding before /\
lreach log_data_binding before q t).
{ intro On;destruct(Prior On)as(before & Bind & Path).
exists before;split;[exact Bind|exact(lrs _ _ _ _ _ _ Path Forward)]. }
destruct Edge;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Watch LocalCheck].
+ exists known;exact(conj LocalCheck Advance).
+ exists known;exact(conj(proj1(proj1(andb_true_iff _ _)LocalCheck))Advance).
+ exists known;exact(conj(proj2(proj1(andb_true_iff _ _)LocalCheck))Advance).
+ exists known;apply andb_true_iff in LocalCheck as(L & R).
destruct(negb(bool_decide(w=n2w 0)))in *;[exact(conj L Advance)|exact(conj R Advance)].
+ exists known;exact(conj LocalCheck Advance).
+ exists known;split;[cbn[log_data_phase];now rewrite Watch,LocalCheck|exact Advance].
+ exists known;exact(conj LocalCheck Advance).
+ exists(known ||allocates_log_data(DecCall key sh f args q));split;[exact LocalCheck|].
intro Which;apply orb_true_iff in Which as[On|Binding].
* exact(Advance On).
* pose proof(lexical_data_clause en s _ Prefix Binding)as Exact.
rewrite Exact in Prefix,Forward.
exists s;split;[exact Prefix|exact(lrs _ _ _ _ _ _ (lr0 _ _)Forward)]. }
destruct Track as(known & Check & Origin).
destruct q;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Need _];
rewrite Copy in Need;exact(Origin Need).
Qed.

Import Qckq.
Theorem log_data_copy_region {F}(en caller:state 64 F)q args (lower:N):
code en=guest_table ->
(forall before,lreach log_body en log_data_binding before ->
exists n,has_word before(strlit "n")n /\w2n n<=25000000) ->
(forall before,lreach log_body en log_data_binding before ->
exists hp,FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord hp) /\lower<=w2n hp<=scratchStart) ->
lreach log_body en q caller ->copies_log_data q=true ->calls_here q(strlit "memcpy")args ->
forall dst src size,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord size] ->lower<=w2n dst /\w2n dst+w2n size<=scratchStart.
Proof.
intros Code Paid Heap At Copy Here.
destruct(log_copy_comes_after_allocation en caller q At Copy)as(before & Bind & Path).
destruct(Paid before Bind)as(n & Bytes & Limit).
pose proof(Heap before Bind)as Ceiling.
pose proof(lreach_code _ _ _ _ Code Bind)as CodeBefore.
destruct log_data_binding_shape as(tail & Clause & Last).
rewrite Clause in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)
as[(-> & _)|(body & ls & rt & value & last & Enter & Run & _ & Route)];[notsite Here|].
pose proof(increment_eval before _ _ (n2w 8) Bytes)as Read.
pose proof(frame_slot_offset n 8 ltac:(change(dimword 64)with 18446744073709551616;lia))as Add.
assert(Operands:extra.OPT_MMAP(eval before)[increment(strlit "n")(n2w 8)]=Some[ValWord(n+n2w 8)%w])
by(cbn[extra.OPT_MMAP];now rewrite Read).
destruct(alloc_dest_region before last _ body ls rt (n+n2w 8)%w value lower CodeBefore Enter Operands Ceiling Run)
as(dst & -> & Lower & Room).
set(one:=set_var _ _ _)in Route.
assert(KeepN:has_word one(strlit "n")n)by(unfold one,has_word;rewrite cont_key by discriminate;exact Bytes).
assert(Own:has_word one(strlit "data")dst)by(unfold one;exact(cont_here _ _ _ _)).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route)
as[(-> & _)|(b & loc & sh & v & z & _ & _ & _ & R)];[notsite Here|].
set(ready:=set_var _ _ _)in R.
destruct(lreach_seq _ _ _ _ _ R)as[(-> & _)|[Left|(mid & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Impossible;now rewrite Last in Impossible. }
apply lreach_plain2 in Left;destruct Left as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ P];subst args.
assert(N:has_word ready(strlit "n")n)by(unfold ready,has_word;rewrite cont_key by discriminate;exact KeepN).
assert(Destination:has_word ready(strlit "data")dst)by(unfold ready,has_word;rewrite cont_key by discriminate;exact Own).
intros out src size EvalArgs;cbn[log_data_copy_args extra.OPT_MMAP]in EvalArgs.
change(eval ready(Var Local(strlit "data")))with(FLOOKUP(locals ready)(strlit "data"))in EvalArgs.
change(eval ready(Var Local(strlit "n")))with(FLOOKUP(locals ready)(strlit "n"))in EvalArgs.
rewrite N,Destination in EvalArgs.
lazymatch type of EvalArgs with context[eval ready ?e]=>destruct(eval ready e)in EvalArgs end;
try discriminate EvalArgs.
injection EvalArgs as <- _ <-;rewrite Add in Room;lia.
Qed.
End Qdie.

Module Qb3z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qdf QaU Qazq QTz.

Open Scope N_scope.
Local Opaque evaluate.

Definition product_words (a b:word 64):word 64*word 64:=
let alo:=(a && n2w 4294967295)%w in let ahi:=word_lsr a 32 in
let blo:=(b && n2w 4294967295)%w in let bhi:=word_lsr b 32 in
let middle:=word_add_carry(alo*bhi)%w(ahi*blo)%w(n2w 0) in
let low:=word_add_carry(alo*blo)%w(word_lsl(fst middle)32)(n2w 0) in
(fst low,(ahi*bhi+(word_lsr(fst middle)32+(word_lsl(snd middle)32+(snd low+n2w 0))))%w).

Theorem evaluated_product_words {F}(s t:state 64 F)a b value:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return value),t) ->
value=panSem.RStruct[ValWord(fst(product_words a b));ValWord(snd(product_words a b))].
Proof.
intros A B Run;unfold function_body in Run;cbn[guestFn_mul64x64 body]in Run;unfold has_word in A,B.
repeat lazymatch type of Run with
| evaluate(Dec _ _ _ _,_)=_ =>
let Read:=fresh "Read" in let v:=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Rest & _);
clear Run;rename Rest into Run;mul_eval Read A B;injection Read as <-
| evaluate(Seq(Primitive _ _ _) _,_)=_ =>
let Args:=fresh "Args" in let vs:=fresh "vs" in let v:=fresh "v" in
destruct(return_after_primitive _ _ _ _ _ _ _ Run)as(vs & v & Args & Op & Rest);
clear Run;rename Rest into Run;mul_eval Args A B;injection Args as <-;injection Op as <-
end.
apply return_expr in Run;mul_eval Run A B;injection Run as <-;reflexivity.
Qed.

Local Lemma add_carry_parts (a b:word 64):
w2n(fst(word_add_carry a b(n2w 0)))+dimword 64*w2n(snd(word_add_carry a b(n2w 0)))=w2n a+w2n b.
Proof.
pose proof(w2n_lt a)as A;pose proof(w2n_lt b)as B.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
rewrite N.add_0_r;destruct(N.leb_spec (dimword 64)(w2n a+w2n b));cbn[fst snd].
- rewrite w2n_n2w,mod_range by lia.
change(w2n(n2w 1:word 64))with 1;lia.
- rewrite w2n_n2w,N.mod_small by lia.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.

Local Lemma carry_right_zero (a:word 64):word_add_carry a(n2w 0)(n2w 0)=(a,n2w 0).
Proof.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r,n2w_w2n.
destruct(N.leb_spec(dimword 64)(w2n a));[pose proof(w2n_lt a);lia|reflexivity].
Qed.

Local Lemma shift32_residue (x:word 64):
w2n(word_lsl x 32)=4294967296*(w2n x mod 4294967296).
Proof.
change(w2n(n2w(w2n x*4294967296):word 64)=4294967296*(w2n x mod 4294967296)).
rewrite w2n_n2w;change(dimword 64)with(4294967296*4294967296).
pose proof(N.div_mod(w2n x)4294967296 ltac:(discriminate))as Split.
pose proof(N.mod_lt(w2n x)4294967296 ltac:(discriminate))as Bound.
replace(w2n x*4294967296)with
(4294967296*(w2n x mod 4294967296)+(w2n x/4294967296)*(4294967296*4294967296))by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.

Theorem product_eight_exact (w:word 64):
w2n(fst(product_words(n2w 8)w))+dimword 64*w2n(snd(product_words(n2w 8)w))=8*w2n w.
Proof.
set(upper:=word_lsr w 32);set(lower:=(w && n2w 4294967295)%w).
set(high:=(n2w 8*upper)%w);set(low:=(n2w 8*lower)%w).
assert(U:w2n upper=w2n w/4294967296)by(unfold upper;rewrite w2n_lsr;reflexivity).
assert(L:w2n lower=w2n w mod 4294967296).
{ unfold lower,word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with 4294967296.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));change(dimword 64)with 18446744073709551616;
apply N.mod_small;lia. }
assert(W:w2n w=4294967296*w2n upper+w2n lower)by(rewrite U,L;apply N.div_mod;discriminate).
pose proof(w2n_lt w)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate))as Residue.
assert(H:w2n high=8*w2n upper).
{ unfold high,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
assert(P:w2n low=8*w2n lower).
{ unfold low,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
unfold product_words.
change((n2w 8 && n2w 4294967295)%w:word 64)with(n2w 8:word 64).
change(word_lsr(n2w 8:word 64)32)with(n2w 0:word 64).
fold lower upper low high;rewrite !mul_zero_word,carry_right_zero.
cbn[fst snd].
set(last:=word_add_carry low(word_lsl high 32)(n2w 0)).
change(word_lsl(n2w 0:word 64)32)with(n2w 0:word 64).
rewrite (proj1 WORD_ADD_0),(proj2 WORD_ADD_0),(proj2 WORD_ADD_0).
pose proof(add_carry_parts low(word_lsl high 32))as Carry;fold last in Carry.
rewrite shift32_residue,P in Carry.
assert(Shift:w2n(word_lsr high 32)=w2n high/4294967296)by(rewrite w2n_lsr;reflexivity).
pose proof(N.div_mod(w2n high)4294967296 ltac:(discriminate))as Parts.
assert(Bit:w2n(snd last)<=1).
{ unfold last,word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
cbn[snd];destruct(_ <=? _);[change(1<=1)|change(0<=1)];lia. }
unfold word_add;rewrite w2n_n2w,Shift;change(dimword 64)with 18446744073709551616 in *.
rewrite N.mod_small by lia;lia.
Qed.

Corollary log_data_product_no_overflow (w:word 64):
snd(product_words(n2w 8)w)=n2w 0 ->w2n(fst(product_words(n2w 8)w))=8*w2n w.
Proof.
intro Zero;pose proof(product_eight_exact w)as Product;rewrite Zero in Product.
change(w2n(n2w 0:word 64))with 0 in Product;now rewrite N.mul_0_r,N.add_0_r in Product.
Qed.
End Qb3z.

Module Qdif.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QgV QU Qaj Qoe Qb3z Qol Qn1 QN.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Example add_sat_decl:
FLOOKUP guest_table(strlit "add_sat")=
Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem successful_log_data_fee {F}(s t:state 64 F)bytes initial fee:
code s=guest_table ->has_word s(strlit "cost")initial ->
FLOOKUP(locals s)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(product_words(n2w 8)bytes));ValWord(snd(product_words(n2w 8)bytes))]) ->
evaluate(dynamic_log_fee,s)=(None,t) ->has_word t(strlit "cost")fee ->
w2n fee<=200000000 ->
w2n fee=w2n initial+8*w2n bytes /\w2n bytes<=25000000.
Proof.
intros Code Initial Dc Run Final Limit.
set(low:=fst(product_words(n2w 8)bytes))in *;set(high:=snd(product_words(n2w 8)bytes))in *.
rewrite evaluate_eqn in Run;cbn[dynamic_log_fee evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g] =>
assert(Test:eval s g=Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1)))
end.
{ cbn[eval];rewrite Dc.
change(Some(ValWord(if negb(bool_decide(high=n2w 0))then n2w 1 else n2w 0):panSem.v 64)=
Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1):panSem.v 64));
destruct(bool_decide(high=n2w 0));reflexivity. }
rewrite Test in Run;destruct(bool_decide(high=n2w 0))eqn:High.
2:{ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
unfold has_word in Final;cbn[set_kvar set_var set_locals locals]in Final.
rewrite FLOOKUP_UPDATE in Final;destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as <-;change(18446744073709551615<=200000000)in Limit;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run.
cbn iota in Run.
destruct(updated_local _ _ _ _ _ Run)as(vs & body & ls & sh & value & mid & Args & Lookup & Add & Loc).
cbn[extra.OPT_MMAP]in Args.
assert(Arg:eval s(RField 0(Var Local(strlit "dc")))=Some(ValWord low))by(cbn[eval];rewrite Dc;reflexivity).
change(eval s(Var Local(strlit "cost")))with(FLOOKUP(locals s)(strlit "cost"))in Args.
rewrite Initial,Arg in Args;injection Args as <-.
unfold has_word in Final;rewrite Loc,FLOOKUP_UPDATE in Final.
destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as ->.
unfold lookup_code in Lookup;rewrite Code,add_sat_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
assert(Start:has_word(set_locals(FEMPTY |+ (strlit "a",ValWord initial) |+ (strlit "b",ValWord low))
(dec_clock s))(strlit "a")initial).
{ unfold has_word;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Finite:ValWord fee<>ValWord gas_ceiling_word).
{ intros Eq;injection Eq as ->;change(18446744073709551615<=200000000)in Limit;lia. }
destruct(nonsaturated_add_extent _ mid initial low(ValWord fee)Start eq_refl Add Finite)
as(sum & Same & Exact).
injection Same as <-.
apply bool_decide_spec in High.
pose proof(log_data_product_no_overflow bytes High)as Data.
unfold low in Exact;rewrite Data in Exact;lia.
Qed.
End Qdif.

Module Qdig.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q1A Qbl Qdy QjZ QY QT QU Qgf Qaq Qaj Qcj Qoe Qdif Qb3z QQ Qbz QdS Qbp Qag Qaf Qan QJ Qbx QN Qa7 Qc7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition log_charge:prog 64:=
panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "cost")].

Local Example log_charging_decl:
FLOOKUP guest_table(strlit "charge_gas")=
Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma no_allocation_on_prefix {F}(s t:state 64 F)root q args:
allcalls(strlit "alloc")root=[] ->lreach root s q t ->calls_here q(strlit "alloc")args ->False.
Proof.
intros Absent At Here;pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Present;now rewrite Absent in Present.
Qed.

Local Lemma dynamic_log_frame {F}(s t:state 64 F):
code s=guest_table ->evaluate(dynamic_log_fee,s)=(None,t) ->
memory_globals t=memory_globals s.
Proof.
intros Code Run;rewrite evaluate_eqn in Run;cbn[dynamic_log_fee evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-;reflexivity|discriminate Run].
- destruct(returning_local_call s t (Some(strlit "cost"))(strlit "add_sat")_ Run)
as(body & ls & rt & value & last & Enter & Add & Frame & _).
destruct(reader_keep s last(strlit "add_sat")_ body ls rt _ ltac:(vm_compute;reflexivity)Code Enter Add)
as(Memory & Globals).
pose proof(f_equal (@memory_globals F) Frame)as Same.
change(memory_globals t=memory_globals last)in Same.
unfold memory_globals in *;now rewrite Same,Memory,Globals.
Qed.

Theorem log_charge_at_reached_allocation {F}(en caller:state 64 F)q args ev gas n:
mapped en ->frame_record ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
gas_cell en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
has_word en(strlit "n")n ->
FLOOKUP(locals en)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(product_words(n2w 8)n));ValWord(snd(product_words(n2w 8)n))]) ->
lreach(log_fee_region log_post_charge)en q caller ->calls_here q(strlit "alloc")args ->
has_word caller(strlit "n")n /\w2n n<=25000000.
Proof.
intros Map Record Ev Gas Bound NBytes Dc At Here.
unfold log_fee_region in At.
destruct(lreach_deccall _ _ _ _ _ _ _ _ At)
as[(-> & _)|(b1 & ls1 & rt1 & val & z1 & Enter1 & Add & Shape & Tail)];[notsite Here|].
destruct(shaped_one val Shape)as(initial & ->).
pose proof(reader_keep en z1(strlit "add_sat")_ b1 ls1 rt1 _ ltac:(vm_compute;reflexivity)
(proj1 Map)Enter1 Add)as(Mem1 & Globals1).
set(beg:=set_var(strlit "cost")(ValWord initial)(set_locals(locals en)z1))in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[During|(priced & Dynamic & AfterFee)]].
{ contradiction. }
{ exact(False_rect _(no_allocation_on_prefix _ _ dynamic_log_fee q args eq_refl During Here)). }
assert(CodeBeg:code beg=guest_table).
{ unfold beg;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Add);exact(proj1 Map). }
pose proof(dynamic_log_frame beg priced CodeBeg Dynamic)as Keep.
assert(PriceCode:code priced=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Dynamic);exact CodeBeg).
assert(PriceMap:mapped priced).
{ assert(MapBeg:mapped beg)by exact(mapped_preserved _ _ _ _ Add Map).
exact(mapped_preserved _ _ _ _ Dynamic MapBeg). }
change(lreach(Seq log_charge log_post_charge)priced q caller)in AfterFee.
destruct(lreach_seq _ _ _ _ _ AfterFee)as[(-> & _)|[During|(paid & Pay & AfterPay)]].
{ contradiction. }
{ exact(False_rect _(no_allocation_on_prefix _ _ log_charge q args eq_refl During Here)). }
destruct(call_none _ _ _ _ Pay)as(body & ls & rt & value & last & Enter & Charge & ->).
destruct(checked_scalar_call_argument priced(strlit "charge_gas")[Var Local(strlit "cost")]
body ls rt _ _ _ 0%nat(strlit "amount")(Var Local(strlit "cost"))PriceCode Enter
log_charging_decl eq_refl eq_refl)as(fee & -> & LocalCost & Amount).
set(ready:=set_locals ls(dec_clock priced))in *.
assert(Active:FLOOKUP(globals ready)(strlit "ev")=Some(ValWord ev)).
{ change(FLOOKUP(globals priced)(strlit "ev")=Some(ValWord ev)).
rewrite(f_equal snd Keep:globals priced=globals beg);unfold beg;cbn[globals set_var set_locals];now rewrite Globals1. }
assert(Reading:eval ready(gas_load(strlit "ev")64)=Some(ValWord gas)).
{ apply(frame_slot_read ready ev 64 gas Active).
- exact(scalar_frame_access ready ev 64 PriceMap Record ltac:(lia)eq_refl).
- unfold gas_cell,ready;cbn[memory set_locals dec_clock set_clock].
rewrite(f_equal fst Keep:memory priced=memory beg);unfold beg;cbn[memory set_var set_locals];now rewrite Mem1. }
destruct(charge_gas_debit ready last ev gas fee value Active Amount Reading Charge)as(gas_after & _ & Debit).
assert(BegCost:has_word beg(strlit "cost")initial)by(unfold beg;exact(cont_here _ _ _ _)).
assert(BegProduct:FLOOKUP(locals beg)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(product_words(n2w 8)n));ValWord(snd(product_words(n2w 8)n))])).
{ unfold beg;rewrite cont_key by discriminate;exact Dc. }
split.
- unfold has_word in *.
rewrite(lreach_lkeep(strlit "n")log_post_charge _ q caller ltac:(vm_compute;reflexivity)AfterPay).
change(FLOOKUP(locals priced)(strlit "n")=Some(ValWord n)).
pose proof(keeps_local_sound(strlit "n")(dynamic_log_fee,beg)ltac:(vm_compute;reflexivity)None priced Dynamic
(or_introl eq_refl))as Preserved.
cbn[snd]in Preserved;rewrite Preserved;unfold beg;rewrite cont_key by discriminate;exact NBytes.
- exact(proj2(successful_log_data_fee beg priced n initial fee CodeBeg BegCost BegProduct Dynamic LocalCost ltac:(lia))).
Qed.
End Qdig.

Module Qa5A.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbl Qdy QY QT QU Qaq Qaj Qdig Qoe Qb3z QQ QdS Qbp Qaf Qan QJ QN Qa7 Qazq.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Local Definition log_metered_frame {F}(s:state 64 F)ev gas:Prop:=
mapped s /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\gas_cell s ev 64=panSem.Word gas.

Local Lemma priced_log_pop {F}(s z:state 64 F)ev gas sp k value body ls rt:
log_metered_frame s ev gas ->frame_record ev ->gas_cell s ev 16=panSem.Word sp ->
QJ.entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
let next:=set_var k value(set_locals(locals s)z)in
log_metered_frame next ev gas /\gas_cell next ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros(Map & Ev & Gas) Record Stack Enter Run next.
destruct(pop_keep s z ev sp body ls rt value Map Record Ev Stack Enter Run)as(Globals & Cells & SP).
split;[|exact SP].
split;[exact(mapped_preserved _ _ _ _ Run Map)|split;[cbn[next set_var set_locals globals];now rewrite Globals|]].
unfold gas_cell,next;cbn[memory set_var set_locals];rewrite Cells.
- exact Gas.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.

Local Lemma priced_log_reader {F}(s z:state 64 F)ev gas k value f args body ls rt:
log_metered_frame s ev gas ->arithmetic_reader 5 f=true ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
log_metered_frame(set_var k value(set_locals(locals s)z))ev gas.
Proof.
intros(Map & Ev & Gas) Check Enter Run.
destruct(reader_keep s z f args body ls rt _ Check (proj1 Map) Enter Run)as(Mem & Globals).
split;[exact(mapped_preserved _ _ _ _ Run Map)|split].
- cbn[globals set_var set_locals];now rewrite Globals.
- unfold gas_cell;cbn[memory set_var set_locals];now rewrite Mem.
Qed.

Theorem log_handler_paid_allocation {F}(en caller:state 64 F)q args ev gas sp:
mapped en ->frame_record ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
gas_cell en ev 16=panSem.Word sp ->gas_cell en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
lreach log_body en q caller ->calls_here q(strlit "alloc")args ->
exists n,has_word caller(strlit "n")n /\w2n n<=25000000.
Proof.
intros Map Record Ev SP Gas Bound At Here.
pose proof(conj Map(conj Ev Gas):log_metered_frame en ev gas)as Frame.
cbn[function_body guestFn_op_log body]in At.
destruct(lreach_deccall _ _ _ _ _ _ _ _ At)
as[(-> & _)|(b1 & ls1 & rt1 & v1 & z1 & Enter1 & Run1 & _ & Route1)];[notsite Here|].
destruct(priced_log_pop en z1 ev gas sp(strlit "start")v1 b1 ls1 rt1
Frame Record SP Enter1 Run1)as(F1 & SP1).
set(s1:=set_var _ _ _)in Route1,F1,SP1.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route1)
as[(-> & _)|(b2 & ls2 & rt2 & v2 & z2 & Enter2 & Run2 & _ & Route2)];[notsite Here|].
destruct(priced_log_pop s1 z2 ev gas _ (strlit "size")v2 b2 ls2 rt2
F1 Record SP1 Enter2 Run2)as(F2 & _).
set(s2:=set_var _ _ _)in Route2,F2.
destruct(lreach_seq _ _ _ _ _ Route2)as[(-> & _)|[Guard|(s3 & Guard & Route3)]];[notsite Here| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Guard Here)as Impossible;vm_compute in Impossible;contradiction. }
pose proof(if_raise_none _ _ _ s2 s3 Guard)as ->.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route3)
as[(-> & _)|(b3 & ls3 & rt3 & v3 & z3 & Enter3 & Run3 & Sh3 & Route4)];[notsite Here|].
destruct(shaped_one v3 Sh3)as(n & ->).
pose proof(priced_log_reader s2 z3 ev gas(strlit "n")(ValWord n)(strlit "sat_word")_ b3 ls3 rt3
F2 ltac:(vm_compute;reflexivity)Enter3 Run3)as F3.
set(s4:=set_var _ _ _)in Route4,F3.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route4)
as[(-> & _)|(b4 & ls4 & rt4 & v4 & z4 & Enter4 & Run4 & _ & Route5)];[notsite Here|].
pose proof(priced_log_reader s4 z4 ev gas(strlit "x")v4(strlit "extend_memory_cost1")_ b4 ls4 rt4
F3 ltac:(vm_compute;reflexivity)Enter4 Run4)as F4.
set(s5:=set_var _ _ _)in Route5,F4.
assert(N5:has_word s5(strlit "n")n).
{ unfold s5,has_word;rewrite cont_key by discriminate;unfold s4;exact(cont_here _ _ _ _). }
destruct(lreach_deccall _ _ _ _ _ _ _ _ Route5)
as[(-> & _)|(b5 & ls5 & rt5 & v5 & z5 & Enter5 & Run5 & Shape5 & FeeRoute)];[notsite Here|].
pose proof(priced_log_reader s5 z5 ev gas(strlit "dc")v5(strlit "mul64x64")_ b5 ls5 rt5
F4 ltac:(vm_compute;reflexivity)Enter5 Run5)as F5.
destruct(entry_locals s5 _ _ b5 ls5 rt5 _ _ _[ValWord(n2w 8:word 64);ValWord n]
(proj1(proj1 F4))mul64_lookup Enter5 ltac:(cbn[extra.OPT_MMAP eval];rewrite N5;reflexivity))
as(-> & ->).
lazymatch type of Run5 with evaluate(_,?state)=_=>set(entry:=state)in Run5 end.
assert(Eight:has_word entry(strlit "a")(n2w 8)).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Bytes:has_word entry(strlit "b")n).
{ unfold entry,has_word;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
pose proof(evaluated_product_words entry z5 (n2w 8) n v5 Eight Bytes Run5)as ->.
set(s6:=set_var _ _ _)in FeeRoute,F5.
assert(N6:has_word s6(strlit "n")n)by(unfold s6,has_word;rewrite cont_key by discriminate;exact N5).
destruct F5 as(Map6 & Ev6 & Gas6).
exists n.
refine(log_charge_at_reached_allocation s6 caller q args ev gas n Map6 Record Ev6 Gas6 Bound N6
_ FeeRoute Here).
unfold s6;exact(cont_here _ _ _ _).
Qed.
End Qa5A.

Module QcQR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrU Qtg QT Qcj QavO Qaf QJ QaP QaDL Qaa QN Qa7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).
Import Qax Qcd Qcv Qju QbR Qf2 QgR Qan QcZ.
Import Q3J Qdie QQ Qa5A Qpw Qaq QaK QY Qae QU QaDL Qnn.
Import Parameters.
Theorem log_paid_data_window {F}(en caller:state 64 F) q args ev gas height floor:
mapped en ->frame_record ev ->active_child en ev ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->
w2n gas<=200000000 ->allocated_through floor(globals en) ->
lreach log_body en q caller ->copies_log_data q=true ->calls_here q(strlit "memcpy")args ->
forall dst src n,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord n] ->
floor<=w2n dst /\w2n dst+w2n n<=scratchStart.
Proof.
intros M Fr Ev H G Gas Floor At Site Here;apply(log_data_copy_region en caller q args floor (proj1 M));try assumption.
- intros before Bind;destruct log_data_allocation as(tail & E).
refine(log_handler_paid_allocation en before log_data_binding _ ev gas height M Fr Ev H G Gas Bind _);rewrite E;split;reflexivity.
- intros before Bind;apply(log_heap_floor_at_destination en before floor _ (proj1 M) Floor(lreach_reached _ _ _ _ Bind)).
destruct log_data_allocation as(tail & ->);reflexivity.
Qed.



Import Qdy.
Theorem log_copy_avoids {F}(en caller:state 64 F) args ev gas height floor addr:
mapped en ->frame_record ev ->active_child en ev ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->
w2n gas<=200000000 ->allocated_through floor(globals en) ->
lreach log_body en (panLang.Call(Some(None,None))(strlit "memcpy")args) caller ->
w2n addr+8<=floor \/scratchStart<=w2n addr ->memcpy_avoids caller args addr.
Proof.
intros M Fr Ev H G Gas Floor At Side dst src n Args.
pose proof(allcalls_reach _ _ _ _ _ _ At (conj eq_refl eq_refl))as Sites.

assert(Window:floor<=w2n dst /\w2n dst+w2n n<=scratchStart).
{ cbv [log_body function_body guestFn_op_log allcalls] in Sites; cbn in Sites.
destruct Sites as[<-|[<-|[]]].
- exact(log_address_copy_window en caller floor _ dst src n (proj1 M) Floor At Args).
- exact(log_paid_data_window en caller _ _ ev gas height floor M Fr Ev H G Gas Floor At eq_refl (conj eq_refl eq_refl) dst src n Args). }
change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QcQR.

Module QcQS.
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
Import Qaw Qco Qbk QQ ProtectedGlobal QbK Qad Qaa.
Import QeH Qff.
Import QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qbt Qan Qbg Qa6 Qab Qaf.
Import QdZ Qee QbM QaT Qjn QaN QaF QbC.
Import Qir QdP.
Import Qp1 Qg1 Qiu QiU QiH Qb5 Qbo QaW Qht Qiv Qmy Qd7 QpZ RunInvCont QmG Qp8 Qig Qpn.
Import SiteEm Qn6 QoI QiE Qiz QiP Qj0 Qax QcO Qo7 PlacedSites Qna QlW HandlerFam3 Qnp QoV Qah QnU CoreSites2 QoE Qo2 QkI Qne QlQ QiK QoM QoL QeT Qa4 Qae Qay Qat QbP Qcj Qbq Qnn Qa7 Qpe Qmb Qlk Qol Qaj QhH QeK QhF Qbl Qo1 QoZ Qgf Qon Qao Qag QnP QgV Qe5 Qn1 Qo3 Qc7 Qbz Qjq Qa8 QdS QkR Qlr QjR Qph QjB QhG Qa9 Qpf QoQ Qo6 Qkq CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Q3J Qpw QaP QaDL.
Theorem log_topic_words {F}(en caller z:state 64 F)q args body ls rt r nt floor:
code en=guest_table ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->allocated_through floor(globals en) ->
lreach (function_body guestFn_op_log) en q caller ->calls_here q(strlit "u256_to_be32")args ->
entry_call caller(strlit "u256_to_be32")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return r),z) ->
globals z=globals caller /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory caller a.
Proof.
intros C Ln Nt Floor R Here En Run.
assert(HA:forall y sh args tl (s:state 64 F),lreach(function_body guestFn_op_log)en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart).
{ intros y sh es tl s At;exact(log_heap_floor_at_destination en s floor _ C Floor(lreach_reached _ _ _ _ At)eq_refl). }
assert(Cu:code caller=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(log_topic_region en caller q args nt floor C Ln Nt HA R Here v1 o Av)as Bo.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord o]))(dec_clock caller))=guest_table)by exact Cu.
change scratchStart with 2952790016 in Bo.
destruct(u256_writes _ z o r Ce ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia) Run)as(G & W).
split;[exact G|intros a Side;apply W;change scratchStart with 2952790016 in Side;lia].
Qed.
End QcQS.

Module Q5K.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrU Qtg QT Qcj QavO Qaf QJ QaP QaDL Qaa QN Qa7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Import Qach Q3J QyP Qax Qb5.

Import Qaai QcQR QcQS QbC Qgf Qau QpA QckC Qbo Qnn QcS QU QQ Qaq QaK QY Qan Qao.
Import Parameters.
Definition log_writing_call f:=List.In f [strlit "memcpy";strlit "u256_to_be32";strlit "log_append"].
Lemma log_writing_call_returns {F}(x z:state 64 F) f args r:
code x=guest_table ->log_writing_call f ->evaluate(panLang.Call(Some(None,None))f args,x)=(r,z) ->launch_flow r ->
exists body ls rt v y,QJ.entry_call x f args body ls rt /\evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) /\z=set_locals(locals x)y.
Proof.
intros C Names Run Flow.
assert(Safe:primitive_evm_safe_callee 6 f=true).
{ destruct Names as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 6) (panLang.Call(Some(None,None))f args) Safe x z ex C Run). }
destruct(ordinary_call_exit _ _ _ _ _ Run Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & -> & _).
exact(call_none _ _ _ _ Run).
Qed.

Theorem log_copy_frame {F}(en x z:state 64 F)args ev gas height floor r:
mapped en ->frame_record ev ->active_child en ev ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->
w2n gas<=200000000 ->allocated_through floor(globals en) ->
lreach log_body en (panLang.Call(Some(None,None))(strlit "memcpy")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,x)=(r,z) ->launch_flow r ->
globals z=globals x /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M Fr Ev H G Gas Floor At Run Flow;pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
destruct(log_writing_call_returns x z _ _ r C (or_introl eq_refl) Run Flow)as(body & ls & rt & v & y & En & Copy & ->).
pose proof En as(vs & Args & Found & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C memcpy_table Found)as ->.
split;[exact(memcpy_globals (set_locals ls(dec_clock x)) y _ C Copy)|intros a Side].
pose proof(log_copy_avoids en x args ev gas height floor a M Fr Ev H G Gas Floor At Side)as Avoid.
exact(Qbo.run_memory_cell _ (set_locals ls(dec_clock x)) a C (memcpy_summary x args _ ls rt a C En Avoid)
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbo.checked_callee _ _ _ _ _ _ C En)_ y Copy).
Qed.


Theorem log_topic_frame {F}(en x z:state 64 F)args nt floor r:
code en=guest_table ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->allocated_through floor(globals en) ->
lreach log_body en (panLang.Call(Some(None,None))(strlit "u256_to_be32")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")args,x)=(r,z) ->launch_flow r ->
globals z=globals x /\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros C Nt Bound Floor At Run Flow.
destruct(log_writing_call_returns x z _ _ r (lreach_code _ _ _ _ C At) (or_intror(or_introl eq_refl)) Run Flow)
as(body & ls & rt & v & y & En & Write & ->).
exact(log_topic_words en x y _ args body ls rt v nt floor C Nt Bound Floor At (conj eq_refl eq_refl) En Write).
Qed.
End Q5K.

Module QadL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QrU Qtg QT Qcj QavO Qaf QJ QaP QaDL Qaa QN Qa7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation log_body:=(function_body guestFn_op_log).

Import Qach Q3J QyP Qax Qb5.

Import Qaai Q5K QQ Qaq QaK QY Qan Qbt Qag QbC QU.
Import panProps.
Import Parameters.
Lemma log_special_callee target f args:log_special(panLang.Call target f args)=true ->
target=Some(None,None) /\ log_writing_call f.
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;split;[reflexivity|];unfold log_special in Hit;cbn [log_record_store] in Hit;rewrite Bool.orb_false_l in Hit.
unfold log_writing_call;cbn[List.In].
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
End QadL.

Module QWn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QpR QLT Qhf Qih QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

Import QKk Qxl Qqd Qro QIr Qiy Qbt Ql7 Qxq.
Import Q1m QXS Qzn.
Local Opaque guest_table guestAst evaluate.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn.
Import QiV QgD Qay Qcq QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai.
Local Opaque guest_table guestAst evaluate.

 
Definition log_inv {F}(en:state 64 F) hp0 bs tx msg owns ev rec tail l(x:state 64 F):=
xinv ev rec tail l x /\placed_frame_buffer x ev /\guest_arenas x /\log_frozen en x hp0 bs tx msg owns((ev,rec)::tail) /\
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs x=memaddrs en /\be x=be en /\exists h,heap_ptr_at x h /\aligned 3 h /\w2n hp0<=w2n h<=w2n heap_limit.

Lemma log_inv_same {F}(en x y:state 64 F) root stack hp0 bs tx msg owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
log_inv en hp0 bs tx msg owns ev rec tail l x ->log_inv en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Eq D B(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as G.
split;[exact(xinv_data x y root stack ev rec tail l N Eq D Lx)|].
split;[exact(buffer_data_transfer x y ev Eq Bf)|].
split;[unfold guest_arenas,arena_pointers in *;rewrite G;exact Ba|].
split;[exact(frozen_mem_same en x y hp0 bs tx msg owns _ Mem Fz)|].
rewrite G,D,B;unfold heap_ptr_at;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.

 
Lemma log_inv_frame {F}(en x y:state 64 F) root stack hp0 bs tx msg fence first owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
packet_state en ev rec tail ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
log_inv en hp0 bs tx msg owns ev rec tail l x ->log_inv en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Ren H0 Pen G D B Keep(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Fr:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\full_packet en p r).
{ pose proof Pen as(ActE & TlE & _).
intros p r[E|I];[injection E as <- <-;exact(conj Fe ActE)|split;[exact(proj2(nested_records_above _ _ _ _ _ N p r I))|exact(TlE p r I)]]. }
split;[exact(frame_xinv en x y root stack ev rec tail l hp0 N H0 Pen(proj2 Fz)G D Keep Lx)|].
split;[|split;[|split;[exact(frozen_frame en x y hp0 bs tx msg fence first owns _ Ren H0 Fr Keep Fz)|]]].
- exact(proj1(frame_buffer_arenas x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- exact(proj2(frame_buffer_arenas x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- rewrite G,D,B;unfold heap_ptr_at;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.


Import QaW Qb5 Qxl QIN QpA Qae QbP Qat Qhx QdS Qbl Qbt QQ.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.

Definition heap_keys:=map strlit["heap_ptr";"bs";"ts"].
Lemma keys_kept_by {F}(x t:state 64 F) f args p ls rt r:
(forall key,List.In key heap_keys ->preserves_key key 8 f=true) ->panSem.code x=guest_table ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->
forall key,List.In key heap_keys ->FLOOKUP(globals t)key=FLOOKUP(globals x)key.
Proof.
intros K C(vs & _ & L & _)E key In;rewrite C in L.
exact(preserves_key_sound key 8 f(K key In)vs p ls rt L(set_locals ls(dec_clock x))t r C E).
Qed.

 
Lemma alloc_log_invocation {F} root(start en:state 64 F) rootf stack ev rec tail l hp0 bs tx msg owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,calls_here site(strlit "alloc")args ->
preserves_invocation root start(log_inv en hp0 bs tx msg owns ev rec tail l)site(strlit "alloc")args.
Proof.
intros M N site args Here x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(alloc_buffer_arenas_invocation root start ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft & Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & Orig & Room & Limit & _ & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h1))in Orig.
unfold heap_ptr_at in Hh;rewrite Hh in Orig;injection Orig as <-.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(heap_next h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
pose proof(Room(proj2 Sh))as Up.
assert(Grow:forall low,allocated_through low(globals x) ->allocated_through low(globals t)).
{ intros low(h2 & H2 & L2 & U2);rewrite Hh in H2;injection H2 as <-;exists(heap_next h bytes);split;[exact Gq|lia]. }
split;[exact(xinv_heap_update x t rootf stack ev rec tail l N Mem Dom Gk Grow Lx)|].
split;[exact Bft|split;[exact Bat|split;[exact(frozen_mem_same en x t hp0 bs tx msg owns _ Mem Fz)|]]].
rewrite !Gk by(intro E;discriminate E).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists(heap_next h bytes);split;[exact Gq|split;[exact(aligned_heap_next h bytes)|lia]].
Qed.

 
Lemma log_calls {F}(start en:state 64 F) rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(log_inv en hp0 bs tx msg owns ev rec tail l)site f args.
Proof.
intros Cs Root M N Ren H0 site f args B Here.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
apply member_name_in in B;cbn in B.
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
preserves_invocation(function_body guestFn_op_log)en(log_inv en hp0 bs tx msg owns ev rec tail l)site f args).
{ intros Name x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
assert(Se:stack_effect f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct(frozen_stack_invocation _ en en rootf stack ev rec tail l hp0 bs tx msg fence first owns M N Ren H0 site f args Se Here x p ls rt r t At(conj Lx Fz)Enter Body Fl)as(Lt & Fzt).
destruct(buffer_arenas_stack_invocation _ en ev rec M Fe site f args Name Here x p ls rt r t At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_ & Bft & Bat).
destruct(stack_call_catalog_observation _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1(proj1 Lx))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_ & Keys & _).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k catalog_leaf_keys)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[catalog_leaf_keys handler_global_keys catalog_opcode_keys table_global_keys];cbn;auto 12).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(Kin _(or_intror(or_introl eq_refl)))),(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl))))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold heap_ptr_at in *;rewrite(Keys _(Kin _(or_introl eq_refl)));exact Hh|exact(conj Ah Sh)]. }
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
log_inv en hp0 bs tx msg owns ev rec tail l x ->log_inv en hp0 bs tx msg owns ev rec tail l y)
by(intros x y E D Be;exact(log_inv_same en x y rootf stack hp0 bs tx msg owns ev rec tail l N E D Be)).
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- exact(Stack(or_introl eq_refl)).
- exact(reader_invocation _ en _ _ log_reader_names Same M site args Here).
- exact(Stack(or_intror(or_introl eq_refl))).
- exact(alloc_log_invocation _ en en rootf stack ev rec tail l hp0 bs tx msg owns M N site args Here).
- intros x p ls rt r t At(Lx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh)Enter Body Fl.
destruct(extend_frozen_invocation start en en _ rootf stack ev rec tail l hp0 bs tx msg fence first owns Cs Root M N Ren H0 site args Here
x p ls rt r t At(conj(conj Lx Fz)(conj Bf Ba))Enter Body Fl)as((Lt & Fzt) & Bft & Bat).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(KK:forall key,List.In key heap_keys ->preserves_key key 8(strlit "extend_memory")=true)
by(intros key I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
pose proof(keys_kept_by x t _ args p ls rt r KK(proj1 Mx)Enter Body)as Keys.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(or_intror(or_introl eq_refl))),(Keys _(or_intror(or_intror(or_introl eq_refl)))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold heap_ptr_at in *;rewrite(Keys _(or_introl eq_refl));exact Hh|exact(conj Ah Sh)].
- exact(reader_invocation _ en _ _ static_check_reader Same M site args Here).
- exact(Stack(or_intror(or_intror eq_refl))).
Qed.


Import Q5K Qach Q3J QyP Qau Qgf QjZ Qa7 QbC Qag.
Local Opaque guest_table guestAst evaluate.

Lemma log_append_special_args target args:log_special(panLang.Call target(strlit "log_append")args)=true ->
args=[Var Global(strlit "ev");Var Local(strlit "log")].
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;unfold log_special in Hit;cbn [log_record_store] in Hit;rewrite Bool.orb_false_l in Hit.
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.

 
Theorem log_body_rule_ev {F}(en:state 64 F)nt floor ev gas height(P:state 64 F->Prop):
mapped en ->has_word en(strlit "ntopics")nt ->w2n nt<=4 ->allocated_through floor(globals en) ->
frame_record ev ->active_child en ev ->gas_cell en ev 16=Word height ->gas_cell en ev 64=Word gas ->w2n gas<=200000000 ->
(forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,log_boundary f=true ->calls_here site f args ->preserves_invocation(function_body guestFn_op_log)en P site f args) ->
(forall x r y,lreach(function_body guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
P x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->launch_flow r ->P y) ->
preserves_phrase(function_body guestFn_op_log)en P(function_body guestFn_op_log).
Proof.
intros M Nt Bound Alloc Fr Ev H G Gas Same Frame Calls Append.
refine(log_effects_from_calls en nt floor P M Nt Alloc Same Frame Calls _).
intros target f args x r y Mark At Px Run Flow;destruct(log_special_callee _ _ _ Mark)as(-> & Names).
destruct Names as[<-|[<-|[<-|[]]]].
- destruct(log_copy_frame en x y args ev gas height floor r M Fr Ev H G Gas Alloc At Run Flow)as(Keys & Words).
exact(Frame x y Keys (proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words Px).
- destruct(log_topic_frame en x y args nt floor r (proj1 M) Nt Bound Alloc At Run Flow)as(Keys & Words).
exact(Frame x y Keys (proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Words Px).
- pose proof(log_append_special_args _ _ Mark)as ->.
exact(Append x r y At Px Run Flow).
Qed.

Lemma log_append_decl:FLOOKUP guest_table(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

 
Lemma log_append_inv {F}(en x y:state 64 F) root stack ev rec tail l hp0 bs tx msg fence first owns r:
mapped en ->nested_frames root stack((ev,rec)::tail) ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
packet_state en ev rec tail ->
lreach(function_body guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
log_inv en hp0 bs tx msg owns ev rec tail l x ->append_slot_apart en x ev hp0 bs tx msg owns tail ->
evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->launch_flow r ->
log_inv en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros M N Ren H0 Pen R Lx Ap E Fl.
pose proof Lx as(Xx & Bf & Ba & Fz & Kb & Kt & Dx & Bx & h & Hh & Ah & Sh).
assert(Cx:panSem.code x=guest_table)by exact(lreach_code _ _ _ _(proj1 M)R).
assert(Mx:mapped x)by(split;[exact Cx|rewrite Dx;exact(proj2 M)]).
destruct r as[rr|].
- exfalso.
assert(Normal:normal_or_return(Some rr)).
{ destruct rr as[| | | |rv|tag ex|evt];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])
ltac:(vm_compute;reflexivity)x y _ Cx E). }
destruct(ordinary_call_exit _ _ _ _ _ E Normal)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Er & _);discriminate Er.
- destruct(call_none _ _ x y E)as(b & ls & rt & v & z & Enter & Body & ->).
destruct(checked_scalar_call_argument x(strlit "log_append")_ b ls rt _ _ _ 0%nat(strlit "e")(Var Global(strlit "ev"))Cx Enter log_append_decl eq_refl eq_refl)as(w & -> & Ew & He).
destruct(checked_scalar_call_argument x(strlit "log_append")_ _ ls rt _ _ _ 1%nat(strlit "log")(Var Local(strlit "log"))Cx Enter log_append_decl eq_refl eq_refl)as(lg & _ & _ & Hl).
pose proof Xx as(((Ev & _) & _) & _).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Ew;unfold active_child in Ev;rewrite Ev in Ew;injection Ew as <-.
destruct(append_body_step en(set_locals ls(dec_clock x))z root stack ev rec tail l hp0 bs tx msg fence first owns lg h v
N Ren H0 Pen Mx He Hl Hh(proj1 Sh)(proj2 Sh)Ah Xx Bf Ba Fz Ap Body)as(_ & Xz & Bfz & Baz & Fzz & Kz & Dz & Bez & stop & Hst & Ast & Sst).
assert(Lz:log_inv en hp0 bs tx msg owns ev rec tail l z).
{ split;[exact Xz|split;[exact Bfz|split;[exact Baz|split;[exact Fzz|]]]].
rewrite(Kz(strlit "bs")ltac:(cbn;tauto)),(Kz(strlit "ts")ltac:(cbn;tauto)).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs z=memaddrs en);rewrite Dz;exact Dx|split;[change(be z=be en);rewrite Bez;exact Bx|]]]].
exists stop;split;[exact Hst|split;[exact Ast|lia]]. }
exact(log_inv_same en z _ root stack hp0 bs tx msg owns ev rec tail l N eq_refl eq_refl eq_refl Lz).
Qed.


 
Lemma log_inv_entry {F}(en:state 64 F) hp0 bs tx msg fence first owns ev rec tail l:
xinv ev rec tail l en ->placed_frame_buffer en ev ->guest_arenas en ->runtime_tables_owning en bs tx msg fence first owns ->heap_ptr_at en hp0 ->
log_inv en hp0 bs tx msg owns ev rec tail l en.
Proof.
intros Lx Bf Ba Ren H0.
pose proof Ren as(h & _ & _ & _ & H & Ah & Hi & _).
unfold heap_ptr_at in H0,H;rewrite H0 in H;injection H as <-.
split;[exact Lx|split;[exact Bf|split;[exact Ba|split;[split;[intros;reflexivity|intros p r I tab T;split;[reflexivity|intros;reflexivity]]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists hp0;split;[exact H0|split;[exact Ah|lia]]]]]].
Qed.

 
End QWn.

Module Q5L.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import QNm Q3x.
Import QWa QQj QZx.
Import Qi0 Qih Ql7 QcQ Qam Qg4 Qs6.
Import QGD Qdl QbD Qpg Qxq.
Import QwD QAk QpQ.
Import QDb Qeg Qdm Qct QdP QnF.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac.
Import Parameters.
Import QiH Qaw Qco Qbk QQ Qah ProtectedGlobal QbK Qaa.
Import Qff.
Import Qaj QY.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import Qee QbM QaT Qjn QaN QaF QbC.
Import QiU Qht.
Import Qld Qj6.
Import Qef QJa QKP.
Import QgM.
Import QNM QN1.
Import QN7 Qwk.
Import Qks QjJ Qsc QbD Qfc.
Import Qnw Qrb.
Import Qxl Qlp QeH Qiv.
Import QdZ QIh QPh Qc6 Qay Qk3 QZ.
Import Qag QOp QAS Qqs QH2 QBI QaC QaI Qbz Qc7.
Import Qr5 Qqu.
Import Qir QmO.
Import Qaae QKQ QnS Qu2.
Import QKX QIP QGD Qih QpQ Ql7 QcQ Qpg Qam QiA Qwz Q1u QBf QaP Qad Qae QaW QwD QAk Qeg Qdm Qct QdP QnF Qg1 QiG Qmy Qa4.
Import QeK Qiu QaK.
Import Qjt QfD QhB.
Import Qro Qqd QTC Qhf Qi0.

Open Scope N_scope.

Import QpR QLT Qhf Qih QaQ.
Import Qa3 QaS Qaw Qa2 QaH Qdh Qbh.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.

Import QKk Qxl Qqd Qro QIr Qiy Qbt Ql7 Qxq.
Import Q1m QXS Qzn.
Local Opaque guest_table guestAst evaluate.

Import Q7e ProtectedGlobal QUK Q1m QXS Qzn QWn.
Import QiV QgD Qay QIP Qiy Qro QIr Ql7 Qih.
Import QadL Qaai QaW Qb5 Qxl QIN QpA Qae QbP Qat Qhx QdS Qbl Qbt QQ Q5K Qach Q3J QyP Qau Qgf QjZ Qa7 QbC Qag QHO QiD QhB QiZ Qnw Qh3 QEs QqO QAd Qjj.
Import Qig QZ Qcq Qea Qab Qaa QCa Qxe QP0 Qrb Qdm.
Import SourceSemantics.
Local Opaque guest_table guestAst evaluate.

 






 
Lemma log_calls_observed {F}(start en:state 64 F) rootf stack ev rec tail:
panSem.code start=guest_table ->reached QG.entry_call start(function_body guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,log_boundary f=true ->calls_here site f args ->
preserves_invocation(function_body guestFn_op_log)en(fun x=>executing_stack_state x ev rec /\placed_frame_buffer x ev /\guest_arenas x /\observed_equal en x ev rec)site f args.
Proof.
intros Cs Root M N site f args B Here x p ls rt r t At(Sx & Bf & Ba & Ox)Enter Body Fl.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply member_name_in in B;cbn in B.
assert(ByMem:memory t=memory x ->globals t=globals x ->executing_stack_state t ev rec /\placed_frame_buffer t ev /\guest_arenas t /\observed_equal en t ev rec).
{ intros Mt Gt;assert(D:memory_globals t=memory_globals x)by(unfold memory_globals;rewrite Mt,Gt;reflexivity).
split;[exact(executing_stack_data x t ev rec D Sx)|split;[exact(buffer_data_transfer x t ev D Bf)|split;[unfold guest_arenas,arena_pointers in *;rewrite Gt;exact Ba|]]].
intros a A;rewrite Mt;exact(Ox a A). }
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- destruct(buffer_arenas_stack_invocation _ en ev rec M Fe site _ args(or_introl eq_refl)Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(banked_stack_invocation _ en en ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(reader_keep x t _ args p ls rt r log_reader_names(proj1 Mx)Enter Body)as(Mt & Gt);exact(ByMem Mt Gt).
- destruct(buffer_arenas_stack_invocation _ en ev rec M Fe site _ args(or_intror(or_introl eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(banked_stack_invocation _ en en ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(alloc_buffer_arenas_invocation _ en ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft & Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(safe_entry_no_err _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(bytes & -> & Arg & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1 & _ & _ & _ & _ & Mem & G).
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
split;[|split;[exact Bft|split;[exact Bat|intros a A;rewrite Mem;exact(Ox a A)]]].
apply(executing_stack_keys x t ev rec Fe Gap);[intros k I;apply Gk;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];intro Eq;discriminate Eq|intros i _;rewrite Mem;reflexivity|intros off _;rewrite Mem;reflexivity|exact Sx].
- set(u:=set_locals ls(dec_clock x))in *.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
split;[exact Sz|split;[exact Bz|split;[exact Az|]]].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(executing_stack_floor x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(reader_keep x t _ args p ls rt r static_check_reader(proj1 Mx)Enter Body)as(Mt & Gt);exact(ByMem Mt Gt).
- destruct(buffer_arenas_stack_invocation _ en ev rec M Fe site _ args(or_intror(or_intror eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St & Bft & Bat).
destruct(banked_stack_invocation _ en en ev rec site(strlit "pc_add")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_ & Ot).
exact(conj St(conj Bft(conj Bat Ot))).
Qed.

 
End Q5L.

Module QcyF.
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
Import QT QN QU QaU Qaj Qat QgV Qau Qbp Qdf Qdk QhS Qcu QY QbO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qoe.
Definition log_dispatch_leaf : prog 64 :=Seq
(Call (Some(None,None)) (strlit "op_log") [Op Sub [Var Local(strlit "op");Const(n2w 160)]])
(panLang.Return(Const(n2w 0))).
Lemma log_dispatch_routes (op:N) : 160<=op<=164 ->
exists n,dispatch_route (n2w op) dispatcher=Some(n,Some log_dispatch_leaf).
Proof.
intros Range;assert (op=160 \/ op=161 \/ op=162 \/ op=163 \/ op=164) by lia.
destruct H as [->|[->|[->|[->| ->]]]];eexists;vm_compute;reflexivity.
Qed.
End QcyF.

Module Q7o.
Import Base Classical.
Import words.
Import lemmas.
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
Import QvO.
Import Qef QafW QgM Qct.
Import QhS QYC Qpx QCa.
Import QcyF QFu QJ Qan.
Local Abbreviation log_body:=(function_body guestFn_op_log).
Theorem log_dispatch_frame {F}(s t:state 64 F) (op:N) r(P:state 64 F->Prop):
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
160<=op<=164 ->has_word s(strlit "op")(n2w op) ->mapped s ->
(forall en z out,reached dispatcher s log_body en ->state_frame en=state_frame s ->
has_word en(strlit "ntopics")(n2w(op-160)) ->evaluate(log_body,en)=(out,z) ->finish_or_error out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Frame Range Op M Body Run Flow;destruct(log_dispatch_routes op Range)as(cost & Route).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ Route Op (reached_root dispatcher s))as Leaf.
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Eq & _);rewrite Eq in Run.
set(args:=([panLang.Op asm.Sub [Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w op-n2w 160:word 64)%w).
assert(Tval:w2n topics=op-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by (change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w op:word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(ls:=(FEMPTY |+ (strlit "ntopics",ValWord topics)) : fmap mlstring(panSem.v 64)).
assert(Look:lookup_code guest_table(strlit "op_log")[ValWord topics]=Some(log_body,(ls,One))).
{ assert(Fn:FLOOKUP guest_table(strlit "op_log")=Some([(strlit "ntopics",One)],(log_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide (list.LIST_REL (fun vs : mlstring*shape => eq (snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true) by (apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "op_log")args)(panLang.Return(panLang.Const(n2w 0))),s)=(r,t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
rewrite A,(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in *.
assert(Inside:reached dispatcher s log_body en).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exists[ValWord topics];split;[exact A|split;[rewrite(proj1 M);exact Look|exact Tick]]]. }
assert(Nt:has_word en(strlit "ntopics")(n2w(op-160)))by(rewrite <-Tval,n2w_w2n;reflexivity).
destruct(evaluate(log_body,en))as[[o|]u]eqn:Inner.
2:{ injection Run as <- <-;contradiction. }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Logic.I)].
- injection Run as <- <-;eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Flow)].
Qed.
End Q7o.

Module Q4x.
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
Import QN QJ Qaf Qbo.
Open Scope N_scope.
Import QN QJ Qaf Qbo.
Open Scope N_scope.
Import Qcj QcO QlW.
Open Scope N_scope.
 
Import QeT.
 
Fixpoint evm_caught(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag))
| Dec _ _ _ b|While _ b=>evm_caught allow b
| DecCall _ _ f _ b=>allow f && evm_caught allow b
| Seq a b|If _ a b=>evm_caught allow a && evm_caught allow b
| Call c f _=>match c with Some(_,Some(label,(_,b)))=>(allow f ||bool_decide(label=evm_tag)) && evm_caught allow b | _=>allow f end
| _=>true end.
End Q4x.

Module Q1F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr7 QMo QKJ QB3 QGY QSB QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT QJ Qaf Qab QQ Qlp QeH Qah QaE QiL QY QaT ProtectedGlobal QIV Qqk QdM Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
 
Lemma reached_first_step {F} root(start:state 64 F) q u:reached root start q u ->
(q=root /\u=start) \/exists p1 s1,child_run root start p1 s1 /\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
Fixpoint exc_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
| Dec _ _ _ b=>exc_target mark b
| Seq a b=>if evm_caught evm_quiet_fn a then exc_target mark b else None
| _=>None end.










Definition switch_mark(p:prog 64):bool:=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ev")|_=>false end.
Definition switch_tail:=match exc_target switch_mark(function_body guestFn_finish_child)with Some(Seq _(Seq _ t))=>t|_=>panLang.Skip end.
Definition parent_load:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 8)]).
Definition switch_target:=Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))(Seq(Assign Global(strlit "cur_cont")parent_load)switch_tail).


Definition tail_names:=Eval vm_compute in call_closure 5000 [] (Qc8.callees switch_tail).




Local Opaque evaluate guest_table guestAst.
End Q1F.

Module QYy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU QSE Qgz.
Open Scope N_scope.


Import QaM.
 
Definition dst_ok key (d:option(varkind*varname)):bool:=match d with Some(Local,name)=>negb(bool_decide(key=name))|_=>true end.
Fixpoint framed_h key (p:prog 64):bool:=
match p with
| Assign Local name _=>negb(bool_decide(key=name))
| Dec _ _ _ b | DecCall _ _ _ _ b | While _ b=>framed_h key b
| Seq a b | If _ a b=>framed_h key a && framed_h key b
| Call (Some(d,None)) _ _=>dst_ok key d
| Call (Some(d,Some(_,(var,h)))) _ _=>dst_ok key d && negb(bool_decide(key=var)) && framed_h key h
| panLang.Return _ | Raise _ _ | panLang.Skip | Store _ _ | Assign Global _ _=>true
| _=>false end.
Lemma dst_kept {F} key d(s t:state 64 F) rv:dst_ok key d=true ->
FLOOKUP(locals(match d with Some(rk,rt)=>set_kvar rk rt rv(set_locals(locals s)t)|None=>set_locals(locals s)t end))key=FLOOKUP(locals s)key.
Proof.
intros D;destruct d as[[[] name]|];cbn[dst_ok]in D;cbn[set_kvar set_var set_locals set_global locals];try reflexivity.
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in D;discriminate D|reflexivity].
Qed.
Lemma framed_h_sound {F} key:forall p,framed_h key p=true ->@keeps_slot F key p.
Proof.
fix IH 1;intros p C.
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[framed_h]in C;try discriminate C;try solve[apply while_keeps_slot;exact(IH p C)].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
eapply(restored_slot key x st u);[exact(IH p C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct vk;[|reflexivity];cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in C;discriminate C|reflexivity].
- destruct(eval st ea)as[[[w]|xs|nm xs]|],(eval st eb);try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as <- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IH p1 A _ _ _ U ok).
+ rewrite(IH p2 B _ _ _ E ok);exact(IH p1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IH p1 A _ _ _ E ok)|exact(IH p2 B _ _ _ E ok)].
- destruct o as[[d h]|];[|discriminate C].
destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
assert(Dk:dst_ok key d=true)by(destruct h as[[eid'[evar hp]]|];[apply Bool.andb_true_iff in C as[C _];apply Bool.andb_true_iff in C as[C _];exact C|exact C]).
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(negb _);[injection E as <- <-;contradiction|].
destruct d as[[rk rt]|].
* destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-.
exact(dst_kept key(Some(rk,rt))st u v Dk).
* injection E as <- <-;exact(dst_kept key None st u v Dk).
+ destruct h as[[eid'[evar hp]]|];[|injection E as <- <-;contradiction].
apply Bool.andb_true_iff in C as[C Ch];apply Bool.andb_true_iff in C as[_ Cv].
destruct(bool_decide(m=eid'));[|injection E as <- <-;contradiction].
destruct(FLOOKUP(eshapes st)m);[|injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction].
rewrite(IH hp Ch _ _ _ E ok);cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Cv;discriminate Cv|reflexivity].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as <- <-.
eapply(restored_slot key x st u);[exact(IH p C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as <- <-;contradiction];destruct(_ && _)%bool;injection E as <- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;contradiction.
Qed.
End QYy.

Module QYz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr7 QMo QKJ QB3 QGY QSB QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT QJ Qaf Qab QQ Qlp QeH Qah QaE QiL QY QaT ProtectedGlobal QIV Qqk QdM Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
 
Import Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
 
Fixpoint decl_names(n:nat)(p:prog 64):list mlstring:=match n,p with S n',Dec k _ _ b=>k::decl_names n' b|_,_=>[] end.
Fixpoint unmarked_decls(mark:prog 64->bool)(n:nat)(p:prog 64):bool:=match n,p with
|O,_=>true |S n',Dec _ _ _ b=>negb(mark p) && unmarked_decls mark n' b |S _,_=>false end.


Lemma caller_path_dec {F} mark target(w s:state 64 F) k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v /\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.


Lemma hw_same {F}(s:state 64 F) k r:has_word(set_var k(ValWord r)s)k r.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Lemma lk_other {F}(s:state 64 F) k k2 v:bool_decide(k2=k)=false ->FLOOKUP(locals(set_var k2 v s))k=FLOOKUP(locals s)k.
Proof.
intros N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Definition parent_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 0)]).
Definition kind_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 16)]).
Example body_head:function_body guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One parent_read(Dec(strlit "kind")One kind_read(Ql8.drop_declarations 4(function_body guestFn_finish_child))))).
Proof. vm_compute;reflexivity. Qed.
Example body_rest:Ql8.drop_declarations 7(Ql8.drop_declarations 4(function_body guestFn_finish_child))=Seq creation_finish_prefix switch_target /\
unmarked_decls switch_mark 7(Ql8.drop_declarations 4(function_body guestFn_finish_child))=true /\
existsb(fun x=>bool_decide(x=strlit "parent"))(decl_names 7(Ql8.drop_declarations 4(function_body guestFn_finish_child)))=false /\
existsb(fun x=>bool_decide(x=strlit "rec"))(decl_names 7(Ql8.drop_declarations 4(function_body guestFn_finish_child)))=false /\
switch_mark(Seq creation_finish_prefix switch_target)=false /\switch_mark switch_target=true /\
framed_h(strlit "parent")creation_finish_prefix=true /\framed_h(strlit "rec")creation_finish_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.

 


Lemma caller_path_dec_shape {F} mark target(w s:state 64 F) k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma lk_same {F}(s:state 64 F) k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Definition create_branch:=match creation_finish_prefix with If _ a _=>a|q=>q end.
Example creation_shape:creation_finish_prefix=If(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))create_branch panLang.Skip /\
existsb(fun x=>bool_decide(x=strlit "kind"))(decl_names 7(Ql8.drop_declarations 4(function_body guestFn_finish_child)))=false /\
existsb(fun x=>bool_decide(x=strlit "child"))(decl_names 7(Ql8.drop_declarations 4(function_body guestFn_finish_child)))=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma skip_branch {F}(s mid:state 64 F) v:FLOOKUP(locals s)(strlit "kind")=Some v ->v<>ValWord(n2w 2) ->
evaluate(creation_finish_prefix,s)=(None,mid) ->mid=s.
Proof.
intros Lk Ne E;destruct creation_shape as(Sh & _ & _);rewrite Sh in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Lk in E.
destruct v as[[w]|xs|nm xs];cbn in E;try discriminate E.
destruct(bool_decide(w=n2w 2))eqn:Cw.
- exfalso;apply Ne;apply bool_decide_spec in Cw;now subst.
- assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Z in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;now injection E as <-.
Qed.
End QYz.

Module QH6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr7 QMo QKJ QB3 QGY QSB QJP QQf Qbt QbC Qa4 QaK QbM QU QN QT QJ Qaf Qab QQ Qlp QeH Qah QaE QiL QY QaT ProtectedGlobal QIV Qqk QdM Qan Qaw Qas Qb5 Qgc QkI QkS QbS Qbl Qad Qae QaD Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QKj Q4d Q3n QHw QaG Qfv QQm QYi QbE Q2S Q4e Q4f Qvx QI0 Qaj.
Import Qci QaL Qag Q4x QeT Qax Qah QcO Qc8 QjH QdM QSB QJ.
 
Import Qa7 QYz Qaa Q1F Ql8 QjD QaM QYy Qut.
Import lemmas.
 
 
Lemma lreach_first_step {F} root(start:state 64 F) q u:lreach root start q u ->
(q=root /\u=start) \/exists p1 s1,lchild root start p1 s1 /\lreach p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1 & s1 & S1 & R1)];right.
- exists q,u;split;[exact Step|apply lr0].
- exists p1,s1;split;[exact S1|exact(lrs _ _ _ _ _ _ R1 Step)].
Qed.
Lemma lreach_dec_step {F} k sh e b(s u:state 64 F) q:lreach(Dec k sh e b)s q u ->
u=s \/exists v,eval s e=Some v /\lreach b(set_var k v s)q u.
Proof.
intros R;destruct(lreach_first_step _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[now left|right].
inversion S1;subst;eauto.
Qed.
Lemma lreach_seq_step {F} a b(s u:state 64 F) q:lreach(Seq a b)s q u ->
u=s \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(lreach_first_step _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma lreach_assign_step {F} vk k e(s u:state 64 F) q:lreach(Assign vk k e)s q u ->u=s.
Proof. intros R;destruct(lreach_first_step _ _ _ _ R)as[[_ ->]|(p1 & s1 & S1 & R1)];[reflexivity|inversion S1]. Qed.
Section KeepsLexical.
Variable key:mlstring.
Variable allow:funname->bool.
Hypothesis closed:forallb(entry_ok key allow)(functions guestAst)=true.
Lemma lreach_keeps_key {F} p(s u:state 64 F) q:code s=guest_table ->keeps_key key allow p=true ->lreach p s q u ->
keeps_key key allow q=true /\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C K R;induction R as[|p' s' q u R IH L];[split;[exact K|reflexivity]|].
destruct IH as(Kp & Gs).
assert(Cs:code s'=guest_table)by exact(lreach_code _ _ _ _ C R).
destruct L;cbn[keeps_key]in Kp.
- split;[exact Kp|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka _];split;[exact Ka|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[exact Kb|].
match goal with E:evaluate(?a,?st)=(None,_) |- _=>rewrite(run_keeps_key key allow closed(a,st)Cs Ka _ _ E) end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[destruct(negb _);assumption|exact Gs].
- split;[exact Kp|exact Gs].
- split;[exact Kp|].
match goal with E:evaluate(?a,dec_clock ?st)=_ |- _=>rewrite(run_keeps_key key allow closed(a,dec_clock st)Cs Kp _ _ E) end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Kf Kd];apply Bool.andb_true_iff in Kd as[_ Kh].
split;[exact Kh|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_ |- _=>
pose proof(allowed_callee key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(run_keeps_key key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E) end.
- apply Bool.andb_true_iff in Kp as[Kf Kq];split;[exact Kq|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_ |- _=>
pose proof(allowed_callee key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(run_keeps_key key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E) end.
Qed.
End KeepsLexical.
Lemma lreach_decls {F} n:forall p(s u:state 64 F) q,unmarked_decls(fun _=>false)n p=true ->lreach p s q u ->
globals u=globals s \/exists sn,lreach(Ql8.drop_declarations n p)sn q u /\state_frame sn=state_frame s /\
forall k,existsb(fun x=>bool_decide(x=k))(decl_names n p)=false ->FLOOKUP(locals sn)k=FLOOKUP(locals s)k.
Proof.
induction n as[|n IH];intros p s u q U R.
- right;exists s;split;[exact R|split;[reflexivity|reflexivity]].
- destruct p;cbn in U;try discriminate U.
destruct(lreach_dec_step _ _ _ _ _ _ _ R)as[->|(v & Ev & R1)];[now left|].
destruct(IH p(set_var m v s)u q U R1)as[G|(sn & Rn & Fn & Ln)];[now left|right].
exists sn;split;[exact Rn|split;[exact Fn|]].
intros k N;cbn[decl_names existsb]in N;apply Bool.orb_false_iff in N as[N1 N2].
rewrite(Ln k N2);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N1;discriminate N1.
Qed.
Definition fin_names:=Eval vm_compute in call_closure 5000 [] (Qc8.callees(function_body guestFn_finish_child)).
Definition fin_allow f:=existsb(fun g=>bool_decide(g=f))fin_names.
Example finish_ev_checks:keeps_key(strlit "ev")fin_allow creation_finish_prefix=true /\keeps_key(strlit "ev")fin_allow switch_tail=true /\
forallb(entry_ok(strlit "ev")fin_allow)(functions guestAst)=true /\
unmarked_decls(fun _=>false)7(Ql8.drop_declarations 4(function_body guestFn_finish_child))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma global_other {F}(s:state 64 F) k k2 v:bool_decide(k2=k)=false ->FLOOKUP(globals(set_global k2 v s))k=FLOOKUP(globals s)k.
Proof.
intros N;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Lemma global_same {F}(s:state 64 F) k v:FLOOKUP(globals(set_global k v s))k=Some v.
Proof. cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem ev_lexical {F}(fin u:state 64 F) q child old parent:
code fin=guest_table ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
lreach(function_body guestFn_finish_child)fin q u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) \/FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent).
Proof.
intros Cf Ev Cur Par R.
destruct finish_ev_checks as(K1 & KT & Cl & Un).
destruct body_rest as(Rest & _ & Np & _ & _ & _ & Fpar & _).
rewrite body_head in R.
destruct(lreach_dec_step _ _ _ _ _ _ _ R)as[->|(v1 & E1 & R1)];[now left|].
assert(V1:v1=ValWord old).
{ cbn[eval]in E1;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v1)in E1;rewrite Cur in E1;now injection E1. }
subst v1.
destruct(lreach_dec_step _ _ _ _ _ _ _ R1)as[->|(v2 & E2 & R2)];[now left|].
destruct(lreach_dec_step _ _ _ _ _ _ _ R2)as[->|(v3 & E3 & R3)];[now left|].
set(s1:=set_var(strlit "rec")(ValWord old)fin)in *.
set(s2:=set_var(strlit "child")v2 s1)in *.
assert(H2:has_word s2(strlit "rec")old).
{ unfold has_word,s2;rewrite lk_other by(vm_compute;reflexivity);exact(hw_same fin _ old). }
pose proof(load_local s2 _ _ _ _ H2 E3)as V3.
rewrite(proj1 WORD_ADD_0(n2w 0)),(proj1 WORD_ADD_0 old)in V3.
change(v3=Val(memory fin old))in V3;rewrite Par in V3;subst v3.
destruct(lreach_dec_step _ _ _ _ _ _ _ R3)as[->|(v4 & E4 & R4)];[now left|].
set(s3:=set_var(strlit "parent")(ValWord parent)s2)in *.
set(s4:=set_var(strlit "kind")v4 s3)in *.
destruct(lreach_decls 7 _ s4 u q Un R4)as[G|(s11 & R11 & SF & L11)];[left;rewrite G;exact Ev|].
rewrite Rest in R11.
assert(Ev11:FLOOKUP(globals s11)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(state_frame s11))(strlit "ev")=Some(ValWord child));rewrite SF;exact Ev).
assert(C11:code s11=guest_table)by(change(code(state_frame s11)=guest_table);rewrite SF;exact Cf).
assert(Lp11:FLOOKUP(locals s11)(strlit "parent")=Some(ValWord parent)).
{ rewrite(L11 _ Np);unfold s4;rewrite lk_other by(vm_compute;reflexivity);exact(hw_same s2 _ parent). }
destruct(lreach_seq_step _ _ _ _ _ R11)as[->|[Ri|(mid & Emid & Rm)]];[now left| |].
{ left;rewrite(proj2(lreach_keeps_key _ _ Cl _ _ _ _ C11 K1 Ri));exact Ev11. }
assert(EvM:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))
by(rewrite(run_keeps_key _ _ Cl(creation_finish_prefix,s11)C11 K1 _ _ Emid);exact Ev11).
assert(CM:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emid)C11).
assert(LpM:FLOOKUP(locals mid)(strlit "parent")=Some(ValWord parent))
by(rewrite(framed_h_sound _ _ Fpar s11 mid None Emid Logic.I);exact Lp11).
unfold switch_target in Rm.
destruct(lreach_seq_step _ _ _ _ _ Rm)as[->|[Ra|(w1 & A1 & Rw)]];[now left|left;rewrite(lreach_assign_step _ _ _ _ _ _ Ra);exact EvM|].
rewrite evaluate_eqn in A1;cbn[evaluate_body eval]in A1;rewrite LpM in A1.
destruct(is_valid_value _ _ _ _)in A1;[injection A1 as <-|discriminate A1].
set(w:=set_global(strlit "ev")(ValWord parent)mid)in *.
assert(EvW:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by exact(global_same mid _ _).
destruct(lreach_seq_step _ _ _ _ _ Rw)as[->|[Rc|(w2 & A2 & Rt)]];[now right|right;rewrite(lreach_assign_step _ _ _ _ _ _ Rc);exact EvW|].
rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2.
destruct(eval w parent_load)as[val|];[|discriminate A2].
destruct(is_valid_value _ _ _ _)in A2;[injection A2 as <-|discriminate A2].
assert(Ew2:FLOOKUP(globals(set_global(strlit "cur_cont")val w))(strlit "ev")=Some(ValWord parent))
by(rewrite global_other by(vm_compute;reflexivity);exact EvW).
right;rewrite(proj2(lreach_keeps_key _ _ Cl _(set_global(strlit "cur_cont")val w)_ _ CM KT Rt));exact Ew2.
Qed.
Corollary finish_frame_lexical {F}(fin u:state 64 F) q child old parent:
code fin=guest_table ->active_child fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
frame_record child ->frame_record parent ->
lreach(function_body guestFn_finish_child)fin q u ->exists ev,active_child u ev /\frame_record ev.
Proof.
intros Cf Ev Cur Par Fc Fp R.
destruct(ev_lexical fin u q child old parent Cf Ev Cur Par R)as[E|E];[exists child|exists parent];split;assumption.
Qed.
End QH6.

Module QY9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qa7.
Import QbY Qax Qc8 QaV Qi9 Qnz Qid QaUH QFe QY QaC Qaj Qau QjZ QH6 Qps Qag QaG Qam QN.
Import QU Qaf QaK Qaq QZ QQ.
Import Parameters.
Open Scope N_scope.

 
Local Abbreviation root:=incorporate_success_call.
Definition target_mark(q:prog 64):bool:=match q with Seq(While _(Seq(Call _ f _)_))_=>bool_decide(f=strlit "log_append")|_=>false end.
Definition chain_mark(q:prog 64):bool:=List.existsb target_mark(subs q).
Definition chain_call(f:funname):bool:=bool_decide(f=strlit "incorporate_child_on_success").
Definition succ_closure:=Eval vm_compute in grow_preparation 20(source_callees root).
Definition ev_offset_ok(c:word 64):bool:=bool_decide(c=n2w 64) || bool_decide(c=n2w 72) || bool_decide(c=n2w 184) || bool_decide(c=n2w 192).
Definition safe_stmt(a:prog 64):bool:=match a with
|Store(Op asm.Add[Var Global k;Const c])(Op _ _)=>bool_decide(k=strlit "ev") && ev_offset_ok c
|Call(Some(None,None))f[Var Local x]=>bool_decide(f=strlit "incorporate_child_on_error") && bool_decide(x=strlit "child")
|If _(Assign Local k _)Skip=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition shape_ok(p:prog 64):bool:=match p with
|Seq a b=>if chain_mark b then safe_stmt a else true
|Dec k _ _ _=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition calls_success(q:prog 64):bool:=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example prefix_checks:
forallb(declaration_origin chain_mark chain_call)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent chain_mark chain_mark)(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent chain_mark chain_mark)(fun _=>true)root=true /\chain_mark root=false /\
forallb(fun q=>if chain_mark q then shape_ok q else true)(subs(function_body guestFn_incorporate_child_on_success))=true /\
forallb(fun g=>forallb(fun q=>negb(calls_success q))(subs(bodyof g)))succ_closure=true /\
forallb(fun g=>bool_decide(g=strlit "incorporate_child_on_success") || forallb(fun q=>negb(chain_mark q))(subs(bodyof g)))succ_closure=true /\
forallb(fun f=>existsb(fun g=>bool_decide(g=f))succ_closure)(callees root)=true /\
forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))succ_closure)(callees(bodyof g)))succ_closure=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table.
Definition prefix_good {F}(s0 x:state 64 F)parent child:=
(forall a,outside_refund parent a ->memory x a=memory s0 a) /\globals x=globals s0 /\
FLOOKUP(locals x)(strlit "child")=Some(ValWord child) /\code x=guest_table.

Lemma op_word {F}(s:state 64 F) op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;
match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[injection E as <-;eexists;reflexivity|discriminate E] end.
Qed.

Lemma store_keeps {F}(u x:state 64 F) e v:evaluate(Store e v,u)=(None,x) ->globals x=globals u /\locals x=locals u /\code x=code u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;injection E as <-;cbn;auto.
Qed.

Lemma offset_outside parent a c:ev_offset_ok c=true ->outside_refund parent a ->a<>(parent+c)%w.
Proof.
intros Ok Out;unfold ev_offset_ok in Ok.
repeat rewrite orb_true_iff in Ok;repeat rewrite bool_decide_spec in Ok.
destruct Ok as[[[->| ->]| ->]| ->];apply Out;cbn;tauto.
Qed.

Example on_error_decl:FLOOKUP guest_table(strlit "incorporate_child_on_error")=
Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_error,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma safe_step {F}(s0 u x:state 64 F) parent child a:
safe_stmt a=true ->prefix_good s0 u parent child ->separate_child parent child ->
FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->evaluate(a,u)=(None,x) ->prefix_good s0 x parent child.
Proof.
intros S(Mu & Gu & Cu & Ku)Sep Ev E.
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite Gu;exact Ev).
destruct a;cbn[safe_stmt]in S;try discriminate S;
repeat match type of S with context[match ?c with _=>_ end]=>destruct c;try discriminate S end.
-  
apply andb_true_iff in S as(Ek & Ok);apply bool_decide_spec in Ek;subst.
assert(A:eval u(Op asm.Add[Var Global(strlit "ev");Const w])=Some(ValWord(parent+w)%w)).
{ cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Evu;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(stored_value _ _ _ _ E)as(v & V);destruct(op_word _ _ _ _ V)as(wv & ->).
destruct(stored_word _ _ _ _ _ _ A V E)as(_ & _ & Fr).
destruct(store_keeps _ _ _ _ E)as(Gx & Lx & Cx).
split;[intros a Out;rewrite(Fr a(offset_outside parent a w Ok Out));exact(Mu a Out)|].
split;[rewrite Gx;exact Gu|split;[rewrite Lx;exact Cu|rewrite Cx;exact Ku]].
-  
revert E;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval u _)as[[[w]|vs|nm fs]|];try(intros E;discriminate E).
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end.
+ rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|-context[match eval u ?ex with _=>_ end]=>destruct(eval u ex)as[val|] end;[|intros E;discriminate E].
destruct(is_valid_value _ _ _ _);intros E;[injection E as <-|discriminate E].
split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
apply negb_true_iff in S;destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in S;discriminate S|exact Cu].
+ rewrite evaluate_eqn;cbn[evaluate_body];intros E;inversion E;subst;exact(conj Mu(conj Gu(conj Cu Ku))).
-  
apply andb_true_iff in S as(Ef & Ex);apply bool_decide_spec in Ef,Ex;subst.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & p & ls & rt & v & z & Args & Look & Run & _ & ->).
assert(Tick:clock u<>0).
{ intro Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Z in E;discriminate. }
assert(Enter:QJ.entry_call u(strlit "incorporate_child_on_error")[Var Local(strlit "child")]p ls rt)by(exists vs;auto).
destruct(checked_scalar_call_argument u _ _ p ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))Ku Enter on_error_decl eq_refl eq_refl)
as(wc & -> & Ec & Hc).
cbn[eval lookup_kvar]in Ec;rewrite Cu in Ec;injection Ec as <-.
destruct(child_return_cells(set_locals ls(dec_clock u))z parent child v Evu Hc Sep Run)as(Gz & _ & Fz).
split;[|split;[exact(eq_trans Gz Gu)|split;[exact Cu|]]].
+ intros a Out;change(memory z a=memory s0 a);rewrite Fz;[exact(Mu a Out)|].
intros i Ii;apply Out;cbn in Ii|-*;tauto.
+ change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Ku.
Qed.

Lemma mem_existsb(l:list funname)f:existsb(fun g=>bool_decide(g=f))l=true ->In f l.
Proof. intros E;apply existsb_exists in E as(g & I & B);apply bool_decide_spec in B;subst;exact I. Qed.
Example success_decl:FLOOKUP guest_table(strlit "incorporate_child_on_success")=
Some([(strlit "child",One)],(function_body guestFn_incorporate_child_on_success,One)).
Proof. vm_compute;reflexivity. Qed.
Example success_bodyof:bodyof(strlit "incorporate_child_on_success")=function_body guestFn_incorporate_child_on_success.
Proof. vm_compute;reflexivity. Qed.

Theorem success_prefix_good {F}(s0 x:state 64 F) parent child q:
code s0=guest_table ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
has_word s0(strlit "child")child ->separate_child parent child ->
reached root s0 q x ->chain_mark q=true ->prefix_good s0 x parent child.
Proof.
intros C Ev Ch Sep R.
destruct prefix_checks as(Decl & Parents & RootSafe & RootOff & Shapes & NoCall & OnlySucc & Croot & Cclosed).
assert(CrootP:forall f,In f(callees root) ->In f succ_closure)
by(intros f I;exact(mem_existsb _ _((proj1(forallb_forall _ _)Croot)f I))).
assert(CclosedP:forall g f,In g succ_closure ->In f(callees(bodyof g)) ->In f succ_closure)
by(intros g f Ig If;exact(mem_existsb _ _((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)Cclosed)g Ig))f If))).
assert(Where:forall p u,reached root s0 p u ->(p=root /\u=s0) \/exists g,In g succ_closure /\In p(subs(bodyof g))).
{ intros p u At;destruct(reached_closure root s0 succ_closure C CrootP CclosedP p u At)as[L|G];[left|right;exact G].
destruct(lreach_first_step _ _ _ _ L)as[(-> & ->)|(p1 & u1 & S1 & _)];[split;reflexivity|inversion S1]. }
assert(Loc:forall p u,reached root s0 p u ->chain_mark p=true ->shape_ok p=true).
{ intros p u At Mp;destruct(Where p u At)as[(-> & _)|(g & Ig & Ip)];[rewrite RootOff in Mp;discriminate Mp|].
pose proof((proj1(forallb_forall _ _)OnlySucc)g Ig)as Og;apply orb_true_iff in Og as[Eg|Ng].
- apply bool_decide_spec in Eg;subst g;rewrite success_bodyof in Ip.
pose proof((proj1(forallb_forall _ _)Shapes)p Ip)as Sh;cbv beta in Sh;rewrite Mp in Sh;exact Sh.
- pose proof((proj1(forallb_forall _ _)Ng)p Ip)as Np;cbv beta in Np;rewrite Mp in Np;discriminate Np. }
induction R as[|p u q x At IH Edge].
- intro M;rewrite RootOff in M;discriminate M.
- intro Mq.
pose proof(excluded_reach _ _ Parents root s0 p u C RootSafe At)as Safe.
assert(Parent:immediate_mark chain_mark p=true ->chain_mark p=true).
{ intro K;unfold disallowed_parent in Safe;rewrite K in Safe;destruct(chain_mark p);[reflexivity|discriminate Safe]. }
pose proof(path_code _ _ C _ _ At)as Cu.
destruct Edge.
+  
match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true)by(apply Parent;cbn[immediate_mark];exact Mq) end.
pose proof(Loc _ _ At Mp)as Sh;cbn[shape_ok]in Sh;apply negb_true_iff in Sh.
destruct(IH Mp)as(Mu & Gu & Cu' & Ku);split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in Sh;discriminate Sh|exact Cu'].
+  
apply IH;apply Parent;cbn[immediate_mark];rewrite Mq;reflexivity.
+  
match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true)by(apply Parent;cbn[immediate_mark];rewrite Mq;apply orb_true_r) end.
pose proof(Loc _ _ At Mp)as Sh;cbn[shape_ok]in Sh;rewrite Mq in Sh.
match goal with E:evaluate(?a,_)=(None,_)|-_=>exact(safe_step s0 _ _ parent child a Sh(IH Mp)Sep Ev E) end.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true) end.
{ apply Parent;cbn[immediate_mark];destruct(negb _) in Mq;rewrite Mq;[reflexivity|apply orb_true_r]. }
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:chain_call f=true)by(eapply(marked_call_origin chain_mark);[exact Decl|exact Cu|exact E|exact Mq]);rename E into H end.
apply bool_decide_spec in Af;subst.
destruct(Where _ _ At)as[(Er & ->)|(g & Ig & Ip)].
* injection Er;intros;subst.
destruct(checked_scalar_call_argument s0 _ _ body ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))C H success_decl eq_refl eq_refl)
as(wc & -> & Ec & Hc).
cbn[eval lookup_kvar]in Ec;rewrite Ch in Ec;injection Ec as <-.
split;[intros a _;reflexivity|split;[reflexivity|split;[exact Hc|exact C]]].
* exfalso;pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[calls_success]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:chain_call f=true)by(eapply(marked_call_origin chain_mark);[exact Decl|exact Cu|exact E|exact Mq]) end.
apply bool_decide_spec in Af;subst.
exfalso;destruct(Where _ _ At)as[(Er & _)|(g & Ig & Ip)];[discriminate Er|].
pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[calls_success]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true)by(apply Parent;cbn[immediate_mark];rewrite Mq;reflexivity) end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;pose proof(Loc _ _ At Mq)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true)by(apply Parent;cbn[immediate_mark];exact Mq) end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:chain_mark P=true)by(apply Parent;cbn[immediate_mark];exact Mq) end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
Qed.

 
Theorem prefix_outside_refund {F}(s0 entry:state 64 F) parent child:
code s0=guest_table ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
has_word s0(strlit "child")child ->separate_child parent child ->
reached incorporate_success_call s0(Seq log_while log_loop_tail)entry ->
forall a,outside_refund parent a ->memory entry a=memory s0 a.
Proof.
intros C Ev Ch Sep R.
assert(M:chain_mark(Seq log_while log_loop_tail)=true)by(vm_compute;reflexivity).
exact(proj1(success_prefix_good s0 entry parent child _ C Ev Ch Sep R M)).
Qed.

 
Lemma separate_below parent child:w2n child+280<=w2n parent ->frame_record parent ->separate_child parent child.
Proof.
intros Le(_ & Hi & _) i j Ii Ij E;apply(f_equal w2n)in E.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Bi:i<=184)by(cbn in Ii;intuition subst;lia).
assert(Bj:j<=184)by(cbn in Ij;intuition subst;lia).
unfold scratchEnd in Hi;rewrite !frame_slot_offset in E by lia;lia.
Qed.

Theorem refund_obligation2 {F}(u:state 64 F) parent child:
mapped u ->active_child u parent ->has_word u(strlit "child")child ->w2n child+280<=w2n parent ->frame_record parent ->
forall entry,reached incorporate_success_call u(Seq log_while log_loop_tail)entry ->
forall a,outside_refund parent a ->memory entry a=memory u a.
Proof.
intros M Ev Ch Le Fr entry R.
exact(prefix_outside_refund u entry parent child(proj1 M)Ev Ch(separate_below parent child Le Fr)R).
Qed.
End QY9.

Module Q6x.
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
Import Q69 Qac.
Import Qp6 Qab2 Qqj.
Import QadG.

 
Theorem returning_generic_launch_message_sp {F}(s t:state 64 F) ev rec tail empty:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
state_frame t=state_frame last /\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a /\ forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(quiet_generic_arguments s ->quiet_transfer site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(generic_message_binding s t ev empty C Ev Empty Run)as(v & last & Here & Bind & Outer & Slots & G & Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qte.child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & p & ls & rt & rv & endc & final & Args & Look & Body & Rest & BindingExit).
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body) as Shape.
destruct(rv) as[[m]| |];try discriminate Shape.
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body) as Launch.
assert(Cv:code v=guest_table) by(rewrite(reached_code _ _ _ _ Here);exact C).

destruct(Av)as(fp & sp & Fp & Sp & Order & Below).
destruct Geo as((Floor & Fit & Al) & Gap & _);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(child_entry_arguments(dec_clock v) vs p ls rt Fn)as(-> & gas & bank & Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(child_message_inherits_access (set_locals ls(dec_clock v)) endc ev fp sp gas bank (ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)as(m' & [= <-] & Valid & Low & High & A & B).
destruct(child_message_globals (set_locals ls(dec_clock v)) endc fp sp (ValWord m) Cv Sp Fp Order Body)as(m' & [= <-] & _ & _ & Globals).
assert(Old:forall off,off=168 \/off=176 ->gas_cell v ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply Frame;intros i In Eq;apply Qa8.offset_equal in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(constructed_child_message_footprint (set_locals ls(dec_clock v)) endc fp sp gas bank (ValWord m)
Cv Sp Fp Order Typed Body)as(region & Above & End & Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(reached_domain _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite <-G;exact Sp|split;[rewrite <-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite <-G;exact Globals|]]].
split;[exact(eq_trans A (Old 168 (or_introl eq_refl)))|split;[exact(eq_trans B (Old 176 (or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(quiet_transfer endc m);eapply constructed_generic_quiet;[exact Cv|exact(quiet_arguments_at_binding s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a [LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite frame_slot_offset in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.

Import QpQ Qih Qpg QwD Qxq QsK QAk Qad Qae QZ Qaq Qhf QZ1 Ql7 Qqk Qay Qbs Qqo QLC QcQ.
 
Lemma parent_cells_low {F}(s:state 64 F) ev rec hp a:
pair_packet s ev rec ->frame_record ev ->heap_ptr_at s hp ->owned_packet_cell s ev a ->
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev.
Proof.
intros(tab & keys & nodes & ord & c & size & stride & P136 & R & Order & Own & Rb & Lh) Fr Hp A.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h & Hh & Hl).
unfold heap_ptr_at in Hh,Hp;rewrite Hp in Hh;injection Hh as <-;change(w2n heap_limit)with scratchStart in Hl.
destruct A as[(t' & T' & D)|(l' & L' & i & I & ->)].
- rewrite P136 in T';injection T' as <-.
destruct D as[->|[->|B]];[left;reflexivity|right;left;reflexivity|right;right].
destruct(deletion_log_band s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[lia|].
destruct(deletion_cell_floor s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- destruct Own as(l & data & count & cp & L88 & _ & Sl & Lp & _).
rewrite L88 in L';injection L' as <-.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply frame_slot_offset;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Theorem begin_generic_reserved {F}(s t:state 64 F) ev rec tail empty root stack bs tx msg fence first:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->separated_records ev rec tail ->guest_arenas s ->nested_frames root stack((ev,rec)::tail) ->
reserved_packets s bs tx msg fence first((ev,rec)::tail) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached begin_generic s launch_tail site /\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
has_word site(strlit "cm")m /\memaddrs s m /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals site=globals s |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell site m 152=gas_cell s ev 168 /\gas_cell site m 160=gas_cell s ev 176 /\
state_frame t=state_frame last /\(quiet_generic_arguments s ->quiet_transfer site m) /\
reserved_packets site bs tx msg fence first((ev,rec)::tail).
Proof.
intros C Ev Empty Arena Geo Ga N(Cs & Full) Run.
destruct(returning_generic_launch_message_sp s t ev rec tail empty C Ev Empty Arena Geo Run)
as(site & last & m & fp & sp & Reach & Rest & Cm & Valid & Sp & Fp & B1 & B2 & G & A1 & A2 & St & Keep & Q).
exists site,last,m,fp,sp;repeat(split;[assumption|]).
destruct Ga as(hp & fp' & sp' & (Hpg & Fpg & Spg) & (HpLo & HpHi & FpLo & FS & SpHi & _)).
rewrite Fp in Fpg;injection Fpg as <-;rewrite Sp in Spg;injection Spg as <-.
destruct Arena as(fp2 & sp2 & Fp2 & Sp2 & Ord2);rewrite Fp in Fp2;injection Fp2 as <-;rewrite Sp in Sp2;injection Sp2 as <-.
assert(Hp:heap_ptr_at s hp)by exact Hpg.
pose proof(proj1(proj2 Geo))as GapG.
assert(Kc:forall p r,List.In(p,r)((ev,rec)::tail) ->forall a,owned_packet_cell s p a ->memory site a=memory s a).
{ intros p r I a A;apply Keep.
destruct(pair_cells_above s p r hp(full_pair s p r(Full p r I))Hp
ltac:(destruct I as[E|I];[injection E as <- <-;exact((proj1 Geo))|exact(proj2(nested_records_above _ _ _ _ _ N p r I))])a A)as[Lo|Hi];
[left;lia|right;split;[|]].
- destruct I as[E|I];[injection E as E1 E2;subst p r;lia|pose proof(proj1(nested_records_above _ _ _ _ _ N p r I));lia].
- intros off In E;subst a.
pose proof((proj1 Geo))as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia).
destruct I as[E|I].
+ injection E as <- <-.
destruct(parent_cells_low s ev rec hp _(full_pair s ev rec(Full ev rec(or_introl eq_refl)))((proj1 Geo))Hp A)as[E|[E|E]];
try(apply(f_equal(@w2n 64))in E;rewrite Off,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia));
cbn in In;rewrite ?Off in E;intuition lia.
+ pose proof(proj1(nested_records_above _ _ _ _ _ N p r I));rewrite Off in Hi;cbn in In;intuition lia. }
split.
- apply(reserved_chain_frame s site bs tx msg fence first _ Cs Full(reached_domain _ _ _ _ Reach)(reached_byte_order _ _ _ _ Reach));[| |exact Kc].
+ intros k In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst k;cbn in In;intuition discriminate|reflexivity].
+ intros a A;apply Keep;left;lia.
- intros p r I;apply(full_packet_frame s site p r(Full p r I));[exact(reached_domain _ _ _ _ Reach)| |exact(Kc p r I)].
intros low(h & H & L);exists h;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact(conj H L)].
Qed.
End Q6x.

Module QbsO.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Import QmE.

Import QhI QhV.
Import QcLU QJ Qaa.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj.
Import QaI Qa8.
Import QhC.
Import QmE.

Import QhI.
Import QY.
Import Qc7 QbD QhV QaC.
Import QbK5 QJ Qaa.
Import QbK6 QFe.

 
Theorem repayment_execution_cut_g {F} tail (s t:state 64 F) ev reg reservoir spill ret :
FLOOKUP (globals s) (strlit "ev")=Some(ValWord ev) ->
eval s (frame_slot 64)=Some(ValWord reg) ->
eval s (frame_slot 72)=Some(ValWord reservoir) -> eval s (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_region tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t /\
globals last=globals t /\memaddrs last=memaddrs t /\be last=be t /\ code u=code t /\
memory u (ev+n2w 64)%w=panSem.Word regular' /\
memory u (ev+n2w 72)%w=panSem.Word reservoir' /\
memory u (ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min (w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir /\
w2n regular'+w2n spill'<=w2n reg+w2n spill /\reached(repay_region tail)s tail u /\
(forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (x & last & Init & Body & ->).
change (eval s (frame_slot 72)=Some x) in Init;rewrite B in Init;injection Init as <-.
set (entry:=set_var repay_key (ValWord reservoir) s) in *.
assert (Rep:has_word entry repay_key reservoir) by
(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (Cond:eval entry (Cmp Lower (frame_slot 192) repay_value)=
Some(ValWord(if w2n spill <? w2n reservoir then n2w 1 else n2w 0))).
{ assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S.
cbn [eval];rewrite Sp;change (eval entry repay_value) with (FLOOKUP (locals entry) repay_key);rewrite Rep.
cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If (Cmp Lower (frame_slot 192) repay_value) (Assign Local repay_key (frame_slot 192)) panLang.Skip).
assert(At:reached(repay_region tail)s (Seq test (repay_stores tail)) entry) by(eapply reached_child;[apply reached_root|apply dec_run with (val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite Cond in Body.
match goal with |- ?conclusion=>assert (Post:forall (st:state 64 F) v,
FLOOKUP (globals st) (strlit "ev")=Some(ValWord ev) ->
has_word st repay_key v -> w2n v=N.min (w2n reservoir) (w2n spill) ->
eval st (frame_slot 64)=Some(ValWord reg) -> eval st (frame_slot 72)=Some(ValWord reservoir) ->
eval st (frame_slot 192)=Some(ValWord spill) ->
evaluate(repay_stores tail,st)=(Some(panSem.Return ret),last) -> evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion) end.
{ intros st v G K Min R' B' S' E Test Same.
destruct (repay_stores_cut _ _ _ _ _ _ _ _ _ G K R' B' S' E) as (u & Tail & C & D & Z & Cut & Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(repay_region tail)s tail u) by(eapply reached_trans;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i [64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a) by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(word_add_no_gain reg v).
all:try rewrite !word_sub_w2n by (apply WORD_LS;lia);lia. }
destruct (w2n spill <? w2n reservoir) eqn:L in Body.
- apply N.ltb_lt in L;change (negb (bool_decide(n2w 1=n2w 0:>word 64))) with true in Body;cbn iota in Body.
rewrite (evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Sp:eval entry (frame_slot 192)=Some(ValWord spill)) by exact S;rewrite Sp in Body.
destruct (is_valid_value _ _ _ _) eqn:Valid in Body;[|discriminate Body].
eapply (Post (set_var repay_key (ValWord spill) entry) spill);try eassumption;try lia.
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _) L).
change(evaluate(Assign Local repay_key (frame_slot 192),entry)=(None,set_var repay_key (ValWord spill) entry));rewrite evaluate_eqn;cbn [evaluate_body];rewrite Sp,Valid;reflexivity.
+ reflexivity.
- apply N.ltb_ge in L;change (negb (bool_decide(n2w 0=n2w 0:>word 64))) with false in Body;cbn iota in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;eapply (Post entry reservoir);try eassumption;try lia.
+ unfold test;rewrite evaluate_eqn;cbn [evaluate_body];rewrite Cond;rewrite (proj2(N.ltb_ge _ _) L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+ reflexivity.
Qed.

Theorem success_merge_cut_g {F} (s t:state 64 F) parent child ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->separate_child parent child ->
(forall i,List.In i merge_offsets ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i [64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(after_repayment,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\
globals t=globals last /\memaddrs t=memaddrs last /\be t=be last /\code u=guest_table /\
spendable u parent<=spendable s parent+spendable s child /\
reached(function_body guestFn_incorporate_child_on_success)s after_repayment u /\
(forall a,outside_refund parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Code) as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run) as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent)) by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge) as(Gl & Merged & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent)) by(rewrite Gmid,Gl;exact G).
assert(KidMid:has_word mid(strlit "child")child) by(unfold has_word;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto)) as(pr & cr & P & Ch & Reg);destruct(Merged 72 ltac:(cbn;auto)) as(pb & cb & _ & _ & Bank).
destruct(return_after_store _ _ _ _ _ _ Tail) as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent KidMid Add) as(ps & cs & PS & CS & Debt & Other).
destruct(store_keeps_bindings _ _ _ _ Add) as(_ & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent)) by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s) by(rewrite <-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(repayment_execution_cut_g after_repayment w t parent (pr+cr)%w (pb+cb)%w (ps+cs)%w ret Ew)
as(u & last & rr & rb & rs & R & Mem & Gm & Dm & Bm & Cu & Rr & _ & Rs & _ & _ & Credit & Reach & Prefix).
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold gas_cell;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(frame_slot_read _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold gas_cell in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[symmetry;exact Gm|split;[symmetry;exact Dm|split;[symmetry;exact Bm|split;[congruence|]]]]]].
split;[|split].
+ unfold spendable,cell_nat,gas_cell;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(word_add_no_gain pr cr);pose proof(word_add_no_gain ps cs);lia.
+ rewrite success_merge_site;eapply reached_trans;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+ intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
* apply Dist;cbn;auto.
* intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QbsO.

Module Qa9E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qdu Qbw QaJ Qb9 Qeb Qad Qae Qac QaD QU Qam Qei QZ QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QcH Qe9 Qft Qe8 Qgi QhE Quq QcU.
Import QcV Qcg Qfd Qcs QaC Qm2 QmH Qi8 QcF QeQ.
Import lemmas.
Import Qbx QaA QeY Qat Qqc Qi8.
Import panLang.
Import Qj3 Qei QbI Qah QqC.
Import Parameters.
Import alignment.
Import Qfi Qa0 Qhp Qb7 Qtn QcZ QaS.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QdO Qam Qe8.
Import Qba Qao QPQ QER Qbl Qag Qaf Qab QcS QqR Qcz Qbp QfB.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import QFS Qi1 Qa9.
Import QYu QJr.
Import Qxb Qql.
Import QTH.
Import QfF Qfy QXb QbN Qaz.
Import QvX Qbd.
Import Qcq Qsp Q2y.
Import Qg2 QJy Qg0 Qcg.
Import Qar Qbe Quz.
Import QaX Qpt Qb2 Qaw.
Import QRD QX7.
Import Qsl.
Import Qh6 Qke QJd Qto Qd4.
Import Qgn.
Import QD4.
Import Qhn QkB Qa2 QbU.
Import QhL QQb.
Import QaH QjA Qi5 Q21 QbE.
Import Qa35 QaAD.
Import QaTz Qef Qbh QeH.
Import Qbk Qmg QaK.
Import QaG Qam.
Import Qb8 Qa3 Qia QaPN Qacx QuG Qgh Qc5 Qvx QnI.
Import Qct Qaq QKc QbL.
Import QwC Qads Q0i QaQ QaN QaF Qdh QbcY Qah QaW.
Theorem owned_access_rollback {F}(s t:state 64 F)bs tx msg fence first owns child floor account storage rv k:
mapped s ->has_word s(strlit "child")child ->frame_record child ->
child_access_rows s floor child account storage ->child_message_links s child msg ->
runtime_tables_owning s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(function_body guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps(function_body guestFn_rollback_child_access)s=Some k ->
k<=paired_access_quote(memory s)child /\runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
writes_within(fun a=>instance_cell account a \/instance_cell storage a)(memory s)(memory t) /\
exists hp old fresh,owned_rollback_layout s bs tx msg fence first hp old fresh [account;storage] owns /\
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros M Ch (Low & Roof & _) Access Links (hp & old & fresh & warm & L) Bs Tx Msg Run Work.
pose proof L as(H & Al & Hi & BL & TL & MF & Fst & Limit & BG & TG & B & T & Warm & Gr & ND & Bounds).
destruct(rollback_warm_members s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & S & A20 & S52 & _ & _ & Sep & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(priced_paired_rollback_writes s t child hp account storage rv k M Ch ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia) A S A20 S52 AR SR Sep Run Work)as(Price & AT & ST & Write).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(full_globals_sound key _ (preserves_key_sound key 12) _ _ s t _ (proj1 M) Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(rollback_owned_layout s t bs tx msg fence first hp old fresh account storage owns L Bs Tx Msg Keys Dom Byte Write AT ST)as(Post & Cold).
split;[exact Price|split;[exists hp,old,fresh,[account;storage];exact Post|]].
split;[|split;[exact Write|exists hp,old,fresh;auto]].
refine(proj2(rollback_group_frame s t hp owns _ account storage Gr ND _ _ Dom Byte Write AT ST));
apply in_or_app;right;cbn;auto.
Qed.
End Qa9E.

Module QFz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdf QaB QT QN QU Qaj Qdk Qaq Qac QaU Qat Qhv Qfv QaM.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import alignment.

Import Qc6.
Import QTR QUx QhP Qba.
Import Qad Q4Z Qae QgE Qi6 QUs Qfo Qa9 QaC QaI Qaj QU Qau Qaq QcS Qhl QaD Qam QY Qs6 Qa8 QZ Qkw QaU QaB QN QT Qvc Qlu QQ Q2s QfT QdA.
Import Parameters SourceSemantics.
Import Qkb Qjp Q5c QjT QcV QaZ Q5S.

Import Q3S QF3 Q4G Q3e QIq QTt QTK Q3W QpD QqY Q5j Qrs Qba QEC QcV QQ Qdt Q4Y Q1t QFn QB4 QrN QGG Qac Q5J QIS QkN QpI Q5k.
Import QQj QNb QjE QaP QUr Qcg Qs6 QUs Qsy QiN QGV Qab QCv QsK QDi.
Import SourceAllocation.
Import Que Q3w.
Import Q3x.
Import QWa QQj.
Import Qi0 QpQ QcQ Qam Qg4 Qs6.
Import QiN QGV QNm QAk QbE.
Import QGD Qhf QZx Ql7 Qih.
Open Scope N_scope.

Import Qac Qqy.






 



Import Qad3 Q4v Q1V Qdh QHq QLT Qt6 QaH QaK Qnz QaUH Qi9.
 



Import QF5 QaG QwD Qxq QpQ QcQ QsK Qad Qae QZ Qaq QY.
 



Import Qatw QbW Qa5v QaBy QbMm Qah QG Qaa Qab.







 






 



Import QFe Qqk.
 



Import Qaj QbK QmE.
 



 



 
Lemma reserved_chain_mg {F}(s t:state 64 F) bs tx msg fence first frames:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
reserved_chain s bs tx msg fence first frames ->reserved_chain t bs tx msg fence first frames.
Proof.
intros Mem G Dom Be(owns & Rt & Res);exists owns;split.
- apply(runtime_tables_heap_frame s t bs tx msg fence first owns Rt Dom Be);[intros k _;rewrite G;reflexivity|intros a _;rewrite Mem;reflexivity].
- intros p r I b len Seg;apply(Res p r I b len).
destruct Seg as(tab & keys & nodes & ord & cap & T136 & K & N & O & C & Small & Heap & Eb & L).
unfold gas_cell in *;rewrite Mem in T136,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold gas_cell;auto 10.
Qed.

Import extra.
Import alist.
Import QpE QaOQ QaN QaF QiN QGV QmE Q5l QbE Qxq.





 



 



Import QaU QV4 QhI Qau QaA.
 
Lemma decl_full {F} root(start:state 64 F) key sh e q(s t:state 64 F) v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\
memory t=memory u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u.
Proof.
intros At E;destruct(decl_return_reached_mem _ _ _ _ _ _ _ _ _ At E)as(x' & u' & X' & A' & B' & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(x & u & X & B & ->).
rewrite X in X';injection X' as <-;rewrite B in B';injection B' as <-.
exists x,u;repeat split;assumption.
Qed.

Import QRe QcM QaUH Qdh Qcm QLC Qag QZ1.
 



Import QY9 Q6x Q1V Q4v Qbs Qqo Qpg.



 



Import QbsO Qa4e QY Qux Qnz Qbz.
 



Import Qa9E QQQ QQk QAJ QnI Qb2 Qc5 Qp9 Qmg QKc Qaw Qbf Ql8 QLN Qcq Qgh.
 



Import Qwu.
 
End QFz.

Module Qafy.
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
Import Qag QU QQ QY QhI Qc7 Qbz Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qac Qaa Qlm.
Theorem rejected_call_before_message {F}(s t:state 64 F) ev empty flag:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,reached begin_generic s reject_branch u /\
evaluate(reject_branch,u)=(Some(panSem.Return flag),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit clear_at_call eq_refl) Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body) as(v & last & V & Tail & End2).
destruct(Qhj.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(launch_returns_one _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(depth_test_returns_zero _ _ _ Guard)|].
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
exists u,last;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qafy.

Module QRx.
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
Import Qmg QtC.
Definition refund_frame_fields:list N:=[64;72;144;152;192;216].
Lemma indexed_refund_fields {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Gl Dom Byte Keep ((V & C & B & Stack) & Ix).
assert(Cells:forall j,List.In j [8;16;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr Low;apply Keep;intros i I;apply scratch_frame_slot_disjoint;try exact Fr;cbn[refund_frame_fields List.In]in I;intuition lia.
Qed.
End QRx.

Module QbW4.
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
Import Qmg QtC.
Import QaC QRx.
Lemma indexed_refund_store {F}(s t:state 64 F)ev rec a e bs pl rows n bo arr tx log builder msg fence first:
slot_write refund_frame_fields a e=true ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(panLang.Store a e,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev dst v Safe (proj1(proj1 Live)) A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(indexed_refund_fields s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr (proj2(store_keeps_bindings _ _ _ _ Run)) D B);[|exact Live].
intros addr Away;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
End QbW4.

Module QbW5.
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
Import Qmg QtC.
Import Qbz QRx QAJ QnI Q7R QdR Qca Qah ProtectedGlobal QhK.
Lemma indexed_optional_refund {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(refund_if_charged,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _ (preserves_key_sound k 3) (refund_if_charged) ltac:(vm_compute;reflexivity) s t None (proj1 M) Run). }
apply(indexed_refund_fields s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (panLang.Const(n2w 183600)) (n2w 183600) _ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _ (n2w 183600) out (proj1 M) Ev eq_refl Dom (load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192) Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[refund_frame_fields List.In];auto 8.
Qed.
End QbW5.

Module Qaby.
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
Definition reject_push_tail:=match snd(fst depth_parts) with Seq _ tail=>tail|_=>panLang.Skip end.
Example reject_refund_shape:reject_branch=Seq(refund_slot 64 "gas")(Seq(refund_slot 72 "reservoir")(Seq refund_if_charged reject_push_tail)).
Proof. reflexivity. Qed.
Example reject_push_effect:checked_effects(effect_function stack_effect 2)reject_push_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma indexed_reject_branch {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(returning_sequence (refund_slot 64 "gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence (refund_slot 72 "reservoir") _ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(indexed_refund_store s u ev rec (gas_addr(strlit "ev")64)(Op Add [gas_load(strlit "ev")64;Var Local(strlit "gas")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(indexed_refund_store u v ev rec (gas_addr(strlit "ev")72)(Op Add [gas_load(strlit "ev")72;Var Local(strlit "reservoir")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(indexed_optional_refund v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(indexed_stack_phrase_flow reject_push_tail w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Iw Push Logic.I).
Qed.
End Qaby.

Module QahF.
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
Import Qafy Qaby Qbg Qlm.
Theorem rejected_generic_indexes {F}(s t:state 64 F)ev rec flag bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(rejected_call_before_message s t ev empty flag (proj1 M) Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_refund_fields s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
exact(indexed_stack_transfer last t ev rec bs pl rows n bo arr tx log builder msg fence first End (indexed_reject_branch u last ev rec flag bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch)).
Qed.
End QahF.

Module Q9Y.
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
Import Qmg QtC.
Import QaC Qbz QRx QAJ QnI Q7R QdR Qca Qah ProtectedGlobal QhK.
 
Import Qnc Qyo QgD.
Lemma buffered_refund_fields {F}(s t:state 64 F)ev rec:
frame_record ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i refund_frame_fields ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
buffered_stack s ev rec ->buffered_stack t ev rec.
Proof.
intros Fr Gl Dom Byte Keep ((V & C & B & Stack) & Ix).
assert(Cells:forall j,List.In j [8;16;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;cbn[refund_frame_fields List.In]in *;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(buffer_fields_transfer s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold gas_cell;apply Keep;intros i I Eq;apply offset_equal in Eq;
cbn[refund_frame_fields List.In]in I;unfold buffer_offset in J;change(dimword 64)with 18446744073709551616 in *;intuition lia.
Qed.
Lemma buffered_refund_store {F}(s t:state 64 F)ev rec a e:
slot_write refund_frame_fields a e=true ->frame_record ev ->buffered_stack s ev rec ->
evaluate(panLang.Store a e,s)=(None,t) ->buffered_stack t ev rec.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ s ev dst v Safe (proj1(proj1 Live)) A V)as(i & scalar & In & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(buffered_refund_fields s t ev rec Fr (proj2(store_keeps_bindings _ _ _ _ Run)) D B);[|exact Live].
intros addr Away;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
Lemma buffered_optional_refund {F}(s t:state 64 F)ev rec:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(refund_if_charged,s)=(None,t) ->
buffered_stack t ev rec.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(full_globals_sound k _ (preserves_key_sound k 3) (refund_if_charged) ltac:(vm_compute;reflexivity) s t None (proj1 M) Run). }
apply(buffered_refund_fields s t ev rec Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _ (panLang.Const(n2w 183600)) (n2w 183600) _ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _ (n2w 183600) out (proj1 M) Ev eq_refl Dom (load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192) Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[refund_frame_fields List.In];auto 8.
Qed.
End Q9Y.

Module Q8o.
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
Import Q9Y Qaby Qafy Qbg Qlm.
Import Qnc Qyo QgD.
Lemma buffered_reject_branch {F}(s t:state 64 F)ev rec rv:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(reject_branch,s)=(Some(panSem.Return rv),t) ->buffered_stack t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(returning_sequence (refund_slot 64 "gas") _ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence (refund_slot 72 "reservoir") _ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(buffered_refund_store s u ev rec (gas_addr(strlit "ev")64)(Op Add [gas_load(strlit "ev")64;Var Local(strlit "gas")]) eq_refl Fr I A)as Iu.
pose proof(buffered_refund_store u v ev rec (gas_addr(strlit "ev")72)(Op Add [gas_load(strlit "ev")72;Var Local(strlit "reservoir")]) eq_refl Fr Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(buffered_optional_refund v w ev rec Mv Fr Iv Cond)as Iw.
exact(buffered_phrase reject_push_tail w t ev rec 2 _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Iw Push Logic.I).
Qed.
Theorem rejected_generic_buffer {F}(s t:state 64 F)ev rec flag:
mapped s ->frame_record ev ->buffered_stack s ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\buffered_stack t ev rec.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(rejected_call_before_message s t ev empty flag (proj1 M) Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:buffered_stack u ev rec).
{ apply(buffered_refund_fields s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbg.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
exact(buffered_frame_transfer last t ev rec End (buffered_reject_branch u last ev rec flag Mu Fr Iu Branch)).
Qed.
End Q8o.

Module QFt.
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
Definition after_started:prog 64:=Seq
(If (Cmp Equal (Var Local(strlit "started")) (panLang.Const(n2w 0)))
(panLang.Call (Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)]) panLang.Skip)
(panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:
has_word s(strlit "started")(n2w 1) ->
evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn [after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body eval]in E.
unfold has_word in H;rewrite H in E.
change(word_cmp Equal (n2w 1)(n2w 0:word 64))with false in E.
cbn [ValWord] in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn [evaluate_body]in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval]in E;destruct(_ <=? _)%N in E;congruence.
Qed.

Import QaRt Qe5 QbvW QU2.
Import Qp6.
Import Qb6 QmN Qag.
Import Qab Qaq Qmg Qea Qel QdZ QbC Qaa.
Example started_tail_checked:checked_effects(effect_function stack_effect 1)after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem indexed_checked_call {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
quiet_generic_arguments en /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
(forall ev rec bs pl rows n bo arr tx log builder msg fence first,frame_record ev ->indexed_stack_state mid ev rec bs pl rows n bo arr tx log builder msg fence first ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first).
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
2:{ intros ev rec bs pl rows n bo arr tx log builder msg fence first Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(indexed_stack_transfer fin t ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(indexed_stack_phrase_flow after_started post fin ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first started_tail_checked Mp Fr (indexed_stack_transfer mid post ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im) Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QFt.

Module QYm.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qgg QaM.
Open Scope N_scope.

Import QaL Qbu.
Local Opaque evaluate.

 
Theorem throwing_prefix_path {F} mark p target:
prefix_target mark [] p=Some target ->
forall root(start s t:state 64 F) tag err,reached root start p s ->
evaluate(p,s)=(Some(Exception tag err),t) ->
evaluate(before_mark mark p,s)=(Some(Exception tag err),t) \/
exists u last,caller_path mark target u p s /\reached root start target u /\
evaluate(target,u)=(Some(Exception tag err),last).
Proof.
induction p;intros Q root start st t tag err Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;right;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u & last & Path & T & Run)].
+ left;unfold set_var,upd_locals in Early;rewrite Early;reflexivity.
+ right;exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(_ && _)%bool in Q;[|discriminate Q].
cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(p1,st))as[[r|]z]eqn:A;[left;exact E|].
pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ _ R E)as[Early|(u & last & Path & T & Run)].
+ left;exact Early.
+ right;exists u,last;split;[eapply after_seq;eassumption|auto].
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ left;exact E. }
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u & last & Path & Target & Run)].
+ left;rewrite Early;reflexivity.
+ right;exists u,last;split;[eapply after_bind;eassumption|auto].
Qed.
End QYm.

Module QWV.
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

 
Theorem checked_call_post {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
quiet_generic_arguments en /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
state_frame post=state_frame mid /\mapped post /\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros Kind Actual Cut M Run.
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|split]]]]].
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.


Import QeT QYm.
Local Opaque evaluate source_work guest_table function_body.
Local Example tail_quiet_c:evm_free evm_quiet_fn after_started=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem checked_throw {F} op(p:prog 64)(s t:state 64 F)err:
(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->mapped s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(started_prefix p,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s (function_body guestFn_generic_call) en /\
quiet_generic_arguments en /\
evaluate(function_body guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
state_frame t=state_frame mid.
Proof.
intros Kind Actual Cut M Run.
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(site & last & Path & Site & Bind)];[left;exact Early|right].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(started_parts p))(function_body guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(function_body guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(evm_free_sound (after_started,_) _ tail_quiet_c _ _ Tail err eq_refl).
exact(proj1(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End QWV.

Module Qaci.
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
Import Qag QU QQ QY QhI Qc7 Qbz Qaq QbD Qrm QuR.
Import Qko Qhj QaI QaC Qa8 QaZ QaM.
Import Qo5 Qrr QmY QaU Qau QJ Qfn QrT.
Import Qac Qaa Qlm.
Import QeT Qh7.
Local Opaque evaluate guest_table.
Lemma quiet_before_throw {F} p q (s t:state 64 F) err:
code s=guest_table ->evm_free evm_quiet_fn p=true ->
evaluate(Seq p q,s)=(Some(Exception evm_tag err),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(Exception evm_tag err),t).
Proof.
intros C Free E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:A.
- injection E as -> <-;exfalso;exact(evm_free_sound (p,s) C Free _ _ A err eq_refl).
- exists u;auto.
Qed.
Local Example clear_quiet:evm_free evm_quiet_fn clear_at_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem throwing_call_before_message {F}(s t:state 64 F) ev empty err:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,(branch=reject_branch \/branch=snd depth_parts) /\
reached begin_generic s branch u /\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last /\globals u=globals s /\
(forall a,(forall off,List.In off [144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run.
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in Run;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(finished_decl true _ _ _ _ _ _ err Run) as(e & z & Read & Next & End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(x:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(quiet_before_throw clear_at_call _ x z err Code clear_quiet Next) as(y & Clear & Body).
assert(Local:has_word x(strlit "empty")empty) by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame x y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(finished_decl true _ _ _ _ _ _ err Body) as(v & last & V & Tail & End2).
destruct(Qhj.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as D.
change(evaluate(Seq depth_test (snd depth_parts),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(depth_test,u))as[[r|]mid]eqn:Guard.
2:{ destruct(success_depth_test _ _ Guard)as(-> & _).
exists u,last,(snd depth_parts);split;[now right|split].
- exact(reached_child _ _ _ _ _ _ D (seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold depth_test in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u (fst(fst depth_parts)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,reject_branch;split;[now left|split].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run (fst(fst depth_parts)) reject_branch panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qaci.

Module QahG.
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
Import Qef QgM.
Local Opaque evaluate guest_table.
Import Qnc Qyo QgD.
Lemma buffered_child_allocation {F}(s t:state 64 F) ev rec gas bank val:
code s=guest_table ->frame_record ev ->
buffered_stack s ev rec ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ buffered_stack t ev rec.
Proof.
intros C Fr ((Ev & Cur & (empty & Empty) & Stack) & Ix) Args Run.
pose proof Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Floor & Ord & Top).
destruct(child_message_globals s t fp sp val C Sp Fp Ord Run)as(m & V & Low & High & Globals).
destruct(constructed_child_message_footprint s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region & Above & End & Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with |-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold startup_stack,active_child;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+ exists empty;rewrite Key by discriminate;exact Empty.
+ apply(placed_stack_from_fields s t ev Stack).
* intros a (i & In & ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- apply(buffer_fields_transfer s t ev);[apply Key;discriminate| |exact Ix].
intros i I;unfold gas_cell;apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
unfold buffer_offset in I;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QahG.

Module QagI.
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
Import QU QQ QY QhI Qc7 Qrm QuR.
Import Qko Qhj QaC Qa8 QaZ QaM.
Import Qo5 Qrr QaU Qau QJ Qfn QrT.
Import Qlm Qqg Qag Qce Qu1 Qk3 Qbz Qa5 Qbs Qat QeC Qcz Qeo.
Import Qte Qhe QbM QZ Qc6 QSN QaI QbK1 Qkk QbD.
Import QaL Qb6 Qbu Qdf.
Import QNC QrZ QmY Qdk Qaq.
Import QDW Qhb QbE QvY.
Import Qac.
Import QVi QxS QeT QBP Qh7 QkE Qaci.
Local Opaque evaluate guest_table.
Lemma ordinary_start_throw {F}(s t:state 64 F) err:
code s=guest_table ->has_word s(strlit "kind")(n2w 1) ->
evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
memory_globals t=memory_globals s.
Proof.
intros C Kind Run;rewrite start_child_exn_shape in Run.
destruct(finished_decl true _ _ _ _ _ _ err Run)as(v & u & [= <-] & B & ->).
lazymatch type of B with evaluate(?q,_) = _ =>change(evaluate(q,ordinary_entry s)=(Some(Exception evm_tag err),u))in B end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(proj1(skip_create_prelude s Kind))in B.
destruct(seq_cases _ _ _ _ _ B)as[(r & _ & Guard)|(v & Guard & Rest)].
- destruct(guard_effect _ _ _ _ _ _ Guard)as(M & G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
change(code v=code s)in Cv;rewrite C in Cv.
destruct(quiet_before_throw panLang.Skip _ v u err Cv eq_refl Rest)as(w & Skip & Start).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(quiet_before_throw sc_open _ v u err Cv ltac:(vm_compute;reflexivity) Start)as(z & Open & After).
exact(after_open_quiet z u err (eq_trans(evaluate_code_invariant _ _ _ _ Open) Cv) After).
Qed.

Lemma launch_tail_throw {F}(s t:state 64 F) m err:
code s=guest_table ->has_word s(strlit "cm")m ->
evaluate(launch_tail,s)=(Some(Exception evm_tag err),t) ->
memory_globals t=memory_globals s.
Proof.
intros C Cm E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(Exception evm_tag err),t))in E.
unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
- injection E as -> -> <-.
cbn [launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval] in A.
change(eval s (Var Local(strlit "cm"))) with (FLOOKUP(locals s)(strlit "cm")) in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k) eqn:? in A;[|discriminate A] end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(start_program,One))) by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
injection A as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in * end.
exact(ordinary_start_throw entry z err C eq_refl Body).
Qed.
End QagI.

Module QsZ.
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

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.

Import QH2 Qmy Qwz Q1u QBf Qg1.

Import Qqd QacR QTC QIP QAk.








Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 QG Qav QbA Qak QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qjt QfD.

Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QaK QhQ Qec QaR QJ Qac.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.
Import Qnw.
Import Qiy Qa9 QQ Qi0 Qam Qro Qih QpQ QGD QcQ QaP Qad Qdm.

Import QLC Qx5 QkP QhB Qay Qbf Qfm QiD Qh3 Qdl QbD QiZ QuO Qc6.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Lemma placed_xinv_step {F}(s t:state 64 F) root stack ev rec tail l k:
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->guest_arenas s ->
evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
unplaced_iteration s t k \/xinv ev rec tail l t.
Proof.
intros M N Live (hp & fp & sp & (Hp & _) & _ & Hi & _) Run Work.
destruct(frame_iteration_split s t k (proj1 M)Run Work)as[Finish|(pc & u & b & j & Pc & Fetch & Call & Grade & End & Cost)];[left;now left|].
destruct(extended_bank_byte(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=frame_call_state(before_selection s)pc)in *.
pose proof(xinv_extended_bank_byte en u root stack ev rec tail l hp (w2n b) C Fetch M N Hp Hi Live Call)as Lu.
right;apply(xinv_data u t root stack ev rec tail l N(f_equal (@memory_globals _) End));[|exact Lu].
apply mapped_addrs;[exact(mapped_preserved _ _ _ _ Call M)|exact(mapped_preserved _ _ _ _ Run M)].
Qed.




Lemma spill_chain_memory {F}(s t:state 64 F) ev rec xs:memory t=memory s ->spill_chain s ev rec xs ->spill_chain t ev rec xs.
Proof.
intros Mem C;induction C as[ev rec R|ev rec parent prev kind msg tail K L C IH].
- apply spill_root;unfold gas_cell in *;rewrite Mem;exact R.
- apply(spill_child t ev rec parent prev kind msg tail K);[|exact IH].
unfold frame_link,gas_cell in *;rewrite Mem;exact L.
Qed.







Import Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import SourceSemantics.
 
End QsZ.

Module Q4N.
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

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.

Import QH2 Qmy Qwz Q1u QBf Qg1.

Import Qqd QacR QTC QAk.








Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qdv Qai Qeq Qb1 QG Qav QbA Qak QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qjt QfD.

Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QaK QhQ Qec QaR QJ Qac.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae Qaa.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaN QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.
Import Qnw.
Import Qa9 QQ QGD QaP Qad Qdm.

Import QLC Qx5 QkP QhB Qay Qbf Qfm QiD Qh3 Qdl QbD QiZ QuO Qc6.

Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.
Open Scope N_scope.
Local Opaque evaluate guest_table.

 
Fixpoint parked_packets {F}(s:state 64 F)(tail:list(word 64*word 64)):Prop:=
match tail with []=>True |(p,r)::older=>(exists l,bank_placement s p r l /\gas_cell s p 88=panSem.Word l) /\active_sep s p older /\parked_packets s older end.

Lemma active_sep_frame {F}(s t:state 64 F) root stack p r older:
nested_frames root stack ((p,r)::older) ->full_packet s p r ->tail_full s older ->active_sep s p older ->
(forall a,w2n r+104<=w2n a ->memory t a=memory s a) ->active_sep t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(nested_records_above _ _ _ _ _ N q u In)as(Above & Fq).
pose proof Act as(tab0 & k0 & n0 & o0 & c0 & z0 & st0 & P136 & R0 & O0 & _ & Rb & _).
pose proof O0 as(O1 & O2 & O3 & O4 & O5).
pose proof Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(E136:gas_cell t p 136=gas_cell s p 136)by(unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as <-.
assert(Hdr:forall i,i<88 ->gas_cell t tab0 i=gas_cell s tab0 i)
by(intros i I;unfold gas_cell;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(full_pair s q u(Tl q u In))as(tab' & ok & on & oo & oc & size' & stride' & Q136 & R' & Order' & _ & Rb' & _).
pose proof Order' as(Q1 & Q2 & Q3 & Q4 & Q5).
pose proof Fq as(_ & Roof' & _);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->gas_cell t tab' i=gas_cell s tab' i /\gas_cell t q i=gas_cell s q i).
{ intros i I;unfold gas_cell;split;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:relocated_segment s q b len).
{ destruct Rt as(tb & k & n & o & c & R136 & K32 & N40 & O48 & C80 & Cb & Low & -> & Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as <-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(clear_transfer s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.

Theorem parked_packets_frame {F}(s t:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->parked_packets s tail ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_packets t tail.
Proof.
revert root stack ev rec;induction tail as[|(p,r)older IH];intros root stack ev rec N Tl Pk High;[exact I|].
inversion N as[|root' stack' parent prev tail' child rec' Old Frame Below Gap];subst.
destruct Pk as((l & Pl & L88) & Sep & Rest).
destruct(nested_frame_geometry _ _ _ Old)as((Fp & Gp & _) & _).
pose proof Fp as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Tl':tail_full s older)by(intros q u In;exact(Tl q u(or_intror In))).
assert(Off:forall i,i<=232 ->w2n(p+n2w i)%w=w2n p+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall i,i<=232 ->memory t(p+n2w i)%w=memory s(p+n2w i)%w)by(intros i I;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold gas_cell in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold gas_cell;rewrite Kp by lia;exact L88].
- apply(active_sep_frame s t root stack' p r older Old(Tl p r(or_introl eq_refl))Tl' Sep).
intros a A;apply High;lia.
- apply(IH root stack' p r Old Tl' Rest);intros a A;apply High;lia.
Qed.
End Q4N.

Module Qul.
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

Import Qef QJa QKP.
Import QmO QgM.
Import QNM QN1.
Import QKX QN7 QKQ Qu2.
Import Qks QjJ Qsc.

Import QH2 Qmy Qwz Q1u QBf Qg1.

Import Qqd QacR QTC QAk.








Import QvO.
Import QCm.
Import QuD Qoz QsR.
Import QbS QaC Qcm Qlt QwQ Qca Qbz.
Import QcY.
Import QIi Qwk.
Import Qkd Qfc QEV QFX.
Import Qp7 Qeq Qav QbA QdF QbF.
Import QDb QJ0.
Import QIY QFY Qqn QjC Qnb QEW QpN.
Import QIr Qada Qaag Qx9 Qjt QfD.

Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qaq QaK QhQ Qec QaR QJ Qac.
Import QiH Qaw Qco Qbk Qah ProtectedGlobal QbK Qae.
Import QeH Qff.
Import Qaj QeK Qiu QiA QiG Qeg QY QZ.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qa4 Qab QhF Qe5 Qaf.
Import QdZ Qiv Qee QbM QaT Qjn QaF QbC Qag.
Import Qir QiU QdP Qht.
Import Qld.
Import QEc QEi QDC QFs Qnd Qc2 QFg Qa8 Qj6.
Import Q3l QDa Qr5 Qct QnF.
Import Qrb QnS QbE.

Import Qa9 QGD QaP Qad Qdm.

Import QLC Qbf Qfm QiD Qh3 QuO Qc6.

Import QsZ Ql7 Qih Qro QpQ Qi0 Qam QIP QcQ Qiy.

Import Q4N Qx5 QkP QhB Qay Qdl QbD QiZ Qnw Qb1 Qdv Qai QG Qaa Qak QQ QaN.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition packet_full_head {F}(start s:state 64 F):=banked_launch_head start s /\
forall ev rec tail,current_chain s ev rec tail ->(exists l,xinv ev rec tail l s) /\parked_packets s tail.

Lemma parked_packets_memory {F}(s t:state 64 F) root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->tail_full s tail ->memory t=memory s ->parked_packets s tail ->parked_packets t tail.
Proof. intros N Tl Mem Pk;exact(parked_packets_frame s t root stack ev rec tail N Tl Pk(fun a _=>f_equal(fun m=>m a)Mem)). Qed.

Lemma parked_tick {F}(s:state 64 F) tail:parked_packets s tail ->parked_packets(dec_clock s) tail.
Proof. induction tail as[|(p,r)older IH];[auto|intros(A & B & C);exact(conj A(conj B(IH C)))]. Qed.

Lemma full_tick {F}(start s:state 64 F):packet_full_head start s ->packet_full_head start(dec_clock s).
Proof.
intros(B & X);split;[exact(banked_tick start s B)|].
intros ev rec tail(E & R & C);destruct(X ev rec tail(conj E(conj R(spill_chain_memory(dec_clock s)s ev rec _ eq_refl C))))as(Xl & Pk).
exact(conj Xl(parked_tick s tail Pk)).
Qed.

Theorem full_placed_step {F}(start s t:state 64 F) k:
mapped s ->packet_full_head start s ->guest_arenas s ->evaluate(frame_iteration,s)=(None,t) ->
source_work statement_steps frame_iteration s=Some k ->
(unplaced_iteration s t k ->packet_full_head start t) ->packet_full_head start t.
Proof.
intros M (B & X) Arena Run Work Rest.
pose proof B as(ev & rec & tail & root & stack & Live & Nest & Spill & Launch & Banks).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & Pk).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
destruct(placed_xinv_step s t root stack ev rec tail l k M Nest Xs Arena Run Work)as[Other|Xt];[exact(Rest Other)|].
destruct(placed_step_observations s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next & Keep)];[exact(Rest Other)|].
destruct(preserve_driver_chains start s t root stack ev rec tail Nest Spill Launch (evaluate_clock _ _ _ _ Run) Keep)as(Sp & La).
pose proof Xs as(_ & (_ & Tl & _) & _).
assert(Pt:parked_packets t tail).
{ apply(parked_packets_frame s t root stack ev rec tail Nest Tl Pk).
intros a A;apply Keep;split;[right;exact A|].
intro E;subst a;rewrite frame_slot_offset in A by(change(dimword 64)with 18446744073709551616;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi;lia);lia. }
split.
- exact(placed_step_keeps_banks start s t k M B Arena Run Work (fun O=>proj1(Rest O))).
- intros ev' rec' tail'(E & R & C).
pose proof(proj1 Next)as(Et & Ct & _).
unfold active_child in Et;rewrite Et in E;injection E as <-;rewrite Ct in R;injection R as <-.
pose proof(chain_determined t ev rec _ Sp _ C)as Eq;injection Eq as <-.
exact(conj(ex_intro _ l Xt) Pt).
Qed.




Import QeB.
 
Theorem root_full_head {F}(start s:state 64 F):
root_structure s ->banked_launch_head start s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists l,xinv ev rec [] l s) ->
packet_full_head start s.
Proof.
intros(p & r & E & R & Tag) B X;split;[exact B|].
intros ev rec tail(E' & R' & C).
rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(chain_determined s p r _ C _ (spill_root s p r Tag))as Eq;injection Eq as ->.
split;[exact(X p r E R)|exact I].
Qed.
End Qul.

Module Qad6.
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
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall off,off=168 \/off=176 ->w2n(load_table(memory s)ev off)+32<=scratchStart.
Proof.
intros(G & (h & Rows) & A & B).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & _).
assert(Bound:forall r,truncate_row s hp r ->w2n(table_address r)+88<=w2n hp).
{ intros r ((Base & Width & Wide & Rep) & _);exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide _ _ (or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite <-Pa;pose proof(Bound _ Ra)|rewrite <-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QJw Qqj Qp6 Qac Qag QadG Quo QgM.
Import QjA QaeE QeH.
Theorem indexed_generic_open input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached begin_generic s(function_body guestFn_frame_open)en /\reached QG.entry_call start(function_body guestFn_frame_open)en /\evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\frame_record child /\w2n child+280<=w2n ev /\
saved_table opened child 168 264 /\saved_table opened child 176 272 /\(exists childrec,scratchStart<=w2n childrec /\w2n childrec+104<=w2n child /\startup_stack opened child childrec) /\(lookup_handles opened bs pl rows n bo arr tx log builder rootmsg fence first /\linked_driver_memory opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached begin_generic s Qhb.after_open ready /\state_frame ready=state_frame opened /\Qhb.scalar_locals ready(strlit "csnap"::Qhb.resume_args) /\evaluate(Qhb.after_open,ready)=(Some(panSem.Return rv),endcall) /\memory_globals t=memory_globals endcall /\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off [144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,gas_cell ready child 112=panSem.Word cm /\w2n child+280<=w2n cm /\w2n cm+176<=dimword 64 /\(quiet_generic_arguments s ->quiet_transfer ready cm).
Proof.
intros D start Site Ev (hp & fp & sp & (Hp & Fp & Sp) & Order) Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
destruct(returning_generic_launch_message s t ev rec tail empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & Keep & Qmsg).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(launch_open_and_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold gas_cell in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold gas_cell in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_ & Limit & Floor & _).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Reach),(reached_domain _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D Reach (or_introl eq_refl))).
assert(Cont:continuation_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D Reach ltac:(cbn;auto))).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg frame Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Hend & Old & _).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before (proj1 Geo) Open)as(child & -> & Fr & End & SeparatedRanges).
destruct(older_opened_snapshots input ctxt s0 k en opened msg (n2w 1) (ValWord child) hp fp msg D Reach K M
ltac:(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto) Ord (N.le_refl _) Room CodeRoom
ltac:(intros i [->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto]) Open)
as(child2 & [= <-] & Active & (H1 & H2) & S1 & S2).
destruct(frame_open_disjoint_memory en opened ev (n2w 1) msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom (load_cell_word en msg 40) (load_cell_word en msg 48) Open)as(other & Far & [= <-] & _ & _ & Ptr & _).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev (n2w 1) msg fp msg _ _ Me Em Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Post)as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Stack & _).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal (@memory_globals _)Outer) Last)|]]]]].
split.
2:{ exists msg;split;[change(gas_cell(state_frame ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(quiet_transfer(state_frame ready)msg);rewrite AF;change(quiet_transfer opened msg).
apply(upper_quiet_transfer site opened msg (w2n msg) Room (N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(reached_domain _ _ _ _ LocalOpen),(reached_domain _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal (@memory_globals _) AF)as Frozen;change(memory_globals ready=memory_globals opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit ["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_ & Bound);rewrite(full_globals_sound key _ (preserves_key_sound key 10) _ Bound en opened _ (proj1 Me) Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do & _ & By & _).
split.
{ apply(lookup_handles_below_heap s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key [<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(opened_shared_child_memory s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qad6.

Module Qdih.
Import QSw.
Import Qan Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qakx Q3X Qor QoT Qex QG Qaf QJ Qa7 QBl QaV Qrc Qah Qaa QjZ QQ QT QN Qaq.

Import QbRm QsQ Qb3w QaGS Qbl Qf8 Qag QkS Qat Qac Qau QaA QpE QaF QaN QbkQ Qor Qcd Qcv QbR Qf2 QaDL QbDv QbHN.
Import QU.



Import Qazh Qa9D Qih QLC Qao4 Qpg QQ QaXE QaP Qad3 Qt6 QF5 QaG QpQ QZ QY QwD Qxq Qfq Qad Qae Qaq QaK QG Qah Qaf Qab Qju QgR Qax QN QT QjZ Qcm.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma log_append_keeps_high {F}(s t:state 64 F) ev rec entry cursor rv a:
full_packet s ev rec ->mapped s ->frame_record ev ->heap_ptr_at s cursor ->w2n cursor<=w2n heap_limit ->
has_word s(strlit "e")ev ->has_word s(strlit "log")entry ->w2n ev+280<=w2n a ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab & keys & nodes & ord & cap & size & stride & P136 & R & Order & Own & Rb & Lh & Cl) M Fr Hp Lim E Log Hi Run.
set(P:=fun x=>x=(ev+n2w 88)%w \/x=a).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall x,P x ->w2n x+8<=w2n cursor \/scratchStart<=w2n x)by(intros x[->| ->];right;[rewrite Off by lia|];lia).
assert(OwnP:owned_merge_log s ev P).
{ destruct Own as(l & data & count & c & L88 & Words & Sl & Lp & Pos & Fit & Span & Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[->| ->]W;[exact(Disj _(or_introl eq_refl)W)|].
destruct W as[(j & J & E2)|(Lo & Hi2)];[|lia].
apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in E2 by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(append_scratch_protected s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity) OwnP E Log Run)as(_ & Keep).
exact(Keep a(or_intror eq_refl)).
Qed.

 
Theorem emitter_keeps_high input ctxt s0 k en t ev rec hp rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(function_body guestFn_emit_transfer_log)en ->frame_record ev ->active_child en ev ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
full_packet en ev rec ->(forall a,owned_packet_cell en ev a ->scratchStart<=w2n a) ->w2n ev+280<=w2n a ->
evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Ha Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n a)by lia.
destruct(emitter_return_append_mg en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(ProofBatch0082.Qazh.heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached(function_body guestFn_emit_transfer_log)en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor _ en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) ProofBatch0082.Qazh.log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ProofBatch0082.Qazh.ev_check At)) Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:full_packet x ev rec).
{ apply(full_packet_frame en x ev rec Pk(mapped_addrs en x Me Mx)).
- intros low(h0 & H0 & L0 & U0);exists h;split;[exact Ptr|];unfold heap_ptr_at in H;rewrite H in H0;injection H0 as <-;lia.
- intros c A;exact(emitter_prefix_scratch input ctxt s0 k en x ProofBatch0082.Qazh.log_site ProofBatch0082.Qazh.log_args c D(proj1 M)Enter(Scr c A)At(conj eq_refl eq_refl)). }
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.Qazh.append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(log_append_keeps_high(set_locals ls(dec_clock x)) z ev rec entry h v a Px Mx Fr Ptr (proj2 Bound) Name Log Ha Ex).
exact(emitter_prefix_scratch input ctxt s0 k en x ProofBatch0082.Qazh.log_site ProofBatch0082.Qazh.log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
End Qdih.

Module QS8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr4 Qex Q6w Qpr Qor Qaq QaqN QHA Qbt Qbl Qa4 Qag QJ Qan Qaf Qaa QG QN QT Qax QcO.

Open Scope N_scope.
Local Opaque evaluate.

Import QoT QaY QdM QeT QeM.
Local Definition emitter_site (p:prog 64):bool:=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Example emitter_prefix_checked:
forallb(excluded_entry emitter_site ProofBatch0081.QoT.transfer_earlier_calls)(functions guestAst)=true /\
reached_prefix_check emitter_site ProofBatch0081.QoT.transfer_earlier_calls
(arithmetic_read_only prologue_reads)ProofBatch0081.QoT.transfer_prologue_summary prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem returning_prologue_prefix_cell input ctxt initial k en s site a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->
lower<=clock(snd(evaluate(prologue,en))) ->
(forall p u args body ls rt r z,reached prologue en p u ->calls_here p(strlit "move_ether")args ->
QJ.entry_call u(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,z) ->finish_or_error r ->lower<=clock z ->memory z a=memory u a) ->
reached prologue en site s ->(exists args,calls_here site(strlit "emit_transfer_log")args) ->
memory s a=memory en a.
Proof.
intros D start Root Time Transfer Visit Here.
assert(C0:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(path_code _ _ C0 _ _ Root)as C.
assert(Mark:emitter_site site=true).
{ destruct Here as(args & H);destruct site;cbn in H|-*;try contradiction;destruct H as[-> _];reflexivity. }
pose proof(emitter_prefix_checked)as(Closed & Prefix).
refine(reached_prefix_sound emitter_site ProofBatch0081.QoT.transfer_earlier_calls
(arithmetic_read_only prologue_reads)ProofBatch0081.QoT.transfer_prologue_summary prologue en
(tracked_word a(memory en a))(tracked_word_frame a(memory en a)) _ _ Closed prologue Prefix
en site s C (reached_root _ _) eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(arithmetic_read_only_sound prologue_reads prologue_reader_sound p Pure u t outcome
(path_code _ _ C _ _ At) Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold ProofBatch0081.QoT.transfer_prologue_summary in Summary;apply orb_true_iff in Summary as[Pure|Move].
+ pose proof Enter as(vs & Operands & Lookup & Tick).
pose proof(path_code _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(tracked_word_frame _ _ u t);[|exact Prior].
exact(prologue_reader_sound f Pure vs body ls rt Lookup (set_locals ls(dec_clock u))t outcome Cu Run).
+ apply bool_decide_spec in Move;subst f;unfold tracked_word in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Called Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run in Cut;cbn[snd]in Cut.
exact(eq_trans(Transfer p u args body ls rt outcome t At Called Enter Run Flow ltac:(lia))Prior).
Qed.
End QS8.

Module Qafz.
Import QSw.
Import Qan Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qakx Q3X Qor QoT Qex QG Qaf QJ Qa7 QBl QaV Qrc Qah Qaa QjZ QQ QT QN Qaq.

Import QbRm QsQ Qb3w QaGS Qbl Qf8 Qag QkS Qat Qac Qau QaA QpE QaF QaN QbkQ Qor QaXE Qax Qju Qcd Qcv QbR Qf2 QaDL QgR QaP QbDv QbHN.
Import Qazh Qa9D Qih QLC Qao4 Qpg QpQ QwD Qxq QKw QaXF QKY QaJr QY QsK.
Import QJ Qaa Qah Qrc Qex Qr4 QoT Qab Qaf QeT Qjv QclX QaK QG Qxd Qc8 Qa4 QQ QZ.
Import QUg Qhf Qdih Qakx QbS Qqo QZ1 QAk Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.

Definition prologue_rq {F}(p:state 64 F) ev rec bs tx msg fence first frames(x:state 64 F):=
prologue_packet_q p ev rec x /\reserved_packets x bs tx msg fence first frames.

Lemma reserved_packets_transfer {F}(x y:state 64 F) bs tx msg fence first frames:
memory_globals y=memory_globals x ->mapped x ->mapped y ->be y=be x ->
reserved_packets x bs tx msg fence first frames ->reserved_packets y bs tx msg fence first frames.
Proof.
intros E Mx My B(C & Full).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split.
- apply(reserved_chain_frame x y bs tx msg fence first frames C Full(mapped_addrs x y Mx My)B);
[intros k _;rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(packet_mg_transfer x y p r E Mx My(Full p r I))).
Qed.

 
Theorem prologue_reserved input ctxt s0 k p z rr ev rec bs tx msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame p a) ->
reserved_packets p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->frame_record q /\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->calls_here site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
reserved_packets u bs tx msg fence first frames ->reserved_packets t bs tx msg fence first frames) ->
(forall site u args body ls rt,reached prologue p site u ->calls_here site(strlit "emit_transfer_log")args ->
QJ.entry_call u(strlit "emit_transfer_log")args body ls rt ->
global_word(set_locals ls(dec_clock u))(strlit "vm_system_address") /\first_append_layout(set_locals ls(dec_clock u))) ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->prologue_rq p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut EmitF Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
set(L:=fun x:state 64 HostMemory.HostMemory=>forall y,memory_globals y=memory_globals x ->mapped y ->be y=be p ->
prologue_rq p ev rec bs tx msg fence first frames y).
pose proof(mapped_preserved _ _ _ _ Run Mp)as Mz.
assert(Bz:be z=be p)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
enough(Lz:L z)by exact(Lz z eq_refl Mz Bz).
apply(prologue_writer_inv p z L 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E Lu y Ey My By;exact(Lu y(eq_trans Ey E)My By).
- intros y E My By;split.
+ apply(q_transfer p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
+ exact(reserved_packets_transfer p y bs tx msg fence first frames E Mp My By C0).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My By.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_code _ _ Cp _ _ At)as Cu.
assert(Bu:be u=be p)by exact(reached_byte_order _ _ _ _ At).
destruct(Pu u eq_refl Mu Bu)as(Qu & Cq).
set(en:=set_locals ls(dec_clock u))in *.
assert(Child:child_run site u body en).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(mapped_preserved _ _ _ _ Ex Men)as Mt.
assert(Bt:be t=be u)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ex)))).
assert(Bty:be y=be t)by(rewrite By,Bt,Bu;reflexivity).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) At))Act)as EvU.
assert(Mono:forall low,allocated_through low(globals u) ->allocated_through low(globals t))
by(intros low Lw;exact(prologue_writer_heap_floor u t f args body ls rt r low Cu(mutates_names f Wr)Enter Lw Ex Fl)).
pose proof Qu as(Pk & Ow & K8 & K232 & K88).
assert(Sub:forall a,owned_packet_cell u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
assert(Cen:reserved_packets en bs tx msg fence first frames)
by exact(reserved_packets_transfer u en bs tx msg fence first frames eq_refl Mu Men eq_refl Cq).
enough(Qt:prologue_rq p ev rec bs tx msg fence first frames t).
{ destruct Qt as(Qt & Ct);split;[exact(q_transfer p t y ev rec E Mt My Qt)|exact(reserved_packets_transfer t y bs tx msg fence first frames E Mt My Bty Ct)]. }
destruct(mutates_names f Wr)as[->|[->| ->]].
+ split;[|exact(Mut site _ u args body ls rt r t(or_introl eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+ split;[|exact(Mut site _ u args body ls rt r t(or_intror eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 ProofBatch0082.QUg.writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qxd.modexp_division_frame HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
* destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_handles input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
* refine(initialized_dispatch_keeps_observed_cell input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+ destruct(EmitF site u args body ls rt At Here Enter)as(Sys & Layout).
pose proof(quiet_callee u _ args body ls rt Cu Enter(proj2(proj2 ProofBatch0082.QUg.writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.QUg.writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(evm_free_sound(_,en)(path_code _ _ (proj1 M) _ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,heap_ptr_at u hp /\w2n hp<=w2n heap_limit)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp & H & Hi).
assert(Pen:full_packet en ev rec)by(apply(full_packet_frame u en ev rec Pk eq_refl);[intros low Lw;exact Lw|intros;reflexivity]).
assert(Sen:forall a,owned_packet_cell en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(owned_cell_transfer u en ev rec a Pk ltac:(intros;reflexivity) A)))).
split.
* split;[|split;[|split;[|split]]].
-- exact(emitter_keeps_packet input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
-- intros a A;apply Ow;apply(owned_cell_transfer_dl u t ev rec a Pk);[|exact A].
intros tab T b B;exact(emitter_keeps_dl input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
-- rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
-- rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
-- rewrite(emitter_keeps_bank_fields input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
* pose proof Cen as((owns & Rt & _) & _).
pose proof Rt as(h2 & _ & _ & _ & H2 & Al2 & Lim2 & _).
apply(emitter_reserved en t h2 _ bs tx msg fence first frames Men Sys H2 Al2 Lim2 Layout Ex Cen(fun q r I=>proj1(Frs q r I))).
intros q r I a A B;pose proof(proj2(Frs q r I))as G.
exact(emitter_keeps_high input ctxt s0 k en t ev rec hp _ a D M Ren Fr EvU H Hi Pen Sen ltac:(lia) Ex).
Qed.

Import QS8 QaXE Qor QoT.
 
Theorem prologue_reserved_fresh input ctxt s0 k p z rr ev rec bs tx msg fence first frames cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
active_child p ev ->frame_record ev ->full_packet p ev rec ->
(forall a,owned_packet_cell p ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,owned_packet_cell p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame p a) ->
reserved_packets p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->frame_record q /\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->calls_here site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->
reserved_packets u bs tx msg fence first frames ->reserved_packets t bs tx msg fence first frames) ->
fresh_logs_above p ev cut ->scratchStart<=w2n cut ->
evaluate(prologue,p)=(rr,z) ->finish_or_error rr ->prologue_rq p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut Fresh Low Run Flow.
apply(prologue_reserved input ctxt s0 k p z rr ev rec bs tx msg fence first frames D M Root Act Fr Pk0 Scr Out Move C0 Frs Mut);[|exact Run|exact Flow].
intros site u args body ls rt At Here Enter.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Cp.
pose proof(path_code _ _ Cp _ _ At)as Cu.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.QUg.writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u)).
assert(Child:child_run site u(function_body guestFn_emit_transfer_log)en).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ At Child)as To.
pose proof(reached_trans _ _ _ _ _ _ Root To)as Ren.
split.
- apply(reached_global_word _ _ _ _ _ Ren);change(global_word s0(strlit "vm_system_address")).
exact(install_word _ guestAst _ s0 false ltac:(discriminate) D ProofBatch0082.QaXE.system_word).
- destruct Fresh as(l & data & Lt & Ld & Le & L88 & L0 & L8 & L16).
assert(Kc:forall a,owned_packet_cell p ev a ->memory u a=memory p a).
{ intros a Oa.
refine(returning_prologue_prefix_cell input ctxt s0 k p u site a 0 D Root(N.le_0_l _) _ At(ex_intro _ args Here)).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move a(or_introl Oa)q w args' b' ls' rt' At' Here' Enter' r' z' E' F'). }
destruct Pk0 as(tab & keys & nodes & ord & cap & size & stride & P136 & _).
assert(O88:owned_packet_cell p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->owned_packet_cell p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact L88|exists i;split;[exact I|reflexivity]]).
apply(emitter_first_append_layout input ctxt s0 k p en ev cut D(proj1 M)Root To Act Fr);[|exact Low].
exists l,data;split;[exact Lt|split;[exact Ld|split;[exact Le|]]].
unfold gas_cell in *;change(memory en)with(memory u).
rewrite(Kc _ O88),(Kc _(Ol 0 ltac:(cbn;auto))),(Kc _(Ol 8 ltac:(cbn;auto))),(Kc _(Ol 16 ltac:(cbn;auto))).
split;[exact L88|split;[exact L0|split;[exact L8|exact L16]]].
Qed.
End Qafz.

Module Q2e.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Import QmE.

Import QhI.
Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Import Qaq.
Import Qc6 QQM Qk3 Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Import QaW ProtectedGlobal QQZ QTG Qkn QMn QLJ.
Import QCv QDi QsK.
Import QVl Que QaP QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QSV Qat QLJ QJq QU4 QaC QaI Qkk Qaj QQ Qa8 Qaq QZ.
Import QHK QVU QT9 QbM QbW Qca QQZ QQN Qd7 ProtectedGlobal QaW Qac.
Import QCv QDi QsK.
Import Parameters.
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
Import QT QN QU Qk2 Qnj QQ QBN Qy9 QaZ Qa1 QmS Qmo Qgz.
Import asm.
Import panLang.
Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.
Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Import QmE.

Import QhI.
Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Import Qaq.
Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Import QaW ProtectedGlobal QQZ QTG Qkn QMn QLJ.
Import QCv QDi QsK.
Import QRn Que.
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
Import QvW Qb5 Qr3.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow Qcl Qyv QmZ.
Import Qox QSG QFQ.
Import QaC Qc6 QhI Qca QbM QbS QUU.
Import QCv QDi QVu QLJ Qkk.
Import QWw Qay QaP Qlu.
Import QRn QWb Qxq Que QsK QSw QbE.

Import QWK QUe QRe QF7 QMn QwD Qt6 QF5 QaG Qfq Qad.

Import Qpg QUf.
Open Scope N_scope.
Local Opaque evaluate.

 

Import QpQ QUf Qpg QwD Qxq QDi QsK Qt6.

 
Theorem frame_open_where input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->guest_arenas t ->empty_word t ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,owned_packet_cell t child a ->
a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n child).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]).
assert(Prev:continuation_word s)by(apply(installed_frame_words input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D At ltac:(cbn;auto))as(parent & Ev).
destruct(frame_open_cursor s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child & rec & tab & f & -> & _ & Cur & Gap & Cells & Key & Ext & Pub & Fresh).
destruct(frame_open_log_table s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run Empty)as(c & Eq & _ & (l & data & tab' & L88 & L0 & L136 & Ord)).
injection Eq as <-.
rewrite(Pub Empty)in L136;injection L136 as <-.
destruct(frame_open_publishes_logs s t parent kind msg (ValWord child) M Ev Prev Kind Msg Run)
as(c & rec' & Eq & _ & _ & _ & _ & (l' & data' & (fp' & Below) & D32 & L24 & G88 & G0 & G8 & G16)).
injection Eq as <-.
rewrite G88 in L88;injection L88 as <-;rewrite G0 in L0;injection L0 as <-.
pose proof Arena as(hp & fp & sp & (Hpg & Fp & Sp) & (Lo & HpHi & Low & _)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as <-.
destruct(Fresh Low)as(keys & nodes & ord & Al & An & Order & Fields & Rb).
pose proof(proj1 Cells)as Room.
pose proof Order as(O1 & O2 & O3 & O4 & O5).
exists child,rec;split;[reflexivity|split;[exact Cur|]].
intros a[(t' & T' & Dl)|(l & L & i & I & ->)].
- rewrite(Pub Empty)in T';injection T' as <-.
destruct Dl as[->|[->|[(Hl & Hh)|(nodes' & cap & Cap & N40 & N80 & Hl & Hh)]]];[left;reflexivity|right;left;reflexivity| |].
+ right;right;lia.
+ rewrite(Fields 40 nodes ltac:(cbn;tauto))in N40;injection N40 as <-.
rewrite(Fields 80 (n2w 4) ltac:(cbn;tauto))in N80;injection N80 as N80.
rewrite !N.mod_small in N80 by(change(dimword 64)with 18446744073709551616;lia);subst cap.
right;right;lia.
- rewrite G88 in L;injection L as <-;pose proof(w2n_lt child)as Wc.
right;right;rewrite frame_slot_offset by(destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616 in *;lia).
destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
End Q2e.

Module Q7p.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKY Q3K Qsm QqN Qaq Qfc Qox Qex Qjv QeM QG Qao QJ Qan Qaf Qaa QY QaG Qa4 QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Local Example dispatch_declaration:
FLOOKUP guest_table(strlit "run_precompile")=
Some([(strlit "idx",One)],(precompile_dispatch,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem prologue_precompile_returns_tag input ctxt initial k en ev rec site s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call (set_clock k initial)prologue en ->
reached prologue en site s ->calls_here site(strlit "run_precompile")args ->
QJ.entry_call s(strlit "run_precompile")args body ls rt ->
singleton_root s ev rec ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
holds(word_points_to a(panSem.Word(n2w 0)))(memory t).
Proof.
intros Decls Visit At Here Entry (Active & Cur & Tag) Record Floor Gap a Exp Run Flow.
assert(C0:code(set_clock k initial)=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ _ _ Decls). }
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(path_code _ _ C0 _ _ Site)as Cs.
pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs dispatch_declaration Lookup)as ->.
assert(Addr:w2n a=w2n rec+16).
{ unfold a;apply frame_address.
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by(rewrite Addr;lia).
assert(Below:w2n a<w2n ev)by(rewrite Addr;lia).
change(memory t a=panSem.Word(n2w 0)).
rewrite(initialized_dispatch_keeps_cell input ctxt initial k site s args ls rt ev a r t
Decls Site Here Entry Active Record Above(or_introl Below)Exp Run Flow).
exact Tag.
Qed.
End Q7p.

Module QGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeM Q7p Q3X Qor Q6w Qsm Qaq Qfc Qr4 Qex Qox QqN QeT Qah Qcm Qkq QcO Qax QJ Qaf Qaa QG Qan Qac QN QT Qos Q6g QoT Qai QeP Qcn Qow Qd7 Qpr QeB.


Open Scope N_scope.
Local Opaque evaluate.

Local Definition append_operands(xs:list(exp 64)):bool:=
match xs with Var Global x::[_]=>bool_decide(x=strlit "ev")|_=>false end.
Local Definition bad_append(p:prog 64):bool:=
match p with
| Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "log_append") && negb(append_operands xs)
| _=>false end.
Local Definition prologue_calls:=
let fs:=call_closure 5000 [] [strlit "frame_prologue"]in fun f=>memb f fs.

Local Example prologue_append_operands:
forallb(excluded_entry bad_append prologue_calls)(functions guestAst)=true /\
excludes_site bad_append prologue_calls prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_preserves_ev:
keeps_key(strlit "ev")leaves_active prologue=true.
Proof. vm_compute;reflexivity. Qed.

Local Example append_quiet:evm_quiet_fn(strlit "log_append")=true.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque [prologue_calls].
Local Lemma append_arguments_at_prologue {F}(en s:state 64 F)site xs:
code en=guest_table ->reached prologue en site s ->calls_here site(strlit "log_append")xs ->
exists value,xs=[Var Global(strlit "ev");value].
Proof.
intros Code Visit Called.
pose proof(excluded_reach _ _ (proj1 prologue_append_operands) _ _ _ _ Code
(proj2 prologue_append_operands)Visit)as Valid.
assert(Args:append_operands xs=true).
{ destruct site;cbn[calls_here]in Called;try contradiction;destruct Called as[-> ->];
cbn[bad_append]in Valid;rewrite(proj2(bool_decide_spec(strlit "log_append"=strlit "log_append"))eq_refl)in Valid;
apply Bool.negb_false_iff;exact Valid. }
destruct xs as[|owner[|value[|extra xs]]];try discriminate Args.
all:destruct owner;cbn[append_operands]in Args;try discriminate Args.
all:destruct v;try discriminate Args.
apply bool_decide_spec in Args;subst;exists value;reflexivity.
Qed.

Definition returning_prologue_append_layout {F}(en:state 64 F)ev a:Prop:=
forall site s xs,reached prologue en site s ->calls_here site(strlit "log_append")xs ->
fresh_logs_above s ev a.

Theorem root_exit_tags_from_move input ctxt initial k en ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->singleton_root en ev rec ->
frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
transfer_call_frame en a ->returning_prologue_append_layout en ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
prologue_exit_tags en ev rec.
Proof.
intros D start Pro Initial Record Floor Gap a Transfer LogLayout Modexp.
assert(StartCode:code start=guest_table).
{ change(code initial=guest_table);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(path_code _ _ StartCode _ _ Pro)as Code.
assert(Above:scratchStart<=w2n a).
{ unfold a;rewrite frame_address;[lia|].
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
intros site f xs Mut Called s body ls rt outcome t At Entry Root Run Flow.
pose proof(path_code _ _ Code _ _ At)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Pro At)as All.
unfold prologue_mutates,prologue_writers in Mut;apply existsb_exists in Mut as(name & Seen & Same).
apply bool_decide_spec in Same;subst f;destruct Seen as[<-|[<-|[<-|[]]]].
- change(memory t a=panSem.Word(n2w 0)).
rewrite(Transfer site s xs body ls rt At Called Entry outcome t Run Flow).
exact(proj2(proj2 Root)).
- change(memory t a=panSem.Word(n2w 0)).
refine(eq_trans(initialized_transfer_log_frame input ctxt initial k prologue en site s xs body ls rt a
D Pro At Called Cs Entry Above _ outcome t Run Flow)(proj2(proj2 Root))).
intros p u actual bd als art Visit Append Cu Enter r last Eval Good.
destruct(quiet_call_finishes_as_return u last(strlit "log_append")actual bd als art r
Cu append_quiet Enter Eval Good)as(rv & ->).
destruct(append_arguments_at_prologue en u p actual Code Visit Append)as(value & ->).
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table)prologue en p u
Code prologue_preserves_ev Visit))as Current.
rewrite(proj1 Initial)in Current.
exact(first_log_append_keeps_cell u last _ bd als art ev a rv Cu Enter
(ex_intro _ (Var Global(strlit "ev"))(ex_intro _ value(conj eq_refl Current)))
Record(LogLayout p u _ Visit Append)Eval).
- exact(prologue_precompile_returns_tag input ctxt initial k en ev rec site s xs body ls rt outcome t
D Pro At Called Entry Root Record Floor Gap Modexp Run Flow).
Qed.







Theorem prologue_return_from_move input ctxt initial k lower x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
fresh_logs_above en ev (rec+n2w 16)%w ->
lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->prologue_exit r ->lower<=clock fin ->
(forall a,scratchStart<=w2n a ->scratch_order(w2n a)(globals en) ->transfer_call_frame en a) ->
@modular_division_memory_frame HostMemory.HostMemory(rec+n2w 16)%w ->
singleton_root fin ev rec.
Proof.
intros D start Earlier Saved Logs Low Origin Visit Frame Root Record Floor Gap Whole End Time Scopes Modexp.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
pose proof(path_code _ _ Code _ _ Visit)as Ce.
destruct(timed_prepared_scratch_cap start x Code Origin)as(saved & Current & Scratch).
rewrite(proj1(proj2 Root))in Current;injection Current as <-.
set(a:=(rec+n2w 16)%w)in *.
assert(Tag:w2n a=w2n rec+16).
{ unfold a;apply frame_address.
destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by lia.
assert(SameRoot:singleton_root en ev rec)by(change(singleton_root(state_frame en)ev rec);rewrite Frame;exact Root).
assert(Transfer:forall cell,w2n a<=w2n cell ->transfer_call_frame en cell).
{ intros cell Later.
apply(Scopes cell ltac:(lia)).
change(scratch_order(w2n cell)(globals(state_frame en)));rewrite Frame.
destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Tags:prologue_exit_tags en ev rec).
{ exact(root_exit_tags_from_move input ctxt initial k en ev rec D Visit SameRoot
Record Floor Gap (Transfer a (N.le_refl _))
(transfer_append_layout input ctxt initial k en ev a
D Code Visit Record Logs Above (fun cell Later=>Transfer cell ltac:(lia))) Modexp). }
apply(single_root_credit fin ev rec),(prologue_root_credit en fin ev rec word_root_cap r Ce).
- exact(proj1(single_root_credit en ev rec)SameRoot).
- exact(prologue_actions_from_exit_tags en ev rec Ce Tags).
- exact Whole.
- exact End.
Qed.
End QGk.

Module QVv.
Import Qan Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qakx Q3X Qor QoT Qex QG Qaf QJ Qa7 QBl QaV Qrc Qah Qaa QjZ QQ QT QN Qaq.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Import QaXE QcbE QS8 QaK QZ QdM QqN QeM QGk Qof Qpr QeT Qah.
Import lemmas.

Theorem creation_emitter_record input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=guest_table ->reached QG.entry_call start prologue p ->active_child p ev ->
frame_record ev ->scratchStart<=w2n floor ->w2n ev<=w2n addr ->
(forall site caller actual,reached prologue p site caller ->calls_here site(strlit "emit_transfer_log")actual ->
fresh_logs_above caller ev floor) ->
reached prologue p q x ->calls_here q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->invocation_cell_post addr x b ls.
Proof.
intros D start C Root Ev Fr Low Above Live At Here Enter.
pose proof(path_code _ _ C _ _ Root)as Cp.
assert(Scratch:scratchStart<=w2n addr)by(destruct Fr as(L & _);lia).
refine(initialized_transfer_log_frame input ctxt s0 k prologue p q x args b ls rt addr D Root At Here (path_code _ _ Cp _ _ At) Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(quiet_call_finishes_as_return u t _ _ _ _ _ r Cu QGk.append_quiet Entry Run Flow)as(value & ->).
destruct(prologue_append_has_reached_emitter p u site xs Cp Visit Called)as(pr & caller & actual & locs & sh & Before & _ & Call & E & Inner).
set(en:=set_locals locs(dec_clock caller))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:fresh_logs_above en ev floor)by exact(Live pr caller actual Before Call).
destruct(emitter_append_live input ctxt s0 k en u site xs ev floor D C (reached_trans _ _ _ _ _ _ Root To) Fr Fresh Low Inner Called)
as(l & data & Old & Gap & Span & Field & Data & Count & Cap).
destruct(QGk.append_arguments_at_prologue p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(reached_keeps_key _ _ (proj1 closed_active_frame) _ _ _ _ Cp (proj1 prologue_keeps_active) Visit))as Key.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QaXE.decl eq_refl eq_refl)as(w & -> & Read & Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as <-.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QaXE.decl eq_refl eq_refl)as(log & _ & _ & Log).
apply(append_with_spare_slot (set_locals als(dec_clock u))t ev log l data (n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity) Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
End QVv.

Module QGE.
Import Qac QcP.
Import Qa4 Qor Qa7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYx QVv QS8 Qr4 Qex Qpr Qaq QZ QG Qaf QJ Qan Qaa QoT QaK QN QT QQ Qbt.
Open Scope N_scope.

 
Theorem startup_prologue_record_word input ctxt s0 k p z outcome child floor a lower :
evaluate_decls (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
let start := set_clock k s0 in
reached QG.entry_call start prologue p ->
active_child p child -> frame_record child -> fresh_logs_above p child floor ->
scratchStart <= w2n floor -> w2n floor < w2n child -> w2n child <= w2n a ->
evaluate (prologue,p) = (outcome,z) -> finish_or_error outcome -> lower <= clock z ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "move_ether") args ->
QJ.entry_call x (strlit "move_ether") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
forall w, w2n floor < w2n w -> memory y w = memory x w) ->
(forall site x args b ls rt r y, reached prologue p site x ->
calls_here site (strlit "run_precompile") args ->
QJ.entry_call x (strlit "run_precompile") args b ls rt ->
evaluate (b,set_locals ls (dec_clock x)) = (r,y) -> finish_or_error r -> lower <= clock y ->
memory y a = memory x a) ->
memory z a = memory p a.
Proof.
intros D start Root Active Record Fresh Low Before High Run Flow Clock Move Precompile.
assert (Code : code start = guest_table) by exact (evaluate_decls_functions _ guestAst s0 D).
assert (AtEmitter : forall site x args, reached prologue p site x ->
calls_here site (strlit "emit_transfer_log") args -> fresh_logs_above x child floor).
{ intros site x args At Call.
apply (fresh_log_fields_memory_frame p x child floor Record Fresh).
intros w Later.
refine (returning_prologue_prefix_cell input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run; exact Clock.
- intros. eapply Move; eassumption. }
apply (prologue_writer_cell p z a lower outcome (path_code _ _ Code _ _ Root) Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold prologue_mutates, prologue_writers in Writer.
cbn [existsb] in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as [W | [W | [W | W]]]; try discriminate W;
apply bool_decide_spec in W; subst f.
- exact (Move site x args b ls rt r y At Call Entry Eval Good Time a ltac:(lia)).
- exact (creation_emitter_record input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low High AtEmitter At Call Entry r y Eval Good).
- exact (Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.

Import finite_map.
Import QsB QfD QbM Qcj QY QaC QaY QaF.

Lemma handle_outside_handler child rec off :
frame_record child -> w2n rec+104 <= w2n child -> (off=168 \/ off=176) ->
handler_outside child rec (child+n2w off)%w /\ w2n child <= w2n (child+n2w off)%w.
Proof.
intros (_ & Bound & _) Gap Off.
change scratchEnd with 2965299200 in Bound.
assert (Room : w2n child+280 < dimword 64) by (change (dimword 64) with 18446744073709551616; lia).
split; [split | rewrite frame_slot_offset by lia; lia].
- intros i I Eq; apply (f_equal w2n) in Eq.
cbn [List.In] in I; repeat destruct I as [<-|I]; try contradiction;
rewrite !frame_slot_offset in Eq by lia; lia.
- intro Eq; apply (f_equal w2n) in Eq; rewrite !frame_slot_offset in Eq by lia; lia.
Qed.
End QGE.

Module QGd.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGE Qhb QnD Qaq Qor Qpr QaC QZ QY Qa4 QbM QaK QQ QG Qaf QJ Qan Qa7 Qex Qac QcP QN QT Qaa QF7 Qp0 Qc6.
Open Scope N_scope.

 
Theorem opened_child_handle_layout {F} (s t:state 64 F) parent kind msg fp sp ret :
mapped s -> active_child s parent -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr") = Some (ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr") = Some (ValWord sp) ->
scratchStart <= w2n fp -> w2n fp <= w2n sp -> w2n sp <= scratchEnd ->
evaluate (function_body guestFn_frame_open,s) = (Some (panSem.Return ret),t) ->
exists child rec, ret=ValWord child /\ active_child t child /\
FLOOKUP (globals t) (strlit "cur_cont")=Some (ValWord rec) /\ frame_record child /\
w2n rec+104 <= w2n child /\ fresh_logs_above t child (rec+n2w 103)%w.
Proof.
intros M Ev C K Msg Fp Sp Low Order High Run.
destruct (frame_open_places_fresh_log_buffer s t parent kind msg ret M Ev C K Msg Run)
as (child & rec & Result & Active & Cur & Gap & _ & Logs & Bounds).
destruct (frame_open_child_record s t fp sp ret (proj1 M) Fp Sp Low Order High Run)
as (other & Result' & Record & _).
rewrite Result in Result'; injection Result' as <-.
exists child, rec; refine (conj Result (conj Active (conj Cur (conj Record (conj Gap _))))).
apply (fresh_logs_separate_cell t child _ Logs).
intros l data List Base. specialize (Bounds l data List Base).
rewrite frame_slot_offset by (pose proof (w2n_lt child); lia); lia.
Qed.

 
End QGd.

Module Qadv.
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
Import QqK QvW Qb5 QeW Qr3.
Open Scope N_scope.
Import Qfc Qpx Qta Qaj QY QN QT QU QcY QbO QaF QaB.
Import QCp QqK Qbf Qec QeW.
Import Qc6 Qp4 Qc7.
Import Qa8 QbD Qwc.
Import Qwd.
Import QbF QAq QBO Qn7 QtS QJ Qi2.
Import QaW ProtectedGlobal QeN QBH QA2 QhV.
Import Qff QfD Qks QjJ.
Import Qdl Qbz QQ QCd Qkk QbM QZ.
Import QEa Qvp Qs2 Qex Qee QaT Qag Qac QbS.
Import QpW QoN.
Local Opaque evaluate.
Import Qcl Qow QaR Qcn Qau QeV Qbs Qaf QG.
Import SourceSemantics.
Import Qak Qao.
Import QaN5 Qaa QcP QEU QfA Qjt QaYD Qex Qac.
Local Opaque evaluate guest_table guestAst.
Import QbMl.
Import Qab QbDt QbHM QbDu Qtc QBv.
Import Qa4 QaaN Qjt Qcm Qah.
Import QsB QUg QTC Qih Qpg QpQ QLC QAk QoT QaXF QaP Qad Qae QG QaK Qaq.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem frame_start_keeps_packet input ctxt s0 k s t ev rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(function_body guestFn_frame_start)s ->
empty_word s ->active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->full_packet s ev rec ->
(forall a,owned_packet_cell s ev a ->scratchStart<=w2n a) ->
(forall a,owned_packet_cell s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(function_body guestFn_frame_start)s prologue en ->state_frame en=state_frame s ->
forall a,owned_packet_cell s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->transfer_call_frame en a) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
full_packet t ev rec /\(forall a,owned_packet_cell t ev a ->owned_packet_cell s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(frame_start_bound_result _ _ _ (proj1 Ms) Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:memory_globals en=memory_globals s)by(unfold memory_globals;rewrite Mem,Glo;reflexivity).
destruct(q_transfer s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(run_keeps_key _ _ (proj1 active_writer_table)(prologue,en) C (proj1 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(run_keeps_key _ _ (proj2 active_writer_table)(prologue,en) C (proj2 prologue_keeps_active_pair) r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\finish_or_error rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,handler_outside ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(caught_handler_body handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact S.
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(state_frame st));rewrite Hst;change(global_word z(strlit "evm_empty")).
refine(global_word_after _ en z _ _ _ B);change(empty_word(state_frame en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_frame_keys st u ev rec err rv [strlit "heap_ptr"] heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(handler_stops_pc st u ev rec rv (proj1 Mst) V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
destruct(startup_tail_writes _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,handler_outside ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(mapped_preserved _ _ _ _ B Men)as Mz.
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mt.
destruct(prologue_keeps_packet input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold active_child;rewrite Glo;exact Ev) Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R])) B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,heap_ptr_at z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->handler_outside ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,owned_packet_cell z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(cell_handler_outside z ev rec hp a(full_pair z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(full_packet_frame z t ev rec Pz(mapped_addrs z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(owned_cell_transfer z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qadv.

Module QafN.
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
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G Qcq.
Import QJw Qqj Qp6 Qac Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qhf Qafz QcQ Ql7 QdR Qqu Qaq Qi7 Qhe Qqo Qbs QLC.
Open Scope N_scope.

 




Import Qih Q2e QGd Qpr QnD Qpg QUg Qor QaP QIP.
 
Theorem push_child_seed input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->reserved_packets s bs tx msgR fence first((ev,rec)::tail) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists entry final out child childrec,
reached QG.entry_call start(function_body guestFn_frame_start)entry /\mapped entry /\empty_word entry /\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord childrec) /\
frame_record child /\w2n childrec+104<=w2n child /\scratchStart<=w2n childrec /\
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\memory_globals t=memory_globals final /\
reserved_packets entry bs tx msgR fence first((ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n child+280<=w2n r+104) /\
full_packet entry child childrec /\
(forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n childrec+104<=w2n a /\w2n a<w2n child)) /\
fresh_logs_above entry child(childrec+n2w 103)%w /\
exists l,bank_placement entry child childrec l /\gas_cell entry child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "evm_empty") D Site (or_introl eq_refl))as(empty & Empty).
destruct(begin_generic_reserved s t ev rec tail empty root stack bs tx msgR fence first(proj1 Ms)Ev Empty Ar Geo Ga N Cs Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S & Fp' & Low & High & G & Addr & Stor & Outer & _ & Csite).
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in S;injection S as <-.
destruct(launch_open_and_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Map Rsite)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "evm_empty") D Reach (or_introl eq_refl))).
assert(Cont:continuation_word en)by(exact(installed_frame_words input ctxt s0 k _ _ en (strlit "cur_cont") D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f & top & _ & T & _ & Cl);rewrite Sp in T;injection T as <-;destruct Geo as(_ & Gap & _);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f & top & _ & T & Cl);rewrite Sp in T;injection T as <-;lia).
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before (proj1 Geo) Open)as(child & -> & Fr & End & _).
assert(Bnd:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n msg<=w2n r+104 /\w2n child+280<=w2n r+104).
{ intros p r[E|I];[injection E as E1 E2;subst p r;split;[exact(proj1 Geo)|lia]|].
destruct(nested_records_above _ _ _ _ _ N p r I)as(Hr & Fp2);split;[exact Fp2|lia]. }
assert(Cen:reserved_packets en bs tx msgR fence first((ev,rec)::tail)).
{ apply(reserved_packets_transfer site en bs tx msgR fence first _ Data Msite Me);[|exact Csite].
rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Rsite);reflexivity. }
pose proof(frame_open_packets en opened ev(n2w 1)msg hp fp msg _ _ _ _ bs tx msgR fence first _ Me Em P Ord(or_intror(N.le_refl _))Room
(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Ee Cont K M Open Cen
(fun p r I=>conj(proj1(Bnd p r I))(proj1(proj2(Bnd p r I)))))as Copen.
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & _ & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(MGr:memory_globals ready=memory_globals opened)by(unfold memory_globals;rewrite(f_equal memory AF:memory ready=memory opened),(f_equal globals AF:globals ready=globals opened);reflexivity).
pose proof(reserved_packets_transfer opened ready bs tx msgR fence first _ MGr Mo Mr(f_equal be AF)Copen)as Cready.
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
pose proof Cready as((owns & Rt & _) & _).
pose proof Rt as(h2 & _ & _ & _ & H2 & _ & Lim2 & _).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(CrB:forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n cr+104<=w2n r+104).
{ intros p r I;destruct(Bnd p r I)as(F1 & _ & F3);split;[exact F1|lia]. }
destruct(after_open_packets QG.entry_call start ready endcall cr rv bs tx msgR fence first h2 _
(reached_trans _ _ _ _ _ _ Site After)Mr CurR Scalars Resumed Bottom Room2 Cready H2 Lim2
CrB)
as(entry & final & out & Re & Men & Ge & Keep & Body & Fin & Centry).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:empty_word opened)by(pose proof(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)as(e & Ew);exists e;exact Ew).
destruct(installed_full_packet input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1 & r1 & R1 & Cur1 & _ & Full1).
injection R1 as <-;rewrite Cur in Cur1;injection Cur1 as <-.
pose proof(Full1 ltac:(destruct Fr as(_ & Rf & _);lia))as Po.
destruct(frame_open_where input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2 & r2 & R2 & Cur2 & Wo).
injection R2 as <-;rewrite Cur in Cur2;injection Cur2 as <-.
destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(Ko:forall a,owned_packet_cell opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo & _)]];[rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
exists entry,final,out,child,cr.
split;[exact Re|split;[exact Men|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bottom|split;[exact Body|split;[|split;[exact Centry|split;[|split;[|split;[|split]]]]]]]]]]]]]].
- pose proof(global_word_after _ _ _ _ (strlit "evm_empty") Em Open)as(e & Ew);exists e;rewrite Gentry;exact Ew.
- rewrite Gentry;exact Act.
- rewrite Gentry;exact Cur.
- transitivity(memory_globals last);[unfold memory_globals;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
- intros p r I;exact(conj(proj1(Bnd p r I))(proj2(proj2(Bnd p r I)))).
- apply(full_packet_frame opened entry child cr Po(mapped_addrs opened entry Mo Men));[intros low Lw;unfold allocated_through in *;rewrite Gentry;exact Lw|exact Ko].
- intros a A;exact(Wo a(owned_cell_transfer opened entry child cr a Po Ko A)).
- apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(frame_open_placement en opened ev(n2w 1)msg(ValWord child)Me Em Ee Cont K M Open)as(c4 & r4 & l & R4 & Cur4 & L88 & Pl).
injection R4 as <-;rewrite Cur in Cur4;injection Cur4 as <-.
assert(Fk:forall j,(j=8 \/j=88 \/j=232) ->memory entry(child+n2w j)%w=memory opened(child+n2w j)%w).
{ intros j J;apply Above;rewrite frame_slot_offset by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;destruct J as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split.
+ intros base cap B8 B232;apply Pl;unfold gas_cell in *;[rewrite <-(Fk 8 ltac:(auto));exact B8|rewrite <-(Fk 232 ltac:(auto));exact B232].
+ unfold gas_cell in *;rewrite(Fk 88 ltac:(auto));exact L88.
Qed.

Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa QQ Qab Qan QZ1 Qqo.
 
Theorem push_complete input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->reserved_packets s bs tx msgR fence first((ev,rec)::tail) ->
(forall(entry en:state 64 HostMemory.HostMemory) child a,reached QG.entry_call start(function_body guestFn_frame_start)entry ->
reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
owned_packet_cell entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->transfer_call_frame en a) ->
(forall(entry en:state 64 HostMemory.HostMemory) child site f u args body ls rt r t',
reached QG.entry_call start(function_body guestFn_frame_start)entry ->
reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->frame_record p /\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->calls_here site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->finish_or_error r ->
reserved_packets u bs tx msgR fence first((ev,rec)::tail) ->reserved_packets t' bs tx msgR fence first((ev,rec)::tail)) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(final:state 64 HostMemory.HostMemory)child cr,memory_globals t=memory_globals final /\mapped final /\be t=be final /\
FLOOKUP(globals final)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\scratchStart<=w2n cr /\
reserved_chain final bs tx msgR fence first((child,cr)::(ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->full_packet final p r /\w2n child+280<=w2n r+104) /\full_packet final child cr /\
(forall a,owned_packet_cell final child a ->scratchStart<=w2n a) /\
exists l,bank_placement final child cr l /\gas_cell final child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs MoveC MutC Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
destruct(push_child_seed input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first D Site Ev Ga Ar Geo N Cs Run)
as(entry & final & out & child & cr & Re & Men & Emp & Ev' & Cur' & Fr & Gap & Bot & Body & Fin & Cen & Frs & Pkc & Wc & Frc & (l & Ple & L88e)).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,owned_packet_cell entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,owned_packet_cell entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Pro:forall en z rr,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->
evaluate(prologue,en)=(rr,z) ->finish_or_error rr ->reserved_packets en bs tx msgR fence first((ev,rec)::tail) ->
reserved_packets z bs tx msgR fence first((ev,rec)::tail)).
{ intros en z rr R SF B F Cr.
assert(Mn:mapped en)by(change(mapped(state_frame en));rewrite SF;exact Men).
assert(MG:memory_globals en=memory_globals entry)by(unfold memory_globals;rewrite(f_equal memory SF:memory en=memory entry),(f_equal globals SF:globals en=globals entry);reflexivity).
destruct(packet_mg_transfer entry en child cr MG Men Mn Pkc)as(Pn & On).
assert(Act:active_child en child)by(unfold active_child;rewrite(f_equal globals SF:globals en=globals entry);exact Ev').
assert(Fn:fresh_logs_above en child(cr+n2w 103)%w)
by(apply(fresh_log_fields_memory_frame entry en child _ Fr Frc);intros cell _;exact(f_equal(fun m=>m cell)(f_equal memory SF:memory en=memory entry))).
destruct(prologue_reserved_fresh input ctxt s0 k en z rr child cr bs tx msgR fence first _ (cr+n2w 103)%w D M(reached_trans _ _ _ _ _ _ Re R)Act Fr Pn
(fun a A=>ScrE a(On a A))(fun a A=>OutE a(On a A))
(fun a A=>MoveC entry en child a Re R SF Ev' ltac:(destruct A as[O|Rr];[left;exact(On a O)|right;exact Rr]))
Cr Frs(fun site f u args body ls rt r t'=>MutC entry en child site f u args body ls rt r t' Re R SF Ev' Frs)
Fn ltac:(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia) B F)as(_ & Cz).
exact Cz. }
pose proof(frame_start_packets entry final child cr out bs tx msgR fence first _ Men Emp Ev' Cur' Fr Gap Bot Pro Cen Frs Body)as(Cf & Pf2).
destruct(frame_start_keeps_packet input ctxt s0 k entry final child cr out D M Re Emp Ev' Cur' Fr Gap Bot Pkc ScrE OutE
(fun en R SF a A=>MoveC entry en child a Re R SF Ev' A) Body)as(Pcf & Ocf & K8 & K232 & K88).
pose proof(mapped_preserved _ _ _ _ Body Men)as Mf.
exists final,child,cr;split;[exact Fin|split;[exact Mf|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bot|split;[|split;[|split;[exact Pcf|split]]]]]]]]]]].
- rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Site);reflexivity.
- rewrite<-Ev';exact(run_keeps_key _ _ (proj1 active_writer_table)(function_body guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity) _ _ Body).
- rewrite<-Cur';exact(run_keeps_key _ _ (proj2 active_writer_table)(function_body guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity) _ _ Body).
- exact(reserved_cons final bs tx msgR fence first _ child cr Cf(fun a A=>ScrE a(Ocf a A))).
- intros p r I;exact(conj(Pf2 p r I)(proj2(Frs p r I))).
- intros a A;exact(ScrE a(Ocf a A)).
- exists l;split;[intros base cap B8 B232;apply Ple;unfold gas_cell in *;[rewrite <-K8;exact B8|rewrite <-K232;exact B232]|unfold gas_cell in *;rewrite K88;exact L88e].
Qed.
End QafN.

Module Qadw.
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
Import QtV Qxo Qwt QvN Qad Qca.
Import QaW Qc6 Qkl Qct Qbh Qbg QqM QvD Qwq Qef Qgh Qc5 Qwi Qah ProtectedGlobal Qar QaX Qeh Qb2.
Import Qad6 Q8G Qcq.
Import QJw Qqj Qp6 Qac Qag QadG Quo QgM.
Import QjA QaeE QeH.
Import Q6x Qhf Qafz QcQ Ql7 QdR Qqu Qaq Qi7 Qhe Qqo Qbs QLC.
Open Scope N_scope.
Import Q2e QGd Qpr QnD Qpg QUg Qor QaP.
Import Qadv QoT Qex Qa4 QN QT QJ Qah Qcm QaK Qaa Qab Qan QZ1 Qqo.
Import QFz QafN QuH Qlm Qhf Qih QIP QQ Qk3.

 



Import QcY QbO Qmq QaT QmC Qbf QiR QaB Qjf.



 



Import QbD Qdl.
 
Lemma reserved_from_post {F}(t:state 64 F) a b tl0 bs tx msg fence first:
reserved_chain t bs tx msg fence first((a,b)::tl0) ->current_chain t a b tl0 ->
forall ev r tl,current_chain t ev r tl ->reserved_chain t bs tx msg fence first((ev,r)::tl).
Proof.
intros C(Ea & Eb & Ca) ev r tl(E & R & Ch).
rewrite Ea in E;injection E as <-;rewrite Eb in R;injection R as <-.
pose proof(chain_determined t a b _ Ca _ Ch)as Eq;injection Eq as <-;exact C.
Qed.
End Qadw.

Module Qb3A.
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
Import QT QN QU Qaj QmE QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaN QdG Qa9 Qfo Qi9 Qah QaW QgE QHz QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgH QaU Q2N Qo5 Qjp Qaj QHz Qat Qc7 QpI.
Import QZ Q0L Qeu Qae Qad.
Import Qcu Qa9e Qt9 QpE Qbk.
Import alignment.
Import QbC9 Qmg QjA Qi5 QaH QdP QtC Qct Qbz.

Import QMr QbG7 QZW Qci.
Import Qko QbLP QbQO QJ QaB Qdk QOw.
Import QLN QgD Qcq QOy Qabt QbLO Q0L.
Import QKc Qdh QdG QaG Qar Qgc.
Theorem retdata_lookup_frame {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
(forall i,(i=168 \/i=176) ->gas_cell t ev i=gas_cell s ev i) /\
(exists hp old fresh warm,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory t a=memory s a).
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,(i=168 \/i=176) ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i [->| ->];apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,(i=168 \/i=176) ->forall j,List.In j [144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i [->| ->] j [<-|[<-|[<-|[]]]] E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
assert(Sep:forall a,w2n a+8<=scratchStart ->forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply scratch_frame_slot_disjoint;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|lia]. }
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep);split;[intros i I;apply Keep;exact(Away i I)|].
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
exists hp,old,fresh,warm;split;[exact L|].
intros a A;apply Keep,Sep;pose proof(proj1 L)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 L) a A);lia.
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
split.
* intros i I;apply Keep;[right;rewrite(Off i I);change(w2n heap_limit)with scratchStart in Span;lia|exact(Away i I)].
* exists hp,old,fresh,warm;split;[exact L|].
intros a A;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 L) a A)as B.
apply Keep;[left;exact B|apply Sep;change(w2n hp<=scratchStart)in Hi;lia].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);lia) Run W)as(_ & Keys & _ & Keep).
split;[intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]|].
exists hp,old,fresh,warm;split;[exact Layout|].
intros a A;apply Keep.
* specialize(Disj a A);unfold overlaps_bytes in Disj;lia.
* apply(Sep a);[pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) a A);lia|cbn;auto].
Qed.
End Qb3A.

Module Qaf4.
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
Import QT QN QU Qaj QmE QY QaC Qau Qaq QaK Qao QaZ QQ QaF QaN QdG Qa9 Qfo Qi9 Qah QaW QgE QHz QaM Qa1 QaI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import QgH QaU Q2N Qo5 Qjp Qaj QHz Qat Qc7 QpI.
Import QZ Q0L Qeu Qae Qad.
Import Qcu Qa9e Qt9 QpE Qbk.
Import alignment.
Import QbC9 Qmg QjA Qi5 QaH QdP QtC Qct Qbz.

Import QMr QbG7 QZW Qci.
Import Qko QbLP QbQO QJ QaB Qdk QOw.
Import QLN QgD Qcq QOy Qabt QbLO Q0L.
Import QKc Qdh QdG QaG Qar Qgc.
Import Qb3A.
 
Theorem retdata_scratch_keep {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
forall a,scratchStart<=w2n a ->(forall j,List.In j [144;152;216] ->a<>(ev+n2w j)%w) ->memory t a=memory s a.
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
intros a Sa Away.
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & Keep);exact(Keep a Away).
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _ & _ & _ & Keep).
apply Keep;[right;change(w2n heap_limit)with scratchStart in Span;lia|exact Away].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp & old & fresh & warm & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(_ & _ & Hi & _);change(w2n hp<=scratchStart)in Hi.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);lia) Run W)as(_ & Keys & _ & Keep).
apply Keep;[right;lia|apply Away;cbn;auto].
Qed.

Import Qabt Qa9e.
Import alignment.
 
Theorem retdata_heap_facts {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
exists hs stop,heap_ptr_at s hs /\heap_ptr_at t stop /\aligned 3 stop /\w2n hs<=w2n stop<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Proof.
intros M Fr (Stack & Ix) Valid Run;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(Gl & _).
exists hp,hp;split;[exact Ptr|split;[unfold heap_ptr_at;rewrite Gl;exact Ptr|split;[exact Al|split;[lia|rewrite Gl;split;reflexivity]]]].
- destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia) Len Cap Grow Fit Run)as(Keys & Span & _).
exists hp,(grown_retdata_heap hp len);split;[exact Ptr|split;[unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity|split]].
* unfold grown_retdata_heap,heap_next;apply aligned_align.
* split;[lia|split;[now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE]].
+ destruct(valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2 & old2 & fresh2 & warm2 & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(Ptr2 & _ & Hi2 & _).
unfold heap_ptr_at in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len Cap (retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia) Run W)as(_ & Keys & _).
exists hp,hp;split;[exact Ptr|split;[unfold heap_ptr_at;rewrite Keys;exact Ptr|split;[exact Al|split;[lia|split;apply Keys]]]].
Qed.
End Qaf4.
