From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0026 ProofBatch0015 ProofBatch0005 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0037 ProofBatch0028 ProofBatch0034 ProofBatch0007 ProofBatch0033 ProofBatch0012 ProofBatch0038 ProofBatch0013 ProofBatch0001 ProofBatch0039 ProofBatch0035 ProofBatch0029 ProofBatch0019 ProofBatch0011 ProofBatch0025 ProofBatch0003 ProofBatch0008 ProofBatch0017 ProofBatch0020 ProofBatch0021 ProofBatch0010 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.

Module Qdah.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Definition half_count:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition halve_layer:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition combine_layer:=Dec(strlit "half")One half_count
(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq layer_loop halve_layer)).
Definition combine_layers:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))combine_layer.
Lemma layer_half_eval {F}(s:state 64 F) n:has_word s(strlit "cur")(n2w n) ->n<dimword 64 ->
eval s half_count=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn [half_count eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma combine_one_layer {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layer,s)=(None,t) ->
has_word t(strlit "cur")(n2w(n/2)) /\unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & V & Body & ->).
rewrite(layer_half_eval s n Nw ltac:(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia)) in V;injection V as <-.
destruct(normal_decl _ _ _ _ _ _ Body) as(val & z & [= <-] & SeqRun & ->).
destruct(seq_done _ _ _ _ SeqRun) as(mid & Inner & Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Half:has_word b(strlit "half")(n2w(n/2))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:has_word b(strlit "j")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_pair_layer b mid buf (n/2) size C B J Half ltac:(lia) Cap Room Inner) as Mem.
assert(Hm:has_word mid(strlit "half")(n2w(n/2))) by(unfold has_word;rewrite(framed_sound (strlit "half") layer_loop eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn [halve_layer evaluate_body eval loc] in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[apply leave_word;[discriminate|];apply leave_word;[discriminate|];apply bind_same|exact Mem].
Qed.
Theorem combine_layers_range {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layers,s)=(None,t) ->
unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\ memory x a=memory s a /\
exists i,i<=size /\has_word x(strlit "cur")(n2w i)).
assert(Init:P s) by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(normal_guarded_while P _ combine_layer eq_refl _ s t Init E).
intros x z w (Code & B & Mem & i & I & Curr) _ _ Run.
destruct(combine_one_layer (dec_clock x) z buf i size Code B Curr I Cap Room Run) as(K & W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") combine_layer eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End Qdah.

Module Qdai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Definition next_zero_hash:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition extend_root:=discard "sha256_pair"[loc "buf";next_zero_hash;loc "buf"].
Definition advance_depth:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq extend_root advance_depth).
Lemma merkle_extend_range {F}(s t:state 64 F) buf:code s=guest_table ->has_word s(strlit "buf")buf ->
w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P _ (Seq extend_root advance_depth) eq_refl _ s t (conj C(conj Buf eq_refl)) E).
intros x u w (Code & B & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Hash & D).
pose proof(sha_pair_call_frame (dec_clock x) z (loc "buf") next_zero_hash (loc "buf") buf Code B Fit Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") (Seq extend_root advance_depth) eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn [advance_depth evaluate_body] in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as <-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition deliver_root:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition release_merkle:=discard "heap_release"[loc "mark"].
Definition extension_tail:=Seq extend_loop(Seq deliver_root(Seq release_merkle(panLang.Return(panLang.Const(n2w 0))))).
Theorem merkle_extension_tail {F}(s t:state 64 F) buf out ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "out")out ->
w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(extension_tail,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/ w2n buf+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(seq_return_after extend_loop _ _ _ _ (fun x z v X=>byte_flow_sound extend_loop eq_refl x z _ X) E) as(u & Loop & Body).
destruct(returning_sequence deliver_root _ _ _ _ eq_refl Body) as(v & Copy & Rest).
destruct(returning_sequence release_merkle _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(merkle_extend_range s u buf C B Fit Loop) as W.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) as Cu.
pose proof(QdG.copy_call_range u v (loc "out")(loc "buf")(panLang.Const(n2w 32)) out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Room Copy) as V.
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) in L;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(last & StorePtr & End).
rewrite(return_zero_state _ _ _ End) in R;rewrite(return_zero_state _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn [evaluate_body] in StorePtr;destruct(eval _ _) in StorePtr;[destruct(is_valid_value _ _ _ _) in StorePtr|];try discriminate StorePtr;injection StorePtr as <-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End Qdai.

Module QbyT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qi3.
Definition pack_count_expr:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition pack_size_expr:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition pack_copy:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition pack_padding:=dynamic_clear(Op Add[loc "buf";loc "n"])(Op Sub[pack_size_expr;loc "n"]).
Definition pack_result:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma pack_count_eval {F}(s:state 64 F) n:has_word s(strlit "n")(n2w n) ->n+31<dimword 64 ->
eval s pack_count_expr=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn [pack_count_expr eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma pack_size_eval {F}(s:state 64 F) count:has_word s(strlit "count")(n2w count) ->
eval s pack_size_expr=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn [pack_size_expr eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition pack_tail:=Seq pack_copy(Seq pack_padding pack_result).
Lemma pack_tail_frame {F}(s t:state 64 F) buf n count ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "count")(n2w count) ->
n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->
evaluate(pack_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\unchanged_around_bytes s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(returning_sequence pack_copy _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence pack_padding _ _ _ _ eq_refl Rest) as(z & Pad & R).
pose proof(QdG.copy_call_range s u (loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia) ltac:(lia) Copy) as W.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Run & _ & Eq).
assert(L:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite L;exact Buf).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold has_word;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w)) by(exact(add_locals_eval u "buf" "n" buf (n2w n) Bu Nu)).
assert(Size:eval u(Op Sub[pack_size_expr;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn [eval extra.OPT_MMAP loc];rewrite(pack_size_eval u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w n)%w (count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) Addr Size
ltac:(lia) ltac:(rewrite End;lia) Pad) as(Lz & _ & P).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz;exact Bu).
assert(Kz:has_word z(strlit "count")(n2w count)) by(unfold has_word;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn [pack_result evaluate_body eval loc extra.OPT_MMAP] in R;rewrite Bz,Kz in R.
injection R as <- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a) by(rewrite End;lia);apply W;lia.
Qed.
Theorem pack_bytes_output {F}(s t:state 64 F) hp n ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")(n2w n) ->
n+63<dimword 64 ->evaluate(function_body guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\
w2n hp+count*32<=w2n(heap_next hp(n2w(count*32))) /\w2n(heap_next hp(n2w(count*32)))<=w2n heap_limit /\
unchanged_around_bytes s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One pack_count_expr(DecCall(strlit "buf")One(strlit "alloc")[pack_size_expr]pack_tail),s)=(Some(panSem.Return ret),t)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & V & Body & ->).
rewrite(pack_count_eval s n Nw ltac:(lia)) in V;injection V as <-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Count:has_word b(strlit "count")(n2w count)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(pack_size_eval b count Count) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(count*32)) val C eq_refl Call) as(p & Hp & Room & Ceiling & -> & Mem & _) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Round:n<=count*32<=n+31) by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(heap_next hp(n2w(count*32)))) as Limit.
destruct(pack_tail_frame u last hp n count ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Nu Ku ltac:(lia) ltac:(lia) ltac:(lia) Tail) as(R & W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End QbyT.

Module QbLf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import Qdah Qdai QbyT.
Definition finish_layers:=Dec(strlit "d")One(loc "dn")extension_tail.
Definition fold_layers:=Dec(strlit "cur")One(loc "size")(Seq combine_layers finish_layers).
Lemma merkle_fold_frame {F}(s t:state 64 F) buf out size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "out")out ->
1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(fold_layers,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & Val & Both & ->).
change(FLOOKUP(locals s)(strlit "size")=Some val) in Val;unfold has_word in Sz;rewrite Sz in Val;injection Val as <-.
destruct(seq_return_after combine_layers _ _ _ _ (fun x z v X=>byte_flow_sound combine_layers eq_refl x z _ X) Both) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Bb:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:has_word b(strlit "out")out) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:has_word b(strlit "cur")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(combine_layers_range b u buf size size C Bb Cur ltac:(lia) ltac:(lia) Fit Loop) as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish) as(depth & z & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x) in * end.
assert(Be:has_word e(strlit "buf")buf) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "buf")combine_layers eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:has_word e(strlit "out")out) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "out")combine_layers eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(merkle_extension_tail e z buf out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) Be Oe ltac:(lia) Room Tail) as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia) D)(W a S)).
Qed.
Definition scaled_chunk (x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma scaled_chunk_eval {F}(s:state 64 F) x n:eval s x=Some(ValWord(n2w n)) ->
eval s(scaled_chunk x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn [scaled_chunk eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition load_chunks:=discard "memcpy"[loc "buf";loc "p";scaled_chunk(loc "n")].
Definition zero_tail:=dynamic_clear(Op Add[loc "buf";scaled_chunk(loc "n")])(scaled_chunk(Op Sub[loc "size";loc "n"])).
Definition fill_then_fold:=Seq load_chunks(Seq zero_tail fold_layers).
Lemma filled_merkle_buffer {F}(s t:state 64 F) buf out n size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(fill_then_fold,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(returning_sequence load_chunks _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence zero_tail _ _ _ _ eq_refl Rest) as(z & Clear & Tail).
assert(Width:size*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
pose proof(QdG.copy_call_range s u (loc "buf")(loc "p")(scaled_chunk(loc "n")) buf (n*32) C B (scaled_chunk_eval s (loc "n") n Nw) ltac:(lia) ltac:(lia) Copy) as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) as Cu.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & Eq).
assert(Lu:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite Lu;exact B).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite Lu;exact Nw).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold has_word;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";scaled_chunk(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(indexed_eval u _ _ _ _ 32 Bu Nu);unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(scaled_chunk(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply scaled_chunk_eval;cbn [eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w(n*32))%w ((size-n)*32) Cu A Z ltac:(lia) ltac:(rewrite Off;lia) Clear) as(Lz & _ & V).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz,Lu;exact B).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite Lz,Lu;exact O).
assert(SzZ:has_word z(strlit "size")(n2w size)) by(unfold has_word;rewrite Lz,Lu;exact Sz).
pose proof(merkle_fold_frame z t buf out size ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu) Bz SzZ Oz Cap ltac:(lia) Room Tail) as Done.
intros a S D;rewrite(Done a S D),(V a) by(rewrite Off;lia);apply W;lia.
Qed.
End QbLf.

Module QaUu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Definition tree_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition tree_guard:=Cmp Lower tree_power(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition tree_loop:=While tree_guard tree_step.
Lemma tree_power_value {F}(s:state 64 F) i:has_word s(strlit "d")(n2w i) ->i<64 ->
eval s tree_power=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn [tree_power loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false) by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1 <? i)=false) by(apply N.ltb_ge;change( i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma tree_guard_value {F}(s:state 64 F) n i:n<=2^58 ->i<=58 ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->
eval s tree_guard=Some(ValWord(if 2^i <? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn [tree_guard eval loc];rewrite(tree_power_value s i D ltac:(lia)),Nw.
cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58) by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in *;lia);reflexivity.
Qed.
Lemma tree_width_loop {F}(s t:state 64 F) n i:n<=2^58 ->i<=58 ->(i=0 \/ 2^(i-1)<n) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->evaluate(tree_loop,s)=(None,t) ->
exists d,has_word t(strlit "d")(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> I Min Nw D E;rewrite evaluate_eqn in E;cbn [tree_loop evaluate_body] in E;rewrite(tree_guard_value s n i Bound I Nw D) in E.
destruct(N.ltb_spec (2^i)n) as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E;destruct(clock s=?0) eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step) in E;cbn [tree_step evaluate_body] in E;rewrite(increment_eval (dec_clock s) _ _ (n2w 1) D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _) in E;[|discriminate E].
change(evaluate(tree_loop,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t)) in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x) in * end.
apply(IH(clock u) ltac:(change(clock s-1<clock s);lia) u t (i+1) eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1) with i by lia;exact Less| | |exact E].
- unfold u,has_word;cbn [set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem merkle_log_width {F}(s t:state 64 F) n ret:n<=2^58 ->has_word s(strlit "n")(n2w n) ->
evaluate(function_body guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & [= <-] & Body & ->).
destruct(seq_return_after tree_loop _ _ _ _ (fun a b v X=>byte_flow_sound tree_loop eq_refl a b _ X) Body) as(u & Loop & R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "d")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(tree_width_loop b u n 0 Fit ltac:(lia) (or_introl eq_refl) Nb Db Loop) as(d & Du & Top & Size & Min).
rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;rewrite Du in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists d;auto.
Qed.
End QaUu.

Module QayL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Definition width_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition allocate_chunks:=DecCall(strlit "buf")One(strlit "alloc")[scaled_chunk(loc "size")]fill_then_fold.
Definition reserve_layers:=Dec(strlit "size")One width_power allocate_chunks.
Definition new_merkle_frame {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma reserve_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(reserve_layers,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Size & Body & ->).
assert(Pow:eval s width_power=Some(ValWord(n2w(2^d)))).
{ cbn [width_power eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false) by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as <-;set(size:=2^d) in *.
assert(Cap:1<=size<=2^58) by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Sz:has_word b(strlit "size")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(scaled_chunk_eval b (loc "size")size Sz) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(size*32)) val C eq_refl Call) as(base & Ptr & Space & Limit & -> & Mem & _) end.
change(heap_ptr_at s base) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:has_word u(strlit "out")out) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(heap_next hp(n2w(size*32)))) as Dim.
pose proof(filled_merkle_buffer u last hp out n size ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Su Nu Ou Cap Nfit ltac:(lia) Room Tail) as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a (or_introl P) Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End QayL.

Module Qdaj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Lemma returning_read_binding {F}(s t:state 64 F) k f args tail ret (post:panSem.v 64->Prop):
code s=guest_table ->arithmetic_reader 2 f=true ->
(forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->
evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->
exists val (b fin:state 64 F),post val /\code b=guest_table /\locals b=locals s |+(k,val) /\
memory_globals b=memory_globals s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Call & Tail & ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call) as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 2 f Read vs pc ls sh L en z _ C Call) as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition merkle_n_guard:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition copy_zero_hash:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");scaled_chunk(loc "target")];panLang.Const(n2w 32)].
Definition zero_root:=Seq copy_zero_hash(panLang.Return(panLang.Const(n2w 0))).
Definition mark_layers:=DecCall(strlit "mark")One(strlit "heap_mark")[]reserve_layers.
Definition choose_merkle:=Seq(If merkle_n_guard zero_root panLang.Skip) mark_layers.
Lemma chosen_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(choose_merkle,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(return_path_split _ zero_root _ s t ret eq_refl E) as[Copy|Mark].
- destruct(returning_sequence copy_zero_hash _ _ _ _ eq_refl Copy) as(u & W & R).
rewrite(return_zero_state _ _ _ R);intros a _ Outside;refine(QdG.copy_call_range s u (loc "out") _ (panLang.Const(n2w 32)) out 32 C O eq_refl ltac:(vm_compute;reflexivity) Room W a Outside).
- destruct(returning_read_binding s t (strlit "mark")(strlit "heap_mark")[] reserve_layers ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) Mark) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(reserve_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail) as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qdaj.

Module QaBm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Import Qdaj.
Definition choose_capacity:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]choose_merkle.
Definition leaf_depth:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]choose_capacity.
Definition count_depth n (v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58 /\n<=2^d.
Lemma depth_call {F}(s:state 64 F) n vs pc ls sh ret z:code s=guest_table ->
has_word s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->
lookup_code guest_table(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->count_depth n ret.
Proof.
intros C Nw Cap Args L Run;cbn [extra.OPT_MMAP eval loc] in Args;rewrite Nw in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ceil_log2")=Some([(strlit "n",One)],(function_body guestFn_ceil_log2,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(merkle_log_width en z n ret Cap eq_refl Run) as(d & Val & Size & Low & _) end.
exists d;auto.
Qed.
Lemma merkle_capacity_frame {F}(s t:state 64 F) hp out n d ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->
n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(choose_capacity,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(returning_read_binding s t (strlit "target")(strlit "max")[loc "dl";loc "dn"] choose_merkle ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(chosen_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma merkle_leaf_depth_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(leaf_depth,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dn")(strlit "ceil_log2")[loc "n"] choose_capacity ret (count_depth n) C
ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound) E) as(v & b & fin & (d & -> & Top & Low) & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_capacity_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem merkleize_output_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dl")(strlit "ceil_log2")[loc "limit"] leaf_depth ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(merkle_leaf_depth_frame b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaBm.

Module Qaug.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Example post_decoder_floor_checks:
excludes_site mem_init_mark after_memory_init after_decode=true /\
check_marks [] after_decode=true /\writes_other_heap after_decode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F) p low:code c=guest_table ->
allocated_through low(globals c) ->reached after_decode c p u ->transaction_array_mark p=true ->
allocated_through low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit & Marks & Pure).
refine(runtime_heap_floor after_decode c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_decode c q y C NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->heap_ptr_at u array ->
exists d c base,reached QG.entry_call(set_clock k s0) input_call d /\evaluate(input_call,d)=(None,c) /\
reached after_decode c p u /\ heap_ptr_at d base /\ let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word c(strlit "si")si /\memory c si=panSem.Word(heap_next si(n2w 96)) /\
memory c(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n array /\
w2n si+96<=w2n array /\w2n(heap_next si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark) as(d & c & At & Run & Suffix).
destruct(installed_decoder_beneficiary input ctxt s0 k d c D At Run) as(base & Ptr & Local & Obj & Raw & Gap).
destruct(installed_decoder_reservation input ctxt s0 k d c D At Run) as(other & Ptr2 & Floor).
unfold heap_ptr_at in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as <-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At))) as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark) as(hp & H & Bound & _).
unfold heap_ptr_at in Arr;rewrite Arr in H;injection H as <-.
unfold decoded_object_end in Bound;apply N.max_lub_iff in Bound as(B1 & B2);unfold input_heap_floor in B2.
exists d,c,base;repeat split;assumption || lia.
Qed.
End Qaug.

Module QaBQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaqr Qaq8 QabX QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Definition merkle_site:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(excluded_entry merkle_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma merkle_call_frame {F}(s t:state 64 F) data count limit dest hp out n:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->
eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(function_body guestFn_merkleize,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(merkleize_output_frame en z hp out n rv C H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaBQ.

Module QasP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call verify_call.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F) p si low:
mapped c ->has_word c(strlit "si")si ->allocated_through low(globals c) ->
reached after_decode c p u ->transaction_array_mark p=true ->
exists h t root,has_word h(strlit "si")si /\has_word h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\heap_ptr_at h(heap_next root(n2w 32)) /\w2n root+32<=w2n(heap_next root(n2w 32)) /\
w2n(heap_next root(n2w 32))<=w2n heap_limit /\reached after_decode c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached verify_call t p u.
Proof.
intros M Si (root & Ptr & Low & Fit) Path Mark;pose proof(proj1 M) as C.
destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold after_decode in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl) as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(excluded_reach _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick) end.
injection Args as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(heap_alloc_return st z (n2w 32) v C eq_refl Run) as(r & Hp & Room & Ceiling & -> & Mem & G) end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r)) in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(heap_next root(n2w 32))) in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st) in * end.
assert(Here:reached after_decode c hash_then_verify h) by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u) in Tail.
assert(Ch:code h=guest_table) by exact(path_code _ _ C _ _ Here).
destruct(reach_first _ _ _ _ Tail) as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(excluded_reach _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply bind_same|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QasP.

Module QaCn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR.
Import QaZ Qalv QaCV Qi3.
Definition progressive_position {F}(s:state 64 F) base n k x:=
fields s base(n2w k)(n2w(4^k)) /\has_word s off(n2w x) /\has_word s(strlit "n")(n2w n) /\
4^k=3*x+1 /\ k<=17 /\ x<=4*n+1.
Lemma progressive_active n k x:n<=2^32 ->4^k=3*x+1 ->x<n -> k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17) as[L|H];[exact L|].
assert(P:4^17<=4^k) by(apply N.pow_le_mono_r;lia).
change(4^17) with 17179869184 in P;change(2^32) with 4294967296 in Cap;lia.
Qed.
Lemma bump_position {F}(s t:state 64 F) base n k x:n<=2^32 ->x<n ->progressive_position s base n k x ->
evaluate(bump,s)=(None,t) ->progressive_position t base n (k+1)(x+4^k).
Proof.
intros Cap Inside (Fields & Off & Nw & Rel & Top & Bound) E;pose proof(bump_fields s t _ _ _ Fields E) as New.
assert(K:k<17) by(exact(progressive_active n k x Cap Rel Inside)).
destruct Fields as(B & Key & Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2) with 4;change(4^1) with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off (Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as(a & First & Tail);destruct(local_assignment _ _ _ _ First) as(val & V & L).
change(eval s(add_locals "off" "size")=Some val) in V;rewrite(add_locals_eval s "off" "size" (n2w x)(n2w(4^k)) Off Size),word_add_n2w in V;injection V as <-.
split;[exact New|];split.
- unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound off p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "n") p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1) with 4;repeat split;lia.
Qed.
Lemma progressive_position_locals {F}(s t:state 64 F) base n k x:
(forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
progressive_position s base n k x ->progressive_position t base n k x.
Proof.
intros L(Fs & X & Nw & Rest);split;[exact(fields_at_lookup _ _ _ _ _ L Fs)|];unfold has_word;rewrite !L by discriminate;auto.
Qed.
Lemma count_within_remaining {F}(s t:state 64 F) width rem:
has_word s szname(n2w width) ->has_word s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->
evaluate(count_guard,s)=(None,t) ->exists take,has_word t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower (Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem) as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct(local_assignment _ _ _ _ E) as(v & V & Bind);change(has_word s szname(n2w width)) in S.
change(FLOOKUP(locals s)szname=Some v) in V;unfold has_word in S;rewrite S in V;injection V as <-.
exists width;split;[unfold has_word;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite evaluate_eqn in E;injection E as <-;exists rem;split;[exact C|lia].
Qed.
End QaCn.

Module Qdak.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaqr Qaq8 QabX QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Lemma build_loop_merkle_floor {F}(s u:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached build_loop s subtree u ->allocated_through low(globals u).
Proof.
intros C Floor Path;refine(runtime_heap_floor build_loop s low C _ merkle_site merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) build_loop s q z C eq_refl Site) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
Lemma subtree_build_frame {F}(origin s t:state 64 F) rootsbuf n k x a:
mapped origin ->allocated_through(w2n a+8)(globals origin) ->reached build_loop origin build_body s ->
n<=2^32 ->x<n ->progressive_position s rootsbuf n k x ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->
evaluate(build_body,s)=(None,t) ->
progressive_position t rootsbuf n (k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct Pos as(Fs & X & Nw & Rel & Top & Bound);pose proof(progressive_active n k x Cap Rel Inside) as Active.
assert(NatFit:n<dimword 64 /\x<dimword 64 /\4^k<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
rewrite build_shape in E,Site;destruct(normal_decl _ _ _ _ _ _ E) as(count & fin & Val & Run & ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count) in Val;cbn [eval loc extra.OPT_MMAP] in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count) in Val;rewrite <-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s) in *.
assert(At:reached build_loop origin (Seq count_guard(Seq subtree bump)) b) by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(seq_done _ _ _ _ Run) as(u & Guard & Pair);destruct(seq_done _ _ _ _ Pair) as(v & Merkle & Bump).
assert(Bpos:progressive_position b rootsbuf n k x).
{ apply(progressive_position_locals s);[intros key Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:has_word b cnt(n2w(n-x))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clamp_count b u Guard) as(sz & _ & Keep & _);pose proof(progressive_position_locals b u _ _ _ _ Keep Bpos) as Upos.
destruct(count_within_remaining b u (4^k)(n-x) (proj2(proj2(proj1 Bpos))) Kc ltac:(lia) ltac:(lia) Guard) as(take & Take & Fits).
assert(Here:reached build_loop origin subtree u) by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(build_loop_merkle_floor origin u _ (proj1 M) Floor Here) as(hp & Heap & Low & High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(indexed_eval u _ _ _ _ 32 (proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32) by(apply frame_slot_offset;lia).
pose proof(merkle_call_frame u v build_ptr (Var Local cnt)(Var Local szname)slot_expr hp (rootsbuf+n2w(k*32))%w take (path_code _ _ (proj1 M) _ _ Here)
Heap High Addr Take ltac:(change(2^58) with 288230376151711744;change(2^32) with 4294967296 in Cap;lia) ltac:(rewrite Slot;lia) Merkle) as MerkleFrame.
pose proof(proj1(discard_done _ _ _ _ Merkle)) as Lu.
assert(Vpos:progressive_position v rootsbuf n k x) by(apply(progressive_position_locals u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(bump_position v fin rootsbuf n k x Cap Inside Vpos Bump) as Final.
split.
- eapply(progressive_position_locals fin);[intros key Ne;apply leave_other_local;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) bump eq_refl v fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(path_code _ _ (proj1 M) _ _ Here)) Bump) as Db.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) count_guard eq_refl b u _ (proj1 Ms) Guard) as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w) by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low (or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End Qdak.

Module Qdal.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaqr Qaq8 QabX QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import Qdak.
Theorem progressive_build_frame {F}(s t:state 64 F) rootsbuf n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->progressive_position s rootsbuf n 0 0 ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(build_loop,s)=(None,t) ->
memory t a=memory s a /\exists k x,progressive_position t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached build_loop s build_loop st ->progressive_position st rootsbuf n k x ->
evaluate(build_loop,st)=(None,t) ->memory t a=memory st a /\exists k2 x2,progressive_position t rootsbuf n k2 x2).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st k x <- Site Inv E.
change(evaluate(While outer_guard build_body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st outer_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On.
2:{ injection E as <-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(build_body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound build_body eq_refl _ _ _ Step) as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off (loc "n") w G Nz) as(i & hi & X & Nw & Less).
destruct Inv as(Fs & Ix & Nn & Equation & K & B).
unfold has_word in X,Ix;rewrite Ix in X;injection X as <-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi)) in Nw;unfold has_word in Nn;rewrite Nn in Nw;injection Nw as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia).
assert(BodyAt:reached build_loop s build_body(dec_clock st)) by(eapply reached_child;[exact Site|apply(while_body_run outer_guard build_body st w G Nz Time)]).
assert(Pos:progressive_position (dec_clock st) rootsbuf n k x) by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(subtree_build_frame s (dec_clock st) z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step) as(Next & Cell).
assert(Back:reached build_loop s build_loop z) by(eapply reached_child;[exact Site|apply(while_next_run outer_guard build_body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
destruct(IH(clock z) ltac:(lia) z (k+1)(x+4^k) eq_refl Back Next E) as(End & Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A (clock s) s 0 0 eq_refl (reached_root _ _) Init Run).
Qed.
End Qdal.

Module QapU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaqr Qaq8 QabX QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Definition payload_root_merge:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition release_payload_mark:=discard "heap_release"[loc "mark"].
Definition finish_payload_root:=Seq payload_root_merge(Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0)))).


Lemma release_mark_memory {F}(s t:state 64 F):code s=guest_table ->
evaluate(release_payload_mark,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite C in L;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;destruct(eval _ _) in Store;[destruct(is_valid_value _ _ _ _) in Store|];try discriminate Store;injection Store as <-;reflexivity.
Qed.
End QapU.

Module Qdam.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qa3K QawR Qi3.

Import QbLf QaUu QbyT.
Import QayL.
Import QsG Qalv Qazc QaCV QapU.
Definition accumulator_fold:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition accumulator_clear:=dynamic_clear(loc "acc")(panLang.Const(n2w 32)).
Definition accumulator_copy:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma accumulator_fold_range {F}(s t:state 64 F) acc:code s=guest_table ->has_word s(strlit "acc")acc ->
w2n acc+32<=dimword 64 ->evaluate(fold_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "acc")acc /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P fold_guard (Seq(subtract_one kname) accumulator_fold) eq_refl _ s t (conj Code(conj Ac eq_refl)) E).
intros x u w (C & A & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Dec & Hash).
assert(Az:has_word z(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")(subtract_one kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C) as Cz.
pose proof(sha_pair_call_frame z u slot_expr (loc "acc")(loc "acc") acc Cz Az Room Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(subtract_one kname)eq_refl (dec_clock x) z None C Dec) as Data;
exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem progressive_finish_frame {F}(s t:state 64 F) acc out ret:code s=guest_table ->
has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(finish_tree,s)=(Some(panSem.Return ret),t) ->forall a,
(w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(returning_sequence accumulator_clear _ _ _ _ eq_refl E) as(u & Clear & R1).
destruct(seq_return_after fold_loop _ _ _ _ (fun x z v X=>byte_flow_sound fold_loop eq_refl x z _ X) R1) as(v & Fold & R2).
destruct(returning_sequence accumulator_copy _ _ _ _ eq_refl R2) as(z & Copy & R3).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl R3) as(end_ & Rel & R).
destruct(dynamic_clear_range s u (loc "acc")(panLang.Const(n2w 32)) acc 32 C A eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(L & _ & W1).
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu) as Cv.
pose proof(accumulator_fold_range u v acc Cu Au Fit Fold) as W2.
assert(Ov:has_word v(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out") fold_loop eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(QdG.copy_call_range v z (loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity) Room Copy) as W3.
intros a S D;rewrite(return_zero_state _ _ _ R);change(memory end_ a=memory s a);rewrite(release_mark_memory z end_ (eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv) Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End Qdam.

Module Qaq9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Lemma hash_allocate_binding {F}(s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma hash_mark_binding {F}(s t:state 64 F) tail hp ret:
mapped s ->heap_ptr_at s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qaq9.

Module QaEJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaqr Qaq8 QabX QakI QaBl.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import Qdal Qdam Qaq9 QayL.
Definition start_progressive:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0))
(Dec szname One(panLang.Const(n2w 1))(Seq build_loop finish_tree))).
Lemma progressive_initialized_frame {F}(s t:state 64 F) rootsbuf acc out hp n ret:
mapped s ->has_word s roots rootsbuf ->has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<=2^32 ->
w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->
evaluate(start_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v1 & f1 & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(v2 & f2 & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(v3 & f3 & [= <-] & R3 & ->).
destruct(seq_return_after build_loop _ _ _ _ (fun x z v X=>byte_flow_sound build_loop eq_refl x z _ X) R3) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Init:progressive_position b rootsbuf n 0 0).
{ unfold progressive_position,fields;repeat split;try lia;unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B ||exact Nw ||reflexivity. }
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp) as Dim.
pose proof(progressive_finish_frame u f3 acc out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M)) Au Ou ltac:(lia) Room Finish) as Done.
intros a Old Outside.
assert(Floor:allocated_through(w2n a+8)(globals b)) by(exists hp;split;[exact Heap|lia]).
destruct(progressive_build_frame b u rootsbuf n a M Floor Cap Init Old ltac:(lia) Loop) as(Keep & _).
assert(Below:w2n a+8<=w2n acc) by lia;change(memory f3 a=memory s a);rewrite(Done a (or_introl Below) Outside);exact Keep.
Qed.
Definition allocate_acc:=DecCall(strlit "acc") One(strlit "alloc")[panLang.Const(n2w 32)]start_progressive.
Definition roots_bytes:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition allocate_roots:=DecCall roots One(strlit "alloc")[roots_bytes]allocate_acc.
Theorem progressive_output_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t allocate_roots hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin roots roots_bytes allocate_acc 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & f & Mc & Lc & MemC & Hc & Size & Lim & Body & EndC).
set(acc:=heap_next hp(n2w 768)) in *.
destruct(hash_allocate_binding c f (strlit "acc")(panLang.Const(n2w 32))start_progressive 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity) eq_refl Body)
as(d & last & Md & Ld & MemD & Hd & AcRoom & Hi & Tail & EndD).
assert(Rd:has_word d roots hp) by(unfold has_word;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:has_word d(strlit "acc")acc) by(unfold has_word;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:has_word d(strlit "out")out) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:has_word d(strlit "n")(n2w n)) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(progressive_initialized_frame d last hp acc out (heap_next acc(n2w 32)) n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail) as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaEJ.

Module Qci4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QbyT QaVj Qaq8 Qaqr QabX.
Definition bind_packed tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma returned_packed_chunks {F}(s t:state 64 F) tail hp n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(bind_packed tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F),mapped b /\
locals b=locals s |+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\
allocated_through(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Run & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "n")=Some(ValWord(n2w n))) in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_pack_bytes,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ne:has_word en(strlit "n")(n2w n)) by(unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(pack_bytes_output en z hp n val (proj1 M) H Fit Ne ltac:(change(2^32) with 4294967296 in Cap;change(dimword 64) with 18446744073709551616;lia) Run) as(-> & _ & _ & W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(mapped_preserved _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(credit_check_sound _ (unrelated_heap_floor _) decoder_heap_leaf (decoder_heap_leaf_sound _) (function_body guestFn_pack_bytes) ltac:(vm_compute;reflexivity) en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_ & Entries & _);exact(run_keeps_key _ _ Entries (function_body guestFn_pack_bytes,en)(proj1 M) eq_refl _ _ Run).
Qed.
End Qci4.

Module QcuV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import QakI QaBl.
Import QaBm QayL QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QbyT QaVj Qaq8 Qaqr QabX.
Import Qci4 Qaq9.
Definition marked_pack tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](bind_packed tail).
Definition packed_part i:exp 64:=RField i(loc "pk").
Lemma marked_pack_prefix {F}(s t:state 64 F) tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "out")out ->n<=2^32 ->
evaluate(marked_pack tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F) next,mapped b /\w2n hp<=w2n next<=w2n heap_limit /\heap_ptr_at b next /\
eval b(packed_part 1)=Some(ValWord(n2w count)) /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(hash_mark_binding s t (bind_packed tail) hp ret M H E) as(c & last & Mc & L & Data & Pack & End).
assert(Hc:heap_ptr_at c hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(returned_packed_chunks c last tail hp n ret Mc Hc Fit Nc Cap Pack) as(b & fin & Mb & Lb & (next & Hn & Size) & Sc & W & Body & End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn [packed_part eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
Qed.
End QcuV.

Module QaFM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QaEJ QayL QaBl Qaqr.
Import Qayx QcuV Qci4 Qazc QapU.
Definition packed_merge limit:=discard "merkleize"[packed_part 0;packed_part 1;limit;loc "out"].
Definition release_return:=Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0))).
Lemma packed_merge_frame {F}(s t:state 64 F) limit tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(marked_pack(Seq(packed_merge limit)tail),s)=(Some(panSem.Return ret),t) ->
exists (u fin:state 64 F),mapped u /\has_word u(strlit "out")out /\has_word u(strlit "n")(n2w n) /\
FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
new_merkle_frame s u hp out /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(marked_pack_prefix s t _ hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & Nb & Sc & Tmp & Body & End).
destruct(returning_sequence (packed_merge limit) _ _ _ _ eq_refl Body) as(u & Merge & Tail).
pose proof(merkle_call_frame b u (packed_part 0)(packed_part 1)limit(loc "out") next out ((n+31)/32)
(proj1 Mb) Hn (proj2 Range) Ob Count ltac:(change(2^32) with 4294967296 in Cap;change(2^58) with 288230376151711744;lia) Room Merge) as W.
pose proof(proj1(discard_done _ _ _ _ Merge)) as L.
exists u,fin;split;[exact(mapped_preserved _ _ _ _ Merge Mb)|];split;[unfold has_word;rewrite L;exact Ob|];split;[unfold has_word;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (packed_merge limit,b)(proj1 Mb) eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia) Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem byte_vector_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32) as[Small|Large].
- intros a _ Outside;exact(short_vector_output s t n out ret (proj1 M) O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(padded_chunk(loc "n"))panLang.Skip)long_vector,s)=(Some(panSem.Return ret),t)) in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn [chunk_guard eval loc];rewrite Nw;cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64)) with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
assert(B:(32 <? n)=true) by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
destruct(packed_merge_frame s t (packed_part 1) release_return hp out n ret M H Fit O Nw Cap Room E) as(u & fin & Mu & _ & _ & _ & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R).
intros a Old Outside;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old Outside).
Qed.
End QaFM.

Module QaHR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx QaFM Qazc QayL.
Lemma hash_u64_call {F}(s t:state 64 F) src dest out:code s=guest_table ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(function_body guestFn_htr_u64_at,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(htr_u64_output en z out rv C _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma hash_vector_call {F}(s t:state 64 F) src byte_count dest hp out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s byte_count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;byte_count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_bytes_vector,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(byte_vector_frame en z hp out n rv M H Fit _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition chunk_offset (width:N)(dst:exp 64):=match fixed_offset(strlit "ch")dst with Some off=>off+32<=?width |None=>false end.
Lemma chunk_address {F}(s:state 64 F) (ptr a:word 64) width e:has_word s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->
w2n a+8<=w2n ptr ->chunk_offset width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst /\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold chunk_offset;destruct(fixed_offset _ _) as[k|] eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(fixed_address _ _ _ _ _ K Ch)|rewrite frame_slot_offset by lia;lia].
Qed.
End QaHR.

Module QaxC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Inductive hash_field:=WordField (src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition emit_field op:=match op with
|WordField src dst=>discard "htr_u64_at"[src;dst]
|VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst]
|CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)] end.
Definition field_fits width op:=match op with
|WordField _ dst|CopyField _ dst=>chunk_offset width dst
|VectorField _ len dst=>(w2n len<=?2^32) &&chunk_offset width dst end.
Definition fixed_field_mark p:=invokes_name(strlit "htr_u64_at")p || invokes_name(strlit "htr_bytes_vector")p ||
invokes_name(strlit "memcpy")p || merkle_site p.
Example field_writers_excluded:forallb(excluded_entry fixed_field_mark Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:fixed_field_mark(emit_field op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F) hp ch a width op:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->
field_fits width op=true ->evaluate(emit_field op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn [field_fits];intros Good E.
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit);exact(hash_u64_call s t src dst p (proj1 M) D Fit E a (or_introl Below)).
- apply andb_true_iff in Good as(Cap & Offset);apply N.leb_le in Cap;destruct(chunk_address s ch a width dst Ch Room Old Offset) as(p & D & Below & Fit).
exact(hash_vector_call s t src (panLang.Const len) dst hp p (w2n len) M H Limit D ltac:(rewrite n2w_w2n;reflexivity) Cap Fit E a Heap (or_introl Below)).
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit).
exact(QdG.copy_call_range s t dst src (panLang.Const(n2w 32)) p 32 (proj1 M) D eq_refl ltac:(vm_compute;reflexivity) Fit E a (or_introl Below)).
Qed.
Definition fixed_record_merge slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots (ops:list hash_field):prog 64:=match ops with
|[]=>Seq(fixed_record_merge slots)release_return|op::xs=>Seq(emit_field op)(emit_fields slots xs) end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with
|Seq(panLang.Call _ f args)q=>
if bool_decide(f=strlit "htr_u64_at") then match args with [src;dst]=>WordField src dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "htr_bytes_vector") then match args with [src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "memcpy") then match args with [dst;src;_]=>CopyField src dst::quote_fields q|_=>[] end else []
|_=>[] end.
Definition fixed_record_program slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition installed_fields(p:prog 64):=match p with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>quote_fields q|_=>[] end.
Definition fixed_record_checked slots p:=let ops:=installed_fields p in
p=fixed_record_program slots ops /\forallb(field_fits(slots*32))ops=true /\
check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
End QaxC.

Module QaHS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Definition reserve_hash_record key (size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[size]tail).
Lemma reached_hash_buffer {F}(s t:state 64 F) key size tail hp out bytes ret:key<>strlit "out" ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\has_word b(strlit "out")out /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence || exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaHS.

Module QaJe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Lemma checked_fields_frame {F} root(start:state 64 F) a ch out slots:
mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->
w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall call s,reached root start call s ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals s)) ->
forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->
reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(returning_sequence (fixed_record_merge slots) _ _ _ _ eq_refl E) as(u & Merge & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Rel & R).
assert(Here:reached root start(fixed_record_merge slots)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl) as(hp & H & Low & Hi);pose proof(path_code _ _ (proj1 M) _ _ Here) as C.
pose proof(merkle_call_frame s u (loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out") hp out slots C H Hi O eq_refl Cap Fit Merge) as W.
rewrite(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Merge)C) Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test & Next).
assert(Fall:Qcu.falls_through(emit_field op)=true) by(destruct op;reflexivity).
destruct(returning_sequence (emit_field op) _ _ _ _ Fall E) as(u & Field & Tail).
assert(Here:reached root start(emit_field op)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here (field_observed op)) as(hp & H & Low & Hi).
pose proof(field_frame s u hp ch a (slots*32) op (path_mapped _ _ _ _ M Here) H Hi Low Ch Room Old Test Field) as W.
assert(L:locals u=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u) by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) At Tail);exact W.
Qed.
Definition record_hash_contract (p:prog 64):=forall F(s t:state 64 F) hp out ret,mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Theorem checked_record_sound slots p:slots<=2^58 ->fixed_record_checked slots p ->record_hash_contract p.
Proof.
intros Cap (Shape & Fields & Marks & Pure & NoInit) F s t hp out ret M H Fit O Room E;set(ops:=installed_fields p) in *.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(reached_hash_buffer s t (strlit "ch") _ (emit_fields slots ops) hp out (slots*32) ret ltac:(discriminate) M H Fit O
ltac:(change(2^58) with 288230376151711744 in Cap;change(dimword 64) with 18446744073709551616;lia) Size E) as(b & fin & Site & Ch & Ob & CellsFit & Mem & Tail & End).
change(reached(fixed_record_program slots ops)s(emit_fields slots ops)b) in Site;rewrite <-Shape in Site.
intros a Old Outside;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(runtime_heap_floor p s _ (proj1 M) _ fixed_field_mark field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) p s q y (proj1 M) NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
rewrite End,(checked_fields_frame p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
Qed.
End QaJe.

Module QaJV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Theorem withdrawal_hash_frame:record_hash_contract(function_body guestFn_htr_withdrawal).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem deposit_hash_frame:record_hash_contract(function_body guestFn_htr_deposit).
Proof. apply(checked_record_sound 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem wdreq_hash_frame:record_hash_contract(function_body guestFn_htr_wdreq).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem cons_hash_frame:record_hash_contract(function_body guestFn_htr_cons).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bdep_hash_frame:record_hash_contract(function_body guestFn_htr_bdep).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bexit_hash_frame:record_hash_contract(function_body guestFn_htr_bexit).
Proof. apply(checked_record_sound 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
End QaJV.

Module QazP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Lemma checked_record_call {F}(s t:state 64 F) f key body src dst hp out:
FLOOKUP guest_table(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->
record_hash_contract body ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma installed_record_call {F}(s t:state 64 F) f src dst hp out:
List.In f ["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(checked_record_call s t _ (strlit "w") (function_body guestFn_htr_withdrawal) src dst hp out);[vm_compute;reflexivity|exact withdrawal_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_deposit) src dst hp out);[vm_compute;reflexivity|exact deposit_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_wdreq) src dst hp out);[vm_compute;reflexivity|exact wdreq_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_cons) src dst hp out);[vm_compute;reflexivity|exact cons_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bdep) src dst hp out);[vm_compute;reflexivity|exact bdep_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bexit) src dst hp out);[vm_compute;reflexivity|exact bexit_hash_frame].
Qed.
End QazP.

Module QazQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Definition request_source:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition request_destination:=indexed_address(strlit "roots")(strlit "i")32.
Definition request_choice (c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c))))
(discard(snd c)[request_source;request_destination])panLang.Skip.
Definition request_choices:list (N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition request_increment:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with []=>request_increment|c::rest=>Seq(request_choice c)(request_dispatch rest) end.
Definition request_guard:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While request_guard(request_dispatch request_choices).


Definition request_choice_site(p:prog 64):=existsb(fun c=>bool_decide(p=request_choice c))request_choices.
Lemma request_choice_observed c:In c request_choices ->request_choice_site(request_choice c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma request_choice_frame {F}(s t:state 64 F) c roots i n hp a:
In c request_choices ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->
w2n a+8<=w2n roots ->evaluate(request_choice c,s)=(None,t) ->locals t=locals s /\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(indexed_word roots i 32)=w2n roots+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(discard_done _ _ _ _ Call))|].
apply(installed_record_call s t (snd c) request_source request_destination hp (indexed_word roots i 32) Name M H Hi
(indexed_eval _ _ _ _ _ _ R I) ltac:(rewrite Addr;lia) Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;auto.
Qed.
Lemma request_dispatch_frame {F} root(start:state 64 F) a roots i n:
mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p s,reached root start p s ->request_choice_site p=true ->allocated_through(w2n a+8)(globals s)) ->
forall cs, incl cs request_choices ->forall s t, reached root start(request_dispatch cs)s ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->
exists u,reached root start request_increment u /\locals u=locals s /\memory u a=memory s a /\evaluate(request_increment,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(seq_done _ _ _ _ E) as(u & Choice & Tail).
assert(At:reached root start(request_choice c)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c request_choices) by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(request_choice_observed _ Member)) as(hp & H & Old & Hi).
destruct(request_choice_frame s u c roots i n hp a Member (path_mapped _ _ _ _ M At) H Hi Old R I Less Room Below Choice) as(L & W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X) u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact I) Tail) as(v & Last & Ls & Cell & Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
Qed.
End QazQ.

Module QbaT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Lemma request_guard_bound {F}(s:state 64 F) j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->eval s request_guard=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [request_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
Theorem request_hash_loop_frame {F} root(start s t:state 64 F) roots n a:
mapped start ->reached root start request_hash_loop s ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p st,reached root start p st ->request_choice_site p=true ->allocated_through(w2n a+8)(globals st)) ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->
has_word st(strlit "roots")roots ->has_word st(strlit "i")(n2w j) ->has_word st(strlit "n")(n2w n) ->
evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st request_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch request_choices) in *;destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body eq_refl _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(request_guard_bound st j n w Le Bound Is Ns G Nz) as Less.
assert(Here:reached root start body(dec_clock st)) by(eapply reached_child;[exact At|apply(while_body_run request_guard body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia]).
destruct(request_dispatch_frame root start a roots (n2w j) n Map ltac:(rewrite Bits;exact Less) Room Old Floor request_choices
(fun _ P=>P) (dec_clock st) z Here Rs Is Step) as(u & _ & _ & Cell & Bump).
destruct(assignment_state _ _ _ _ Bump) as(x & V & Z);assert(W:memory z a=memory st a) by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z) by(eapply reached_child;[exact At|apply(while_next_run request_guard body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(nested_stride_sound(strlit "roots")body 0 eq_refl (dec_clock st) roots Rs) as R2;
pose proof(nested_stride_sound(strlit "n")body 0 eq_refl (dec_clock st) (n2w n) Ns) as N2;
pose proof(nested_stride_sound(strlit "i")body 1 eq_refl (dec_clock st) (n2w j) Is) as I2;
rewrite Step,(proj1 WORD_ADD_0) in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z) ltac:(lia) z (j+1) eq_refl ltac:(lia) Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia) Site R I Nw Run).
Qed.
End QbaT.

Module QaNe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QbaT.
Definition guarded_record_site(p:prog 64):=match p with
|If _ (panLang.Call _ f _) _=>existsb(fun c=>bool_decide(f=strlit(snd c)))request_choices
|_=>false end.
Lemma guarded_record_observed p:request_choice_site p=true ->guarded_record_site p=true.
Proof. intros Check;apply existsb_exists in Check as(c & Member & Eq);apply bool_decide_spec in Eq;subst p;
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(excluded_entry guarded_record_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem installed_request_loop_preserves {F}(s t:state 64 F) roots n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(request_hash_loop_frame request_hash_loop s s t roots n a M (reached_root _ _) Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(runtime_heap_floor request_hash_loop s _ (proj1 M) _ guarded_record_site request_choice_writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Floor p st Path (guarded_record_observed p Mark)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_loop s q y (proj1 M)
ltac:(vm_compute;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QaNe.

Module QaNf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaHS.
Definition request_buffer_size:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma request_buffer_size_eval {F}(s:state 64 F) n:
has_word s(strlit "n")(n2w n) ->eval s request_buffer_size=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [request_buffer_size eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma reached_request_buffer {F}(s t:state 64 F) tail hp out n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
evaluate(reserve_hash_record(strlit "roots") request_buffer_size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record(strlit "roots")request_buffer_size tail)s tail b /\
has_word b(strlit "roots")hp /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
w2n hp+(n*32+32)<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=reserve_hash_record(strlit "roots")request_buffer_size tail).
assert(Small:n*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn [extra.OPT_MMAP] in A;rewrite(request_buffer_size_eval c n Nc) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w(n*32+32)) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaNf.

Module QaoW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QaEJ QayL QaBl Qaqr.
Lemma progressive_call_frame {F}(s t:state 64 F) data count dest hp out n:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_merkleize_progressive,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_output_frame en z hp out n rv M H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition build_list_digest:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition mix_list_length:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition prior_hash_cell {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,
w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem chunk_list_hash_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(returning_sequence build_list_digest _ _ _ _ eq_refl E) as(u & Build & Tail).
destruct(returning_sequence mix_list_length _ _ _ _ eq_refl Tail) as(v & Mix & R).
pose proof(progressive_call_frame s u (loc "roots")(loc "n")(loc "out") hp out n M H Fit O Nw Bound Room Build) as W.
pose proof(proj1(discard_done _ _ _ _ Build)) as Lu.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (build_list_digest,s)(proj1 M) eq_refl _ _ Build);exact Sc. }
destruct(ordinary_call_exit _ _ _ _ _ Mix Logic.I) as(args & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval u(loc "out")=Some(ValWord out)) in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M)) as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(mix_length_frame en last scratch out rv Cu Su ltac:(unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ScratchFit Room Run) as Wm end.
intros a Old S D;rewrite(return_zero_state _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End QaoW.

Module Qazd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QaEJ QayL QaBl Qaqr.
Import QaoW QcuV Qci4 QapU QaFM.
Lemma chunk_list_call_frame {F}(s t:state 64 F) data count len dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_htr_plist_chunks,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(chunk_list_hash_frame en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition progressive_packed_call:=discard "htr_plist_chunks"[packed_part 0;packed_part 1;loc "n";loc "out"].
Theorem progressive_bytes_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(marked_pack_prefix s t (Seq progressive_packed_call release_return) hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & _ & Sb & Tmp & Body & End).
destruct(returning_sequence progressive_packed_call _ _ _ _ eq_refl Body) as(u & ListRun & Rest).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(chunk_list_call_frame b u (packed_part 0)(packed_part 1)(loc "n")(loc "out") next scratch out ((n+31)/32) Mb Hn (proj2 Range)
(eq_trans Sb Sc) Ob Count ltac:(change(2^32) with 4294967296 in Cap|-*;lia) Safe Room ListRun) as W.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb)) Rel).
rewrite(W a ltac:(lia) S D);apply Tmp;left;exact Old.
Qed.
End Qazd.

Module QaN0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Definition request_list_hash:=function_body guestFn_htr_request_list.
Definition hash_request_roots:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition request_loop_tail:=Seq request_hash_loop(Seq hash_request_roots release_return).
Definition request_list_sites(p:prog 64):=match p with While _ (Seq h _)=>guarded_record_site h
|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(excluded_entry request_list_sites Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem request_list_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(request_list_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(reached_request_buffer s t (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) hp out n ret M H Fit O Nw Cap E)
as(b & fin & Site & Roots & Ob & Nb & Space & Before & Decl & End).
change(reached request_list_hash s (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) b) in Site.
destruct(declared_return_view _ _ _ _ request_list_hash s b fin ret Site Decl) as(v & f & Zero & Inside & Body & End2).
injection Zero as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st) in * end.
destruct(Qau.seq_return_after request_hash_loop _ _ _ _ (fun x z v X=>byte_flow_sound request_hash_loop eq_refl x z _ X) Body) as(u & Loop & Tail).
destruct(returning_sequence hash_request_roots _ _ _ _ eq_refl Tail) as(y & Hash & Close).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Close) as(z & Release & Done).
assert(At:reached request_list_hash s request_hash_loop c) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached request_list_hash s hash_request_roots u) by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:has_word c(strlit "roots")hp) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:has_word c(strlit "out")out) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(nested_stride_sound(strlit "out")request_hash_loop 0 eq_refl c out Oc) as Ou;
pose proof(nested_stride_sound(strlit "n")request_hash_loop 0 eq_refl c (n2w n) Nc) as Nu;rewrite Loop,(proj1 WORD_ADD_0) in Ou,Nu.
destruct length_path_checks as(_ & K & _);pose proof(proj2(reached_keeps_key _ _ K request_list_hash s _ _ (proj1 M) eq_refl Final)) as Key.
intros a Old Sep D;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached request_list_hash s p st ->request_list_sites p=true ->allocated_through(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(runtime_heap_floor request_list_hash s _ (proj1 M) _ request_list_sites request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_list_hash s q y0 (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
pose proof(installed_request_loop_preserves c u hp n a (path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl) Cap Rc (bind_same _ _ _) Nc ltac:(lia) Old Loop) as W.
destruct(Floors _ _ Final eq_refl) as(next & Hn & Low & Hi).
pose proof(chunk_list_call_frame u y (loc "roots")(loc "n")(loc "n")(loc "out") next scratch out n (path_mapped _ _ _ _ M Final) Hn Hi (eq_trans Key Sc) Ou Nu Cap Safe Room Hash a Low Sep D) as V.
rewrite End,End2,(return_zero_state _ _ _ Done);change(memory z a=memory s a);
rewrite(release_mark_memory y z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Final)) Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End QaN0.

Module QcMb.
Import Base.
Import words.
Import lemmas.
Import Qax0.
Open Scope N_scope.

Import Q5a.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a (N.succ j) q r ->
let v:=next_remainder a j r in
if v <? d then prefix_division a j q v
else prefix_division a j (N.lor q (2^j)) (v-d).
Proof.
intros (hi & -> & Prefix & Small) v.
pose proof(prefix_halving a j) as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v) by (unfold v,next_remainder;nia).
pose proof(N.mod_lt (a/2^j) 2 ltac:(discriminate)) as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d) as [Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor (hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace (hi*(2*2^j)) with ((2*hi)*2^j) by ring.
replace (2^j) with (1*2^j) at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change (N.lor (2*hi) 1*2^j=(2*hi+1)*2^j).
replace (2*hi) with (hi*2) by ring;change (N.lor (hi*2^1) 1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change (2^1) with 2;ring. }
exists (2*hi+1);repeat split;try assumption;unfold v,next_remainder in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros (hi & Q & A & R);change(2^0) with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QcMb.

Module Qdan.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Local Opaque evaluate.
Import QcMb.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F) a (i:N):=exists iw q r,
has_word s (strlit "a") a /\has_word s (strlit "b") (n2w d) /\
has_word s (strlit "i") iw /\has_word s (strlit "q") q /\has_word s (strlit "r") r /\
w2n iw=i /\ prefix_division d (w2n a) i (w2n q) (w2n r).
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals] in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F) a j :
j<64 -> division_state s a (N.succ j) ->evaluate(division_step,s)=(None,t) ->division_state t a j.
Proof.
intros Bits (iw & q & r & A & B & I & Q & R & Index & Inv) Run.
destruct(seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct(assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (jw:=(iw-n2w 1)%w);set (u:=set_var(strlit "i")(ValWord jw)s) in *.
assert(J:w2n jw=j) by (unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(seq_done _ _ _ _ Tail) as (z & Shift & Branch).
destruct(assignment_state _ _ _ _ Shift) as (rv & V & ->).
assert(Low:w2n r<d) by (destruct Inv as (? & _ & _ & L);exact L).
change(eval u shift_remainder=Some rv) in V.
rewrite (shift_input u a jw r ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(lia) ltac:(lia)),J in V.
injection V as <-;set (v:=next_remainder(w2n a) j (w2n r)) in *.
set (z:=set_var(strlit "r")(ValWord(n2w v))u) in *.
assert(Fit:v<dimword 64) by (unfold v,next_remainder;pose proof(N.mod_lt (w2n a/2^j) 2 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia).
assert(Zr:has_word z (strlit "r")(n2w v)) by (unfold z;slots).
assert(Zb:has_word z (strlit "b")(n2w d)) by (unfold z,u;slots).
pose proof(division_bit d (proj1 width) _ _ _ _ Inv) as Step;cbv zeta in Step;fold v in Step.
change(evaluate(reduce_remainder,z)=(None,t)) in Branch.
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qvy.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?d) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qvy.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
set (rw:=(n2w v-n2w d)%w:word 64);set (y:=set_var(strlit "r")(ValWord rw)z) in *.
destruct(assignment_state _ _ _ _ Write) as (val & V & ->).
change(eval y q_update=Some val) in V.
rewrite(set_quotient_bit y q jw ltac:(unfold y,z,u;slots) ltac:(unfold y,z,u;slots) ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try (unfold y,z,u;slots);try exact J.
assert(High:d<=v) by (apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply or_fits;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End Qdan.

Module QaOP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qji Q5a QT QU QsG QamF QbQ QN Qax0 Qvy.
Open Scope N_scope.

Import QbVv QaZ QaB.
Import Qcuy Qgg QaU.
Local Opaque evaluate.
Import Q62 QcMb Qdan.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F) a i:
i<=64 ->division_state d s a i ->evaluate(division_loop,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using (well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as (iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn [division_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64) with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64)) with 0%Z in E.
destruct(Z.ltb_spec 0 (Z.of_N i)) as [Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(division_step,dec_clock s)) as [res u] eqn:Body.
destruct(assignment_outcomes division_step eq_refl _ _ _ Body) as [Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1)) by lia.
apply(H (i-1) ltac:(lia) u ltac:(lia));[|exact E].
apply(division_iteration d width (dec_clock s) u a (i-1) ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0) by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result (a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(initialize_division,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E) as (q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2) as (i0 & t3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq division_loop qr_result,entry)=(Some(panSem.Return val),t3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(division_loop,entry)) as [[res|] u] eqn:L.
{ injection B3 as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e X;discriminate X) division_loop eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try (unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia) Init L) as (iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D) as (Qu & Re).
rewrite evaluate_eqn in B3;cbn [qr_result evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q,R in B3.
cbn [option.OPTION_BIND option_map] in B3;destruct(_<=?_) in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(function_body guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0) by(intro Eq;rewrite Eq in Dw;change(0=d) in Dw;lia).
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [ValWord word_cmp];destruct(bool_decide ((n2w d:word 64)=n2w 0)) eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s (Cmp Lower (local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn [local_arg eval];rewrite A,B;cbn [ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite (evaluate_eqn short_dividend_guard s) in E.
change short_dividend_guard with (If (Cmp Lower (local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"])) panLang.Skip) in E.
cbn [evaluate_body] in E;rewrite Cond in E;destruct(N.ltb_spec (w2n a) d) as [Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite (evaluate_eqn panLang.Skip s) in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End QaOP.

Module QaBR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Definition ssz_count_guard(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition ssz_count_rest(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma count_guard_locals {F}(s t:state 64 F) g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip];[exact(proj1(discard_done _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity]. Qed.
Theorem fixed_list_count_answer {F}(s t:state 64 F) bytes stride ret:
code s=guest_table ->has_word s(strlit "len")bytes ->has_word s(strlit "sz")(n2w stride) ->0<stride<=192 ->
evaluate(function_body guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body) as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
destruct(returning_sequence (ssz_count_guard fixed_count_tail) _ _ _ _ eq_refl Tail) as(u & G1 & Suffix).
destruct(returning_sequence (ssz_count_guard(ssz_count_rest fixed_count_tail)) _ _ _ _ eq_refl Suffix) as(y & G2 & End).
assert(L:locals y=locals b) by(exact(eq_trans(count_guard_locals u y _ _ G2)(count_guard_locals b u _ _ G1))).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End.
unfold b in End;cbn [set_var set_locals locals] in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt (structs y) One<=?32 then (Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y) else (Some Error,y))=(Some(panSem.Return ret),last)) in End;destruct(_<=?_) in End;[injection End as <- _;reflexivity|discriminate].
Qed.
End QaBR.

Module QaQz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Definition prior_offset_addr:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma checked_adjacent_offsets {F}(s t:state 64 F) offs j:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "i")(n2w(j+1)) ->j<1073741824 ->
evaluate(offset_step,s)=(None,t) ->exists prev cur,
memory s(indexed_word offs(n2w j)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(j+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o") One (panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If range_guard(discard "ssz_fail"[panLang.Const(n2w 10)]) panLang.Skip)after_offset_range),s)=(None,t)) in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Run & _);destruct(scalar_load_word _ _ _ Read) as(cur & ->).
destruct(seq_done _ _ _ _ Run) as(u & Gate & Rest);set(en:=set_var(strlit "o")(ValWord cur)s) in *.
pose proof(normal_ssz_failure_guard en u range_guard (n2w 10) C Gate) as Pass.
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u)) in Gate;
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;injection Gate as <-.
destruct(seq_done _ _ _ _ Rest) as(y & Guard & Bump).
assert(Id:has_word en(strlit "i")(n2w(j+1))) by(apply bind_other;[discriminate|exact I]).
assert(Base:has_word en(strlit "offs")offs) by(apply bind_other;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn [loc eval];rewrite Id;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64)) with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia);change(INT_MIN 64) with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808 (j+1));[lia|];destruct(Z.ltb_spec 0 (Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One prior_offset_addr))
(discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y)) in Guard.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Positive in Guard.
pose proof(normal_ssz_failure_guard en y _ (n2w 11) C Guard) as Good.
assert(Cur:has_word en(strlit "o")cur) by apply bind_same.
change(match eval en(loc "o"),eval en(panLang.Load One prior_offset_addr) with
|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if (x<+z)%w then (n2w 1:word 64) else n2w 0))|_,_=>None end=Some(ValWord(n2w 0))) in Good.
change(eval en(loc "o")=Some(ValWord cur)) in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One prior_offset_addr)) as[[[prev]| | ]|] eqn:P;try discriminate Good.
cbn [ValWord] in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en prior_offset_addr=Some(ValWord(indexed_word offs(n2w j)8))).
{ unfold prior_offset_addr;cbn [eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(indexed_eval _ _ _ _ _ _ Base Id);change(Some(ValWord(indexed_word offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(indexed_word offs(n2w j)8)));unfold indexed_word;rewrite <-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(read_cell_word en _ _ _ Addr P)|split;[exact(read_cell_word s _ _ _ (indexed_eval _ _ _ _ _ _ O I) Read)|lia]].
Qed.
End QaQz.

Module QaEK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Definition ordered_offset_pair {F}(s:state 64 F) offs k:=exists prev cur,
memory s(indexed_word offs(n2w k)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(k+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Theorem offset_loop_order {F} offs fixed len n k:forall j(s t:state 64 F),code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(checked_offset_loop,s)=(None,t) ->ordered_offset_pair s offs k.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold checked_offset_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(offset_guard_value s j n I N ltac:(lia) Small),(proj2(N.ltb_lt j n) ltac:(lia)) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(offset_step,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(ordinary_or_raise_sound offset_step eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j (k+1)) as[->|Later];[exact(checked_adjacent_offsets (dec_clock s) u offs k C O I ltac:(lia) Row)|].
assert(Stay:forall key,QaM.framed key offset_step=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) by(intros key Q;exact(QaM.framed_sound _ _ Q _ _ _ Row Logic.I)).
assert(Id:has_word u(strlit "i")(n2w(j+1))) by(pose proof(nested_stride_sound (strlit "i") offset_step 1 eq_refl (dec_clock s) _ I) as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row) C)).
assert(Transfer:forall key w,QaM.framed key offset_step=true ->has_word s key w ->has_word u key w) by(intros key w Frame;unfold has_word;rewrite(Stay key Frame);auto).
destruct(IH(clock u) ltac:(lia) (j+1) u eq_refl t Cu (Transfer (strlit "offs") _ eq_refl O) (Transfer (strlit "fixed") _ eq_refl Fix) (Transfer (strlit "len") _ eq_refl L) (Transfer (strlit "n") _ eq_refl N) Id ltac:(lia) Small Run) as(prev & cur & Prev & Cur & Order).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) offset_step eq_refl (dec_clock s) u _ C Row) as D;exists prev,cur;rewrite <-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem installed_ssz_offset_order {F}(s t:state 64 F) offs fixed len n k ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->ordered_offset_pair s offs k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->has_word s key w ->has_word (set_var(strlit "i")(ValWord(n2w 0))s) key w) by(intros key w Ne H;apply bind_other;congruence).
exact(offset_loop_order offs fixed len n k 0 en u C (Pass (strlit "offs") offs ltac:(discriminate) O) (Pass (strlit "fixed") fixed ltac:(discriminate) Fix) (Pass (strlit "len") len ltac:(discriminate) L) (Pass (strlit "n") (n2w n) ltac:(discriminate) N) ltac:(apply bind_same) ltac:(lia) Small Loop).
Qed.
End QaEK.

Module QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE QaBR.
Import Qi3 QaC QaMq.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off (keys:list(string*string)):prog 64:=match keys with
|[]=>panLang.Return(loc "rq")
|(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(add_locals "p" o))
(Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs)) end.
Definition installed_request_stores:=match find_binding(strlit "n4")(function_body guestFn_decode_requests) with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:installed_request_stores=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout (mem:word 64->word_lab 64) rq base off (keys:list(string*string)) (v:string->word 64):Prop:=
match keys with []=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w /\
mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base (off+16) xs v end.
Lemma emitted_request_rows_sound {F} keys:forall off (s t:state 64 F) rq base v ret,
has_word s(strlit "rq")rq ->has_word s(strlit "p")base ->
(forall o n,In(o,n)keys ->has_word s(strlit o)(v o) /\has_word s(strlit n)(v n)) ->
w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->
evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->
ret=ValWord rq /\request_rows_layout(memory t)rq base off keys v /\
forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n] rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn [emit_request_rows loc evaluate_body eval] in Run;rewrite R in Run;destruct(_<=?_) in Run;[injection Run as <- <-;repeat split;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as(u & Ptr & Tail);destruct(return_after_store _ _ _ _ _ _ Tail) as(z & Count & Rest).
destruct(Values o n (or_introl eq_refl)) as(O & Nw).
pose proof(proj1(store_keeps_bindings _ _ _ _ Ptr)) as L1;pose proof(proj1(store_keeps_bindings _ _ _ _ Count)) as L2.
assert(Ru:has_word u(strlit "rq")rq) by(unfold has_word;rewrite L1;exact R).
assert(Nu:has_word u(strlit n)(v n)) by(unfold has_word;rewrite L1;exact Nw).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ R) (add_locals_eval s "p" o base (v o) P O) Ptr) as(_ & A & Other1).
destruct(stored_word u z _ (loc n) _ (v n) (increment_eval _ _ _ _ Ru) Nu Count) as(_ & B & Other2).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16) z t rq base v ret ltac:(unfold has_word;rewrite L2,L1;exact R) ltac:(unfold has_word;rewrite L2,L1;exact P)
ltac:(intros x y InTail;unfold has_word;rewrite L2,L1;apply Values;right;exact InTail) ltac:(lia) Rest) as(Ret & Layout & Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8)) by(apply frame_slot_offset;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w) by(intro Eq;apply(f_equal w2n) in Eq;lia).
split;[exact Ret|];split.
+ cbn [request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+ intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n) in Eq;lia);reflexivity.
Qed.
End QaTo.

Module QaUv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition request_count_bindings:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;
Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition interval_bytes op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition bind_count op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count")
[interval_bytes op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with []=>tail|op::xs=>bind_count op(bind_counts xs tail) end.
Definition request_count_stage:=match find_binding(strlit "n0")(function_body guestFn_decode_requests) with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:request_count_stage=bind_counts request_count_bindings installed_request_stores.
Proof. reflexivity. Qed.
Definition count_locals {F}(s:state 64 F) ready (v:string->word 64):=forall key,In key ready ->has_word s(strlit key)(v key).
Definition count_value (v:string->word 64) op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready (v:string->word 64) ops:Prop:=match ops with []=>True|op::xs=>
In(lower_key op)ready /\In(upper_key op)ready /\0<record_width op<=192 /\v(count_key op)=count_value v op /\
count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with []=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem bound_counts_sound {F} ops:forall ready v tail (s t:state 64 F) ret,
code s=guest_table ->count_locals s ready v ->count_checks ready v ops ->
evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),code b=guest_table /\count_locals b(bound_keys ready ops)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo & Hi & Width & Ans & Next).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(V:eval s(interval_bytes op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn [interval_bytes loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(fixed_list_count_answer en z _ (record_width op) val C eq_refl eq_refl Width Call) as A end.
change(val=ValWord(count_value v op)) in A;rewrite <-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(L:count_locals b(count_key op::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=count_key op)) as[->|Ne];[apply bind_same|].
apply bind_other;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) L Next Run).
Qed.
End QaUv.

Module QaVl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Definition offset_locals:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition counted_values (v:string->word 64) k:=match List.find(fun op=>bool_decide(k=count_key op))request_count_bindings with
|Some op=>count_value v op|None=>v k end.
Lemma count_environment_ready v:count_checks offset_locals (counted_values v) request_count_bindings.
Proof. cbn [count_checks request_count_bindings];repeat split;try reflexivity;try (cbn [offset_locals lower_key upper_key count_key List.In];tauto);try (cbn [record_width];lia). Qed.
Lemma retained_offset_values v k:In k offset_locals ->counted_values v k=v k.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem installed_request_table {F}(s t:state 64 F) v ret:
code s=guest_table ->count_locals s offset_locals v ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_count_stage,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(bound_counts_sound request_count_bindings offset_locals (counted_values v) installed_request_stores s t ret C
ltac:(intros key K;rewrite(retained_offset_values v key K);exact(L key K)) (count_environment_ready v) E)
as(b & fin & _ & Loc & Stores & Mem);rewrite installed_request_rows in Stores.
assert(R:has_word b(strlit "rq")(v "rq")) by(apply (Loc "rq");cbn;tauto).
assert(P:has_word b(strlit "p")(v "p")) by(apply (Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->has_word b(strlit o)(counted_values v o) /\has_word b(strlit n)(counted_values v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;split;apply Loc;cbn;tauto. }
destruct(emitted_request_rows_sound request_keys 0 b fin (v "rq") (v "p") (counted_values v) ret R P Fields
ltac:(change(w2n(v "rq")+0+80<dimword 64);lia) Stores) as(Answer & Table & _);rewrite <-Mem;exact(conj Answer Table).
Qed.
Lemma count_lookup_in_layout mem rq base off keys v:request_rows_layout mem rq base off keys v ->
forall k o n,List.nth_error keys k=Some(o,n) ->
mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0] tail IH];intros off Table [|k] o n At;try discriminate At.
- injection At as <- <-;replace(off+16*N.of_nat O+8) with(off+8) by (change(N.of_nat O) with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8) with(off+16+16*N.of_nat k+8) by lia;
exact(IH _ (proj2(proj2 Table)) _ _ _ At).
Qed.
End QaVl.

Module QaJf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Definition offset_rows:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs") else
Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with []=>tail|(k,off)::xs=>
Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail) end.
Example installed_offset_bindings:request_record_fields=bind_request_offsets offset_rows request_count_stage.
Proof. reflexivity. Qed.
Lemma scratch_field_address {F}(s:state 64 F) scratch off:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0) as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready (rows:list(string*N)):=match rows with []=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma bind_offsets_sound {F} rows:forall ready v tail (s t:state 64 F) scratch ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ready v ->
(forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->
evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=guest_table /\count_locals b(offset_keys ready rows)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off] xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E) as(val & z & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (scratch_field_address s scratch off G) Read) as Cell.
rewrite(Cells k off (or_introl eq_refl)) in Cell;injection Cell as <-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:count_locals b(k::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=k)) as[->|Ne];[apply bind_same|apply bind_other;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH (k::ready) v tail b z scratch ret C G Lb (fun name d InTail=>Cells name d (or_intror InTail)) Tail).
Qed.
Theorem returned_request_fields {F}(s t:state 64 F) scratch v ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ["rq";"p";"len"] v ->
(forall k off,In(k,off)offset_rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_record_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(bind_offsets_sound offset_rows ["rq";"p";"len"] v request_count_stage s t scratch ret C G L Cells E) as(b & fin & Cb & Vars & Body & End).
rewrite <-End;refine(installed_request_table b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn [offset_keys offset_rows offset_locals List.In] in *;tauto.
Qed.
End QaJf.

Module QaV9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE QaBR.
Definition request_strides:list N:=[192;76;116;184;68].
Definition request_interval {F}(s:state 64 F) offs (len:word 64) k lo hi:=
memory s(indexed_word offs(n2w k)8)=panSem.Word lo /\
(if k=?4 then hi=len else memory s(indexed_word offs(n2w(k+1))8)=panSem.Word hi).
Theorem validated_request_intervals {F}(s t:state 64 F) offs len ret:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
forall k,k<5 ->exists lo hi,request_interval s offs len k lo hi /\w2n lo<=w2n hi<=w2n len /\
w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 k ret C O X L N K ltac:(lia) E) as(lo & Read & Lo).
destruct(N.eqb_spec k 4) as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(installed_ssz_offset_order s t offs (n2w 20) len 5 k ret C O X L N ltac:(lia) ltac:(lia) E) as(prev & hi & P & H & Ordered).
rewrite Read in P;injection P as <-.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 (k+1) ret C O X L N ltac:(lia) ltac:(lia) E) as(last & R & Range);rewrite H in R;injection R as <-.
exists lo,hi;split;[unfold request_interval;rewrite(proj2(N.eqb_neq k 4) NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End QaV9.

Module QaWa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Definition request_word(mem:word 64->word_lab 64)(scratch:word 64) k:=match mem(indexed_word scratch(n2w k)8) with panSem.Word w=>w end.
Definition request_inputs mem scratch (rq base len:word 64)(key:string):word 64:=
if bool_decide(key="rq") then rq else if bool_decide(key="p") then base else if bool_decide(key="len") then len else
if bool_decide(key="o0") then request_word mem scratch 0 else if bool_decide(key="o1") then request_word mem scratch 1 else
if bool_decide(key="o2") then request_word mem scratch 2 else if bool_decide(key="o3") then request_word mem scratch 3 else request_word mem scratch 4.
Definition valid_request_workspace(mem:word 64->word_lab 64) scratch (len:word 64):=forall k,k<5 ->
let lo:=request_word mem scratch k in let hi:=if k=?4 then len else request_word mem scratch(k+1) in
mem(indexed_word scratch(n2w k)8)=panSem.Word lo /\w2n lo<=w2n hi<=w2n len.
Lemma checked_request_workspace {F}(s t:state 64 F) scratch len ret:code s=guest_table ->
has_word s(strlit "offs")scratch ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(validated_request_intervals s t scratch len ret C O X L N E k K) as(lo & hi & (Read & Last) & Range & _).
unfold request_word;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma workspace_fields mem scratch rq base len:valid_request_workspace mem scratch len ->
forall k off,In(k,off)offset_rows ->mem(scratch+n2w off)%w=panSem.Word(request_inputs mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition bounded_request_table(mem:word 64->word_lab 64)(rq:word 64):=forall k width,
List.nth_error request_strides k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma request_quotient_range (lo hi len:word 64) width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->
w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma layout_counts_bounded mem scratch rq base len final:valid_request_workspace mem scratch len ->w2n len<=2^32 ->
request_rows_layout final rq base 0 request_keys(counted_values(request_inputs mem scratch rq base len)) ->bounded_request_table final rq.
Proof.
intros Valid Cap Table [|[|[|[|[|k]]]]] width W;try (destruct k;discriminate W);injection W as <-.
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl) as Cell.
exists(w2n(request_word mem scratch 1-request_word mem scratch 0)%w/192);split;[exact Cell|exact(request_quotient_range _ _ len 192 (proj2(Valid 0 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl) as Cell.
exists(w2n(request_word mem scratch 2-request_word mem scratch 1)%w/76);split;[exact Cell|exact(request_quotient_range _ _ len 76 (proj2(Valid 1 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl) as Cell.
exists(w2n(request_word mem scratch 3-request_word mem scratch 2)%w/116);split;[exact Cell|exact(request_quotient_range _ _ len 116 (proj2(Valid 2 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl) as Cell.
exists(w2n(request_word mem scratch 4-request_word mem scratch 3)%w/184);split;[exact Cell|exact(request_quotient_range _ _ len 184 (proj2(Valid 3 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl) as Cell.
exists(w2n(len-request_word mem scratch 4)%w/68);split;[exact Cell|exact(request_quotient_range _ _ len 68 (proj2(Valid 4 ltac:(lia))) Cap)].
Qed.
End QaWa.

Module QaYK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Lemma request_check_validates {F}(s t:state 64 F) scratch len:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "len")len ->
evaluate(request_offsets_call,s)=(None,t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C G Len E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Len,G in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(checked_request_workspace en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body) end.
Qed.
Lemma allocated_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->valid_request_workspace(memory s)scratch len ->
evaluate(allocate_requests,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 80) val (proj1 M) eq_refl Alloc) as(ptr & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s ptr) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(heap_next hp(n2w 80))) in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
set(v:=request_inputs(memory s)scratch hp base len).
assert(B:memory b=memory s) by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)) by(unfold b;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:count_locals b ["rq";"p";"len"] v).
{ intros k [<-|[<-|[<-|[]]]];unfold b;[apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact Len]]. }
destruct(returned_request_fields b last scratch v ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)) Sb Vars
ltac:(rewrite B;apply workspace_fields;exact Valid) ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(heap_next hp(n2w 80)));lia) Tail) as(Answer & Layout).
split;[exact Answer|exact(layout_counts_bounded (memory s)scratch hp base len (memory last) Valid Cap Layout)].
Qed.
End QaYK.

Module QaZ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Lemma request_list_call_frame {F}(s t:state 64 F) kind src count stride dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(request_list_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(request_list_frame en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaZ4.

Module Qdao.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Definition active_guard:=Cmp Less(loc "i")(loc "n").
Definition active_index:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition active_address:=Op Add[loc "act";active_index].
Definition active_value:=Op Or[LoadByte active_address;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte active_address active_value.
Definition next_active:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition active_loop:=While active_guard(Seq set_active next_active).
Lemma active_byte_eval {F}(s:state 64 F) base i:has_word s(strlit "act")base ->has_word s(strlit "i")(n2w i) ->
i<dimword 64 ->eval s active_address=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s active_index=Some(ValWord(n2w(i/8)))).
{ cbn [active_index eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn [active_address eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem active_mask_range {F}(s t:state 64 F) base n:has_word s(strlit "act")base ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->n<=256 ->
w2n base+32<=dimword 64 ->evaluate(active_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>has_word x(strlit "act")base /\has_word x(strlit "n")(n2w n) /\
memory x a=memory s a /\exists i,i<=n /\has_word x(strlit "i")(n2w i)).
assert(S:P s) by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(normal_guarded_while P active_guard (Seq set_active next_active) eq_refl _ s t S E).
intros x u w (Ax & Nx & Old & i & Small & Ix) G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
pose proof(small_signed_lt x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64) with 9223372036854775808;lia) ltac:(rewrite Bn;change(INT_MIN 64) with 9223372036854775808;lia) G Nz) as Less;rewrite Bi,Bn in Less.
destruct(seq_done _ _ _ _ Step) as(z & Store & Inc).
destruct(byte_write_range active_address active_value (dec_clock x) z (base+n2w(i/8))%w (w2n base) 32
(active_byte_eval (dec_clock x) base i Ax Ix ltac:(change(dimword 64) with 18446744073709551616;lia))
ltac:(rewrite frame_slot_offset by lia;lia) Store) as(L & _ & W).
assert(Iz:has_word z(strlit "i")(n2w i)) by(unfold has_word;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn [next_active evaluate_body] in Inc;rewrite(increment_eval z _ _ (n2w 1) Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End Qdao.

Module QaZ5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qa3K QawR Qi3.

Import QbLf QaUu QbyT.

Import QsG Qalv Qazc QaCV QapU.
Import Qdao QaEJ QaoW Qaq9 QayL QaFM.
Definition combine_active:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition write_active:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq active_loop(Seq combine_active release_return)).
Definition active_tail:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32))
(Seq(dynamic_clear(loc "act")(panLang.Const(n2w 32)))write_active).
Lemma container_active_frame {F}(s t:state 64 F) tmp out n ret:code s=guest_table ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(active_tail,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Val & Body & ->);rewrite(increment_eval s _ _ (n2w 32) Tmp) in Val;injection Val as <-.
set(act:=(tmp+n2w 32)%w) in *;assert(Off:w2n act=w2n tmp+32) by(unfold act;apply frame_slot_offset;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Ab:has_word b(strlit "act")act) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (dynamic_clear(loc "act")(panLang.Const(n2w 32))) _ _ _ _ eq_refl Body) as(u & Clear & Next).
destruct(dynamic_clear_range b u (loc "act")(panLang.Const(n2w 32)) act 32 C Ab eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear) as(Lu & _ & W0).
destruct(returned_decl _ _ _ _ _ _ _ Next) as(i & last & [= <-] & Runs & ->).
destruct(seq_return_after active_loop _ _ _ _ (fun x z v X=>byte_flow_sound active_loop eq_refl x z _ X) Runs) as(z & Loop & Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Ae:has_word entry(strlit "act")act) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:has_word entry(strlit "n")(n2w n)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:has_word entry(strlit "i")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(active_mask_range entry z act n Ae Ie Ne Cap ltac:(lia) Loop) as W1.
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(checkpoint_slot_sound (strlit "out")active_loop eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(returning_sequence combine_active _ _ _ _ eq_refl Rest) as(y & Hash & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(v & Rel & R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)) as Cz.
pose proof(sha_pair_call_frame z y (loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash) as W2.
intros a Old D;assert(S:w2n a+8<=w2n act) by lia.
change(memory last a=memory s a);rewrite(return_zero_state _ _ _ R);change(memory v a=memory s a).
rewrite(release_mark_memory y v (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz) Rel),(W2 a D),(W1 a (or_introl S));exact(W0 a (or_introl S)).
Qed.
Definition container_chunks:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition container_allocation:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq container_chunks active_tail).
Theorem progressive_container_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t container_allocation hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin (strlit "tmp")(panLang.Const(n2w 64)) _ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & last & Mc & Lc & Mem & Hc & TempRoom & Limit & Body & End2).
assert(Tc:has_word c(strlit "tmp")hp) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(returning_sequence container_chunks _ _ _ _ eq_refl Body) as(u & Chunks & Tail).
pose proof(w2n_lt(heap_next hp(n2w 64))) as Size.
pose proof(progressive_call_frame c u (loc "ch")(loc "n")(loc "tmp") _ hp n Mc Hc Limit Tc Nc ltac:(change(2^32) with 4294967296;lia) ltac:(lia) Chunks) as W.
pose proof(proj1(discard_done _ _ _ _ Chunks)) as L.
assert(Tu:has_word u(strlit "tmp")hp) by(unfold has_word;rewrite L;exact Tc).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact Oc).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nc).
pose proof(container_active_frame u last hp out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc)) Tu Ou Nu Cap ltac:(lia) Room Tail) as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaZ5.

Module Qa1o.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Definition request_read off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition request_slot k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition request_hash_row k width:=discard "htr_request_list"[panLang.Const(n2w k);request_read(16*k);
request_read(16*k+8);panLang.Const(n2w width);request_slot k].
Fixpoint request_hash_rows k widths tail:=match widths with []=>tail|w::ws=>Seq(request_hash_row k w)(request_hash_rows(k+1)ws tail) end.
Definition finish_requests:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition request_hash_program:=function_body guestFn_htr_requests.
Example request_hash_shape:request_hash_program=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)])
(request_hash_rows 0 request_strides(Seq finish_requests release_return)).
Proof. reflexivity. Qed.
Lemma request_stride_index k w:List.nth_error request_strides k=Some w ->N.of_nat k<5 /\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try (destruct k;discriminate S);injection S as <-;vm_compute;auto. Qed.
Lemma request_slot_value {F}(s:state 64 F) k ch:has_word s(strlit "ch")ch ->
eval s(request_slot k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold request_slot;destruct(N.eqb_spec k 0) as[->|NZ];[change(32*0) with 0;rewrite(proj1 WORD_ADD_0);exact H|apply increment_eval;exact H]. Qed.
Lemma request_hash_row_frame {F}(s t:state 64 F) k width hp rq ch scratch:
List.nth_error request_strides k=Some width ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
has_word s(strlit "ch")ch ->has_word s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->
w2n ch+160<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_row(N.of_nat k)width,s)=(None,t) ->
bounded_request_table(memory t)rq /\prior_hash_cell s t hp scratch (ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(request_stride_index k width Width) as(K & Pos);destruct(Table k width Width) as(n & Cell & Bound).
set(j:=N.of_nat k) in *;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;change(request_read(16*j+8)) with (panLang.Load One addr) in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(request_read(16*j))), (eval s(panLang.Load One addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(16*j+8)) R) Read) as Actual.
rewrite Cell in Actual;injection Actual as <-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j) by(apply frame_slot_offset;lia).
assert(Cap:n<=2^32) by(pose proof(N.div_le_upper_bound (2^32) width (2^32) ltac:(lia) ltac:(nia));lia).
pose proof(request_list_call_frame s t _ _ _ _ _ hp scratch (ch+n2w(32*j))%w n M H Hi Sc (request_slot_value s j ch Ch) Read Cap
ltac:(pose proof(w2n_lt rq);lia) ltac:(lia) Run) as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel) as(m & V & Small);destruct(request_stride_index idx stride Sel) as(Ix & _).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8)) by(apply frame_slot_offset;lia).
exists m;rewrite(Frame (rq+n2w(16*N.of_nat idx+8))%w ltac:(lia) ltac:(right;lia) ltac:(left;lia));auto.
Qed.
End Qa1o.

Module Qa2C.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Definition request_digest_site p:=invokes_name(strlit "htr_request_list")p || invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(excluded_entry request_digest_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_requests_frame {F}(s t:state 64 F) hp out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(finish_requests,s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "out")=Some(ValWord out)) in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pcontainer,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_container_frame en z hp out 5 rv M H Fit _ _ ltac:(lia) Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma request_rows_frame {F} root(start:state 64 F) rq ch out scratch a:
mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->
w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall p st,reached root start p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->
forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error request_strides(k+i)%nat=Some width) ->
forall s t ret,has_word s(strlit "rq")rq ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->bounded_request_table(memory s)rq ->
reached root start(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return))s ->
evaluate(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(returning_sequence finish_requests _ _ _ _ eq_refl E) as(u & Hash & End);
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Release & Done).
assert(Here:reached root start finish_requests s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
pose proof(finish_requests_frame s u hp out(path_mapped _ _ _ _ M Here) H Hi O Room Hash a ltac:(lia) Outside) as W.
rewrite(return_zero_state _ _ _ Done);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Here)) Release);exact W.
- set(row:=request_hash_row(N.of_nat k)width).
destruct(returning_sequence row _ _ _ _ eq_refl E) as(u & Call & Tail).
assert(Here:reached root start row s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
assert(Wid:List.nth_error request_strides k=Some width) by(pose proof(Sel 0%nat width eq_refl) as W;rewrite Nat.add_0_r in W;exact W).
destruct(request_hash_row_frame s u k width hp rq ch scratch Wid (path_mapped _ _ _ _ M Here) H Hi Sc Scratch Ch R Layout ltac:(lia) Fit Table Call) as(Tu & Frame).
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
replace (N.of_nat k+1) with (N.of_nat(S k)) in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq finish_requests release_return))u).
{ replace (N.of_nat(S k)) with(N.of_nat k+1) by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH (S k) ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W) u t ret
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) Tu Next Tail).
apply(Frame a ltac:(lia) Sep);left;rewrite frame_slot_offset;destruct(request_stride_index k width Wid);lia.
Qed.
End Qa2C.

Module Qa2D.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Import QaHS.
Lemma allocated_record_locals {F}(s t:state 64 F) key size tail hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\(forall x w,key<>x ->strlit "mark"<>x ->has_word s x w ->has_word b x w) /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- intros x w Ne1 Ne2 X;unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qa2D.

Module Qa3L.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Theorem installed_requests_frame {F}(s t:state 64 F) hp rq out scratch ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "rq")rq ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_program,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(allocated_record_locals s t (strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 request_strides(Seq finish_requests release_return)) hp 160 ret M H Hi ltac:(vm_compute;reflexivity)
ltac:(intro;reflexivity) E) as(b & fin & At & Ch & Vars & Fit & Mem & Tail & End).
rewrite <-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:allocated_through(N.max(w2n a+8)(w2n rq+80))(globals s)) by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached request_hash_program s p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(runtime_heap_floor request_hash_program s _ (proj1 M) _ request_digest_site request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_program s q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(reached_keeps_key _ _ Keys request_hash_program s p st (proj1 M) eq_refl Path));exact Sc. }
rewrite End,(request_rows_frame request_hash_program s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs request_strides 0%nat
ltac:(intros;assumption) b fin ret (Vars (strlit "rq") rq ltac:(discriminate) ltac:(discriminate) R) Ch (Vars (strlit "out") out ltac:(discriminate) ltac:(discriminate) O)
ltac:(rewrite Mem;exact Table) At Tail),Mem;reflexivity.
Qed.
End Qa3L.

Module Qa3M.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Lemma requests_call_frame {F}(s t:state 64 F) src dest hp rq out scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite R,O in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(request_hash_program,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_requests_frame en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma bounded_table_transport (m m':word 64->word_lab 64) rq:
bounded_request_table m rq ->(forall off,In off [8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->
bounded_request_table m' rq.
Proof.
intros T Cells k width W;destruct(T k width W) as(n & V & Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma digest_keeps_request_table {F}(s t:state 64 F) hp scratch out rq:
bounded_request_table(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->
(w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->prior_hash_cell s t hp scratch out ->bounded_request_table(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(bounded_table_transport _ _ _ Table);intros off Row.
assert(Span:off+8<=80) by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End Qa3M.

Module Qa5c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Definition input_field off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition hash_chunk off:=increment(strlit "ch")(n2w off).
Definition versioned_hashes_call:=discard "htr_plist_chunks"[input_field 8;input_field 16;input_field 16;hash_chunk 32].
Definition parent_root_copy:=discard "memcpy"[hash_chunk 64;input_field 24;panLang.Const(n2w 32)].
Definition decoded_requests_hash:=discard "htr_requests"[input_field 32;hash_chunk 96].
Definition after_payload_hash:=Seq versioned_hashes_call(Seq parent_root_copy(Seq decoded_requests_hash finish_payload_root)).
Definition payload_field_hash:=discard "htr_payload"[input_field 0;loc "ch"].
Definition full_request_hash:=function_body guestFn_htr_new_payload_request.
Example full_request_hash_shape:full_request_hash=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])
(Seq payload_field_hash after_payload_hash).
Proof. reflexivity. Qed.
Lemma returned_field_value {F}(s:state 64 F) si off v w:
has_word s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(input_field off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) Si) Read) as Cell;rewrite Mem in Cell;injection Cell as <-;reflexivity.
Qed.
Lemma versioned_hashes_frame {F}(s t:state 64 F) si ch hp scratch n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(versioned_hashes_call,s)=(None,t) ->
prior_hash_cell s t hp scratch (ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 8)),(eval s(input_field 16)) as[val|] eqn:Read;try discriminate A.
rewrite(returned_field_value s si 16 val _ Si Mem Read) in Read.
exact(chunk_list_call_frame s t _ _ _ _ hp scratch _ n M H Hi Sc (increment_eval _ _ _ (n2w 32) Ch) Read Cap Safe ltac:(rewrite frame_slot_offset;lia) Run).
Qed.
Lemma request_field_hash_frame {F}(s t:state 64 F) si ch hp rq scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->
w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(decoded_requests_hash,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 32)) as[val|] eqn:Read;[|discriminate A].
rewrite(returned_field_value s si 32 val _ Si Mem Read) in Read.
exact(requests_call_frame s t _ _ hp rq _ scratch M H Hi Read (increment_eval _ _ _ (n2w 96) Ch) Sc Safe Layout ltac:(rewrite frame_slot_offset;lia) Table Run).
Qed.
End Qa5c.

Module Qa8Z.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Definition payload_hash_body:=function_body guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k (p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops (tail:prog 64):prog 64:=match ops with []=>tail|op::rest=>Seq(emit_field op)(emit_field_prefix rest tail) end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage /\
forallb(field_fits 608)payload_static_fields=true /\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_prefix_frame {F} root(start:state 64 F) ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->fixed_field_mark p=true ->allocated_through(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F) ret,has_word s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G & Next);
destruct(returning_sequence (emit_field op) _ _ _ _ ltac:(destruct op;reflexivity) E) as(b & Call & Tail).
assert(Site:reached root start(emit_field op)s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site (field_observed op)) as(hp & H & Floor & High).
assert(L:locals b=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold has_word;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) Tail) as(u & Here & End & Lu & W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op (path_mapped _ _ _ _ M Site) H High ltac:(lia) Ch Fit Old G Call).
Qed.
Theorem payload_static_prefix {F}(start s t:state 64 F) ch ret:
mapped start ->allocated_through(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
has_word s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->evaluate(payload_chunks_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_extra_stage u /\evaluate(payload_extra_stage,u)=(Some(panSem.Return ret),t) /\
locals u=locals s /\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape & Fits & _);rewrite Shape in At,E.
refine(field_prefix_frame payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s t ret Ch At E).
intros p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ fixed_field_mark field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qa8Z.

Module Qa80.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QaBQ QasP.
Import QaCn Qalv.
Import QaEJ QayL QaBl Qaqr.
Import QaFM QcuV Qci4 QapU QaoW.
Definition mix_bytes:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma mix_digest_call {F}(s t:state 64 F) src len dst scratch out:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->
w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a,
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(mix_length_frame en z scratch out rv C Sc _ Fit Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition release_mix:=Seq release_payload_mark(Seq mix_bytes(panLang.Return(panLang.Const(n2w 0)))).
Theorem byte_list_hash_frame {F}(s t:state 64 F) hp out scratch n ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(packed_merge_frame s t (loc "limit_chunks")release_mix hp out n ret M H Fit O Nw Cap Room E)
as(u & fin & Mu & Ou & Nu & Su & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R2).
destruct(returning_sequence mix_bytes _ _ _ _ eq_refl R2) as(v & Mix & R).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);exact(eq_trans(run_keeps_key _ _ Entries (release_payload_mark,u)(proj1 Mu) eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(mix_digest_call z v (loc "out")(loc "n")(loc "out") scratch out (eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu)) Sz Oz Safe Room Mix) as MixFrame.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old D).
Qed.
End Qa80.

Module QbaU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Definition payload_member off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition extra_data_call:=discard "htr_bytes_list"[payload_member 16;payload_member 24;panLang.Const(n2w 1);hash_chunk 320].
Definition payload_tx_stage:=skip_fields 3 payload_extra_stage.
Definition payload_block_fields:=quote_fields(skip_fields 1 payload_extra_stage).
Example payload_extra_checked:payload_extra_stage=Seq extra_data_call(emit_field_prefix payload_block_fields payload_tx_stage) /\
forallb(field_fits 608)payload_block_fields=true /\List.length payload_block_fields=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition payload_dynamic_site p:=fixed_field_mark p || invokes_name(strlit "htr_bytes_list")p ||
invokes_name(strlit "htr_pbytes")p || invokes_name(strlit "htr_withdrawal")p || invokes_name(strlit "htr_plist_chunks")p ||
invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(excluded_entry payload_dynamic_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap_at {F}(start:state 64 F) low:mapped start ->allocated_through low(globals start) ->
forall p st,reached payload_hash_body start p st ->payload_dynamic_site p=true ->allocated_through low(globals st).
Proof.
intros M Floor p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Lemma extra_data_frame {F}(s t:state 64 F) hp ch pl n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "ch")ch ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(extra_data_call,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(hash_chunk 320) with (increment(strlit "ch")(n2w 320)) in Args;rewrite(increment_eval _ _ _ (n2w 320) Ch) in Args;destruct(eval s(payload_member 16)),(eval s(payload_member 24)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 24) P) Read) as C;rewrite Len in C;injection C as <-;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(function_body guestFn_htr_bytes_list,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(byte_list_hash_frame en z hp (ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite frame_slot_offset;lia) Body) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem payload_extra_prefix {F}(start s t:state 64 F) ch pl scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->
evaluate(payload_extra_stage,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_tx_stage u /\evaluate(payload_tx_stage,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape & Good & _);rewrite Shape in At,E.
destruct(returning_sequence extra_data_call _ _ _ _ eq_refl E) as(z & Call & End).
assert(Here:reached payload_hash_body start extra_data_call s) by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(payload_heap_at start _ M Floor) as Obs;destruct(Obs _ _ Here eq_refl) as(hp & H & Low & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(extra_data_frame s z hp ch pl n scratch (path_mapped _ _ _ _ M Here) H Hi P Ch Len Bound (eq_trans Key Sc) Safe Fit Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
destruct(field_prefix_frame payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold payload_dynamic_site;rewrite Mark;reflexivity)
payload_block_fields Good payload_tx_stage z t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) End)
as(u & Next & Body & Lu & Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia) Sep);left;rewrite frame_slot_offset;lia.
Qed.
End QbaU.

Module Q5r.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Inductive payload_list:=Transactions|Withdrawals.
Definition payload_count_name which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition payload_count_guard key:exp 64:=Cmp Less(loc "i")(loc key).
Definition tx_address:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition tx_len_addr:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition payload_item_call which:=match which with
|Transactions=>discard "htr_pbytes"[panLang.Load One tx_address;panLang.Load One tx_len_addr;request_destination]
|Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;request_destination] end.
Definition payload_item which:=Seq(payload_item_call which)request_increment.
Definition payload_items_loop which:=While(payload_count_guard(payload_count_name which))(payload_item which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with
|While (Cmp Less _ (Var Local n)) _=>if bool_decide(n=strlit key) then Some p else None
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q
|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end
|_=>None end.


Lemma payload_guard_bound {F}(s:state 64 F) key j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit key)(n2w n) ->eval s (payload_count_guard key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [payload_count_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
End Q5r.

Module Qe0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Definition prior_payload_cells {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition tx_length_cell (txs:word 64) j:=(txs+n2w(16*j+8))%w.
Definition tx_lengths (mem:word 64->word_lab 64) txs n:=forall j,j<n ->exists bytes,bytes<=2^32 /\mem(tx_length_cell txs j)=panSem.Word(n2w bytes).
Lemma tx_len_address {F}(s:state 64 F) txs j:has_word s(strlit "txs")txs ->has_word s(strlit "i")(n2w j) ->
eval s tx_len_addr=Some(ValWord(tx_length_cell txs j)).
Proof.
intros T I;cbn [tx_len_addr loc eval extra.OPT_MMAP];rewrite T,I;
change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity.
Qed.
Lemma pbytes_call_frame {F}(s t:state 64 F) src len dest hp out n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pbytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_bytes_frame en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma payload_item_frame {F} which(s t:state 64 F) roots hp scratch j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n roots<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
(which=Transactions ->exists txs,has_word s(strlit "txs")txs /\tx_lengths(memory s)txs n) ->
evaluate(payload_item_call which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=indexed_word roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,indexed_word;rewrite word_mul_n2w,frame_slot_offset by lia;lia. }
assert(De:eval s request_destination=Some(ValWord dest)) by(exact(indexed_eval _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl) as(txs & T & Lengths);destruct(Lengths j Less) as(bytes & Bound & Cell).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One tx_address)),(eval s(panLang.Load One tx_len_addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (tx_len_address s txs j T I) Read) as A;rewrite Cell in A;injection A as <-.
apply(pbytes_call_frame s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia) Run a ltac:(lia) Sep);left;lia.
- apply(installed_record_call s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity) M H Hi De ltac:(lia) Run a ltac:(lia));left;lia.
Qed.
End Qe0.

Module Qbj7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Definition tx_loop_inputs {F} which(s:state 64 F) (roots scratch:word 64) n:=which=Transactions ->
exists txs,has_word s(strlit "txs")txs /\w2n scratch+32<=w2n txs /\w2n txs+16*n<=w2n roots /\tx_lengths(memory s)txs n.
Lemma tx_lengths_preserved {F}(s t:state 64 F) roots scratch n txs:
w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->tx_lengths(memory s)txs n ->
prior_payload_cells s t roots scratch ->tx_lengths(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less) as(bytes & Cap & Cell).
assert(A:w2n(tx_length_cell txs j)=w2n txs+(16*j+8)) by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame (tx_length_cell txs j) ltac:(lia) ltac:(right;lia));exact Cell].
Qed.
Theorem payload_loop_preserves {F} which(s t:state 64 F) roots scratch n:
mapped s ->allocated_through(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->
has_word s(strlit "roots")roots ->has_word s(strlit(payload_count_name which))(n2w n) ->has_word s(strlit "i")(n2w 0) ->
tx_loop_inputs which s roots scratch n ->evaluate(payload_items_loop which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=payload_items_loop which).
assert(Obs:forall st,reached loop s (payload_item_call which)st ->allocated_through(w2n roots)(globals st) /\
FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(runtime_heap_floor loop s _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers ltac:(destruct which;reflexivity)
ltac:(destruct which;reflexivity) Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) loop s q y (proj1 M) ltac:(destruct which;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Entries & _);rewrite(proj2(reached_keeps_key _ _ Entries loop s _ _ (proj1 M) ltac:(destruct which;reflexivity) Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->
has_word st(strlit "roots")roots ->has_word st(strlit(payload_count_name which))(n2w n) ->has_word st(strlit "i")(n2w j) ->
tx_loop_inputs which st roots scratch n ->evaluate(loop,st)=(None,t) ->prior_payload_cells st t roots scratch).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Site Le Rs Ns Is Ts E.
set(g:=payload_count_guard(payload_count_name which));set(body:=payload_item which);
change(evaluate(While g body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st g) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body ltac:(destruct which;reflexivity) _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(payload_guard_bound st _ j n w Le Cap Is Ns G Nz) as Less.
destruct(seq_done _ _ _ _ Step) as(u & Call & Increment).
assert(Here:reached loop s(payload_item_call which)(dec_clock st)) by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here) as((hp & H & Low & High) & Scratch).
pose proof(payload_item_frame which(dec_clock st)u roots hp scratch j n (path_mapped _ _ _ _ M Here) H High Low Rs Is Less Room Scratch Safe
ltac:(intro T;destruct(Ts T) as(ts & K & _ & _ & Sizes);exists ts;exact(conj K Sizes)) Call) as Frame.
destruct(assignment_state _ _ _ _ Increment) as(x & V & Z);assert(Fz:prior_payload_cells st z roots scratch) by(rewrite Z;exact Frame).
pose proof(nested_stride_sound(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j) Is) as Inc.
pose proof(nested_stride_sound(strlit(payload_count_name which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n) Ns) as Count.
pose proof(nested_stride_sound(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs) as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0) in Count,Roots.
assert(Tz:tx_loop_inputs which z roots scratch n).
{ intro T;destruct(Ts T) as(ts & K & Lo & Hi & Sizes);exists ts;split.
- pose proof(nested_stride_sound(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K) as B;rewrite Step,(proj1 WORD_ADD_0) in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(tx_lengths_preserved st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z) by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(IH(clock z) ltac:(lia) z (j+1) eq_refl Back ltac:(lia) Roots Count Inc Tz E) as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl (reached_root _ _) ltac:(lia) R Nw I Tx Run).
Qed.
End Qbj7.

Module Qbj8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR QgY Qf2 Qcv Qjh Qjs QbR.
Import QlB QdG.
Import alignment.
Import Qayx Qbeh.
Import Qazc Qa3K QawR Qi3.
Import QaCV.
Import QbLf QaUu QbyT.
Import QayL.
Lemma reached_payload_allocation {F}root(start s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma reached_payload_mark {F}root(start s t:state 64 F) key tail hp ret:
mapped s ->heap_ptr_at s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qbj8.

Module QbmK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Definition roots_size key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition tx_after_loop:=match payload_tx_stage with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq _ q)))))=>q|_=>panLang.Skip end.
Definition tx_loop_stage:=Seq(payload_items_loop Transactions)tx_after_loop.
Definition tx_index_stage:=Dec(strlit "i")One(panLang.Const(n2w 0))tx_loop_stage.
Definition tx_allocate_stage:=DecCall(strlit "roots")One(strlit "alloc")[roots_size "ntx"]tx_index_stage.
Definition tx_mark_stage:=DecCall(strlit "m2")One(strlit "heap_mark")[]tx_allocate_stage.
Example installed_tx_stage:payload_tx_stage=Dec(strlit "txs")One(payload_member 32)(Dec(strlit "ntx")One(payload_member 40)tx_mark_stage).
Proof. reflexivity. Qed.
Lemma roots_size_value {F}(s:state 64 F) key n:has_word s(strlit key)(n2w n) ->eval s(roots_size key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [roots_size loc eval extra.OPT_MMAP];rewrite N;
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma payload_member_read {F}(s:state 64 F) pl off w v:has_word s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->
eval s(payload_member off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) P) Read) as Cell;
rewrite M in Cell;injection Cell as <-;reflexivity. Qed.
Lemma tx_arrays_bound {F} root(start s t:state 64 F) pl txs n ret:
reached root start payload_tx_stage s ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
evaluate(payload_tx_stage,s)=(Some(panSem.Return ret),t) ->
exists b fin,reached root start tx_mark_stage b /\evaluate(tx_mark_stage,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
memory_globals b=memory_globals s /\has_word b(strlit "txs")txs /\has_word b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->has_word s k w ->has_word b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(declared_return_view _ _ _ _ root start s t ret Site E) as(v & z & Read & Here & Tail & End).
rewrite(payload_member_read s pl 32 txs v P Tx Read) in *.
set(c:=set_var(strlit "txs")(ValWord txs)s) in *.
assert(Pc:has_word c(strlit "pl")pl) by(apply bind_other;[discriminate|exact P]).
destruct(declared_return_view _ _ _ _ root start c z ret Here Tail) as(v2 & fin & Read2 & Inside & Body & End2);
rewrite(payload_member_read c pl 40 (n2w n) v2 Pc N Read2) in *.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply bind_other;[discriminate|apply bind_same]|];split;[apply bind_same|].
intros k w A B H;apply bind_other;[congruence|apply bind_other;congruence].
Qed.
End QbmK.

Module Qbps.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Theorem payload_tx_iteration_frame {F}(start s t:state 64 F) hp scratch txs n ret:
mapped start ->reached payload_hash_body start tx_mark_stage s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->
has_word s(strlit "txs")txs ->has_word s(strlit "ntx")(n2w n) ->tx_lengths(memory s)txs n ->n<=2^32 ->
evaluate(tx_mark_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start tx_after_loop u /\evaluate(tx_after_loop,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "roots")hp /\has_word u(strlit "ntx")(n2w n) /\has_word u(strlit "m2")hp /\w2n hp+32*n+32<=dimword 64 /\
(forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word u k w) /\prior_payload_cells s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(reached_payload_mark payload_hash_body start s t (strlit "m2") tx_allocate_stage hp ret (path_mapped _ _ _ _ M Site) H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:has_word b(strlit "ntx")(n2w n)) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(reached_payload_allocation payload_hash_body start b z (strlit "roots")(roots_size "ntx")tx_index_stage (n*32+32) hp ret Mb Hb Hi
ltac:(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia) (roots_size_value b "ntx" n Nb) At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
destruct(declared_return_view _ _ _ _ payload_hash_body start c z2 ret AtC Index) as(v & fin & Zero & Inside & Body & End3);injection Zero as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c) in *.
destruct(Qau.seq_return_after (payload_items_loop Transactions) tx_after_loop en fin ret (fun x y v X=>byte_flow_sound (payload_items_loop Transactions) eq_refl x y _ X) Body) as(u & Loop & Tail).
assert(Here:reached payload_hash_body start(payload_items_loop Transactions)en) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached payload_hash_body start tx_after_loop u) by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:has_word en(strlit "roots")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word en(strlit "m2")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word en k w).
{ intros k w Rk Mk Ik V;unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact V. }
assert(Ne:has_word en(strlit "ntx")(n2w n)) by(apply Kept;congruence || discriminate).
assert(Me:memory en=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:allocated_through(w2n hp)(globals en)) by(exists(heap_next hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
assert(Frame:prior_payload_cells en u hp scratch).
{ destruct(N.eq_dec n 0) as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold payload_items_loop in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn [evaluate_body] in ZeroLoop.
assert(I0:has_word en(strlit "i")(n2w 0)) by apply bind_same.
cbn [payload_count_guard payload_count_name loc eval] in ZeroLoop;rewrite I0,Ne in ZeroLoop;
injection ZeroLoop as <-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(payload_loop_preserves Transactions en u hp scratch n Mc Floor (eq_trans Key Sc) ltac:(lia) Cap ltac:(lia) R Ne (bind_same _ _ _)
ltac:(intros _;exists txs;split;[apply Kept;congruence || discriminate|rewrite Me;auto]) Loop). }
assert(Save:forall k w,k<>strlit "i" ->has_word en k w ->has_word u k w).
{ intros k w Diff V;assert(Check:nested_stride k(payload_items_loop Transactions)=Some 0).
{ cbn [payload_items_loop payload_item payload_item_call request_increment nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity. }
pose proof(nested_stride_sound k _ 0 Check en w V) as B;rewrite Loop,(proj1 WORD_ADD_0) in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End Qbps.

Module Qbr1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Definition hash_item_roots which:=discard "htr_plist_chunks"[loc "roots";loc(payload_count_name which);loc(payload_count_name which);
hash_chunk(match which with Transactions=>416|Withdrawals=>448 end)].
Definition release_item_roots:=discard "heap_release"[loc "m2"].
Definition withdraw_stage:=skip_fields 2 tx_after_loop.
Example installed_tx_finish:tx_after_loop=Seq(hash_item_roots Transactions)(Seq release_item_roots withdraw_stage).
Proof. reflexivity. Qed.
Lemma release_item_state {F}(s t:state 64 F) mark:code s=guest_table ->has_word s(strlit "m2")mark ->
evaluate(release_item_roots,s)=(None,t) ->memory t=memory s /\heap_ptr_at t mark.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "m2")=Some(ValWord mark)) in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body eval loc set_locals locals ZIP MAP List.map] in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP (REVERSE [(strlit "m",ValWord mark)]) (strlit "m")) with (Some(ValWord mark)) in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _) in Store;[injection Store as <-|discriminate];split;[reflexivity|change(FLOOKUP(globals s |+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma payload_list_finish {F} which(start s t:state 64 F) ch scratch n mark ret tail:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start (Seq(hash_item_roots which)(Seq release_item_roots tail))s ->has_word s(strlit "ch")ch ->
has_word s(strlit "m2")mark ->has_word s(strlit(payload_count_name which))(n2w n) ->n<=2^32 ->
w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->
evaluate(Seq(hash_item_roots which)(Seq release_item_roots tail),s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\
heap_ptr_at u mark /\locals u=locals s /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;
destruct(returning_sequence (hash_item_roots which) _ _ _ _ eq_refl E) as(b & Call & End).
destruct(returning_sequence release_item_roots _ _ _ _ eq_refl End) as(u & Rel & Body).
assert(Here:reached payload_hash_body start(hash_item_roots which)s) by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached payload_hash_body start tail u) by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(payload_heap_at start _ M Floor _ _ Here ltac:(destruct which;reflexivity)) as(hp & H & Low & Hi);destruct length_path_checks as(_ & Keys & _);
pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608) by(destruct which;vm_compute;discriminate || congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off) by(apply frame_slot_offset;lia).
pose proof(chunk_list_call_frame s b (loc "roots")(loc(payload_count_name which))(loc(payload_count_name which))(hash_chunk off) hp scratch (ch+n2w off)%w n (path_mapped _ _ _ _ M Here) H Hi (eq_trans Key Sc) (increment_eval _ _ _ (n2w off) Ch) Nw Cap Safe ltac:(lia) Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L;destruct(release_item_state b u mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)(path_code _ _ (proj1 M) _ _ Here)) ltac:(unfold has_word;rewrite L;exact Mark) Rel) as(Mem & Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(discard_done _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia) Sep);left;lia.
Qed.
End Qbr1.

Module Qbvo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Definition tx_binding_site(p:prog 64):=match p with Dec k _ _ (Dec k2 _ _ _)=>bool_decide(k=strlit "txs") && bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(excluded_entry tx_binding_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem payload_reaches_withdrawals {F}(start s t:state 64 F) ch pl out txs n scratch ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start payload_tx_stage s ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n ch ->tx_lengths(memory s)txs n ->n<=2^32 ->w2n ch+608<=dimword 64 ->
evaluate(payload_tx_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin hp,reached payload_hash_body start withdraw_stage u /\evaluate(withdraw_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
heap_ptr_at u hp /\w2n ch<=w2n hp<=w2n heap_limit /\has_word u(strlit "ch")ch /\has_word u(strlit "out")out /\has_word u(strlit "pl")pl /\
has_word u(strlit "m2")hp /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc At Ch O P Tx Count Safe Low Fit Sizes Cap ChFit E.
assert(Heap:allocated_through(w2n ch)(globals s)).
{ refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ tx_binding_site tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
destruct Heap as(hp & H & Gap & Hi).
destruct(tx_arrays_bound payload_hash_body start s t pl txs n ret At P Tx Count E) as(b & z & Inside & Run & End & Data & Btx & Bn & Kb).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
destruct(payload_tx_iteration_frame start b z hp scratch txs n ret M Inside Hb Hi Sc Safe Low ltac:(lia) Btx Bn
ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Sizes) Cap Run) as(v & fin & Here & Body & End2 & _ & Nv & Mark & _ & Kv & W).
rewrite installed_tx_finish in Here,Body.
assert(Kept:forall k w,k<>strlit "m2" ->k<>strlit "roots" ->k<>strlit "i" ->k<>strlit "txs" ->k<>strlit "ntx" ->has_word s k w ->has_word v k w)
by(intros;apply Kv;auto;apply Kb;auto).
assert(Cv:has_word v(strlit "ch")ch) by(apply Kept;congruence || discriminate).
destruct(payload_list_finish Transactions start v fin ch scratch n hp ret withdraw_stage M Floor Sc Here Cv Mark Nv Cap ChFit Safe Body)
as(u & Next & Tail & Hp & L & W2).
exists u,fin,hp;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|];split;[exact Hp|];split;[lia|].
split;[unfold has_word;rewrite L;exact Cv|];split;[unfold has_word;rewrite L;apply Kept;congruence || discriminate|];
split;[unfold has_word;rewrite L;apply Kept;congruence || discriminate|];split;[unfold has_word;rewrite L;exact Mark|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia) Sep),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qbvo.

Module QbyU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Definition wd_reserve:prog 64:=panLang.Call(Some(Some(Local,strlit "roots"),None))(strlit "alloc")[roots_size "nwd"].
Definition reset_payload_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition wd_after_loop:=match withdraw_stage with Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Definition wd_tail_stage:=skip_fields 2 wd_after_loop.
Definition wd_allocate_stage:=Seq wd_reserve(Seq reset_payload_index(Seq(payload_items_loop Withdrawals)wd_after_loop)).
Example installed_wd_stages:withdraw_stage=Dec(strlit "wd")One(payload_member 48)(Dec(strlit "nwd")One(payload_member 56)wd_allocate_stage) /\
wd_after_loop=Seq(hash_item_roots Withdrawals)(Seq release_item_roots wd_tail_stage).
Proof. split;reflexivity. Qed.
Lemma wd_reserve_view {F}(s t:state 64 F):evaluate(wd_reserve,s)=(None,t) ->
exists vs pc ls sh v z,extra.OPT_MMAP(eval s)[roots_size "nwd"]=Some vs /\lookup_code(code s)(strlit "alloc")vs=Some(pc,(ls,sh)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_var(strlit "roots")v(set_locals(locals s)z).
Proof. intro E;rewrite evaluate_eqn in E;cbn [wd_reserve evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[pc[ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[r|]z] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma wd_reserve_result {F}(s t:state 64 F) hp n:code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nwd")(n2w n) ->n<=2^32 ->evaluate(wd_reserve,s)=(None,t) ->
locals t=locals s |+(strlit "roots",ValWord hp) /\memory t=memory s /\allocated_through(w2n hp)(globals t) /\w2n hp+32*n+32<=dimword 64.
Proof.
intros C H Fit Count Cap E;destruct(wd_reserve_view _ _ E) as(vs & pc & ls & sh & v & z & Args & L & Run & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(roots_size_value s "nwd" n Count) in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?b)=_=>destruct(heap_alloc_return b z (n2w(n*32+32)) v C eq_refl Run) as(ptr & Ptr & Room & Hi & -> & Mem & G) end.
change(heap_ptr_at s ptr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
split;[reflexivity|split;[exact Mem|]];split.
- exists(heap_next hp(n2w(n*32+32)));split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w(n*32+32)))));rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
- pose proof(w2n_lt(heap_next hp(n2w(n*32+32))));lia.
Qed.
End QbyU.

Module QbCG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Theorem payload_withdrawal_frame {F}(start s t:state 64 F) hp ch pl out scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start withdraw_stage s ->heap_ptr_at s hp ->w2n ch<=w2n hp<=w2n heap_limit ->
has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->has_word s(strlit "m2")hp ->
memory s(pl+n2w 56)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->
evaluate(withdraw_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start wd_tail_stage u /\evaluate(wd_tail_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "ch")ch /\has_word u(strlit "pl")pl /\has_word u(strlit "out")out /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc Site H Range Ch P O Mark Len Cap Safe Fit E;destruct installed_wd_stages as(Shape & Last);rewrite Shape in Site,E.
destruct(declared_return_view _ _ _ _ payload_hash_body start s t ret Site E) as(v & z & _ & At & Tail & End).
set(b:=set_var(strlit "wd")v s) in *;assert(Pb:has_word b(strlit "pl")pl) by(apply bind_other;[discriminate|exact P]).
destruct(declared_return_view _ _ _ _ payload_hash_body start b z ret At Tail) as(x & fin & Read & Here & Body & End2).
rewrite(payload_member_read b pl 56 (n2w n) x Pb Len Read) in *.
set(c:=set_var(strlit "nwd")(ValWord(n2w n))b) in *.
destruct(returning_sequence wd_reserve _ _ _ _ eq_refl Body) as(d & Alloc & Part).
destruct(returning_sequence reset_payload_index _ _ _ _ eq_refl Part) as(e & Zero & Part2).
destruct(Qau.seq_return_after (payload_items_loop Withdrawals) _ _ _ _ (fun x y v X=>byte_flow_sound (payload_items_loop Withdrawals) eq_refl x y _ X) Part2) as(f & Loop & After).
destruct(wd_reserve_result c d hp n (path_code _ _ (proj1 M) _ _ Here) H (proj2 Range) (bind_same _ _ _) Cap Alloc) as(L & Mem & ArenaFloor & Size).
destruct(assignment_state _ _ _ _ Zero) as(i0 & Ev & ->);injection Ev as <-;set(en:=set_var(strlit "i")(ValWord(n2w 0))d) in *.
assert(Al:reached payload_hash_body start(Seq(payload_items_loop Withdrawals)wd_after_loop)en)
by(eapply reached_child;[eapply reached_child;[exact Here|apply seq_right_run;exact Alloc]|apply seq_right_run;exact Zero]).
assert(Alp:reached payload_hash_body start(payload_items_loop Withdrawals)en) by(eapply reached_child;[exact Al|apply seq_left_run]).
assert(Back:reached payload_hash_body start wd_after_loop f) by(eapply reached_child;[exact Al|apply seq_right_run;exact Loop]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Alp)) as Key.
assert(Nen:has_word en(strlit "nwd")(n2w n)) by(unfold en,c,b,has_word;cbn [set_var set_locals locals];rewrite L;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ren:has_word en(strlit "roots")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;reflexivity).
pose proof(payload_loop_preserves Withdrawals en f hp scratch n (path_mapped _ _ _ _ M Alp) ArenaFloor (eq_trans Key Sc) Safe Cap ltac:(lia) Ren Nen (bind_same _ _ _) ltac:(discriminate) Loop) as W.
assert(Save:forall k w,k<>strlit "i" ->has_word en k w ->has_word f k w).
{ intros k w Diff V;assert(B:nested_stride k(payload_items_loop Withdrawals)=Some 0) by(cbn [payload_items_loop payload_item payload_item_call request_increment nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity).
pose proof(nested_stride_sound k _ 0 B en w V) as Fw;rewrite Loop,(proj1 WORD_ADD_0) in Fw;exact Fw. }
assert(K:forall k w,k<>strlit "i" ->k<>strlit "roots" ->k<>strlit "nwd" ->k<>strlit "wd" ->has_word s k w ->has_word f k w).
{ intros k w Ki Kr Kn Kw X;apply Save;[exact Ki|];unfold en,has_word;cbn [set_var set_locals locals];rewrite L;unfold c,b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X. }
rewrite Last in Back,After;destruct(payload_list_finish Withdrawals start f fin ch scratch n hp ret wd_tail_stage M Floor Sc Back
ltac:(apply K;congruence || discriminate) ltac:(apply K;congruence || discriminate) (Save (strlit "nwd") (n2w n) ltac:(discriminate) Nen) Cap Fit Safe After)
as(u & Next & Body2 & _ & Lu & W2).
exists u,fin;split;[exact Next|];split;[exact Body2|];split;[exact(eq_trans End End2)|].
split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|];split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|];
split;[unfold has_word;rewrite Lu;apply K;congruence || discriminate|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia) Sep);change(memory d a=memory s a);rewrite Mem;reflexivity.
Qed.
End QbCG.

Module QbGt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Definition payload_balance_call:=discard "htr_pbytes"[payload_member 64;payload_member 72;hash_chunk 544].
Definition finish_payload_fields:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 19);loc "out"].
Definition pre_balance_fields:=quote_fields wd_tail_stage.
Definition post_balance_fields:=quote_fields(skip_fields 3 wd_tail_stage).
Definition payload_last_fields:=emit_field_prefix post_balance_fields(Seq finish_payload_fields release_return).
Example payload_last_shape:wd_tail_stage=emit_field_prefix pre_balance_fields(Seq payload_balance_call payload_last_fields) /\
forallb(field_fits 608)pre_balance_fields=true /\forallb(field_fits 608)post_balance_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma payload_checked_fields {F}(start s t:state 64 F) ch ops tail ret:
mapped start ->allocated_through(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->forallb(field_fits 608)ops=true ->
has_word s(strlit "ch")ch ->reached payload_hash_body start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M F0 Fit Test;refine(field_prefix_frame _ _ _ _ M Fit _ ops Test tail s t ret);
intros p st Path Mark;apply(payload_heap_at start _ M F0 _ _ Path);unfold payload_dynamic_site;rewrite Mark;reflexivity.
Qed.
Lemma payload_container_call {F}(s t:state 64 F) hp out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(finish_payload_fields,s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Hi O Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "out")=Some(ValWord out)) in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pcontainer,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_container_frame en z hp out 19 rv M H Hi _ _ ltac:(lia) Fit Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem payload_final_fields_frame {F}(start s t:state 64 F) ch pl out scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start wd_tail_stage s ->has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
w2n pl+136<=w2n ch ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
memory s(pl+n2w 72)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(wd_tail_stage,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M Floor Sc At Ch P O Gap Fit Safe Room Len Cap E;destruct payload_last_shape as(Shape & Before & After);rewrite Shape in At,E.
destruct(payload_checked_fields start s t ch pre_balance_fields _ ret M Floor Fit Before Ch At E) as(b & Sb & B & Lb & W1).
destruct(returning_sequence payload_balance_call _ _ _ _ eq_refl B) as(z & Bal & Tail).
assert(Here:reached payload_hash_body start payload_balance_call b) by(eapply reached_child;[exact Sb|apply seq_left_run]).
assert(Next:reached payload_hash_body start payload_last_fields z) by(eapply reached_child;[exact Sb|apply seq_right_run;exact Bal]).
destruct(payload_heap_at start _ M Floor _ _ Here eq_refl) as(hp & H & Lo & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(proj1(discard_done _ _ _ _ Bal)) as Lz;assert(Cb:has_word b(strlit "ch")ch) by(unfold has_word;rewrite Lb;exact Ch).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
destruct(ordinary_call_exit _ _ _ _ _ Bal Logic.I) as(vs & pc & ls & rt & rv & zz & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval b(payload_member 64)),(eval b(payload_member 72)) as[val|] eqn:Read;try discriminate Args.
rewrite(payload_member_read b pl 72 (n2w n) val Pb ltac:(rewrite(W1 (pl+n2w 72)%w ltac:(rewrite frame_slot_offset;lia));exact Len) Read) in Read.
assert(D:w2n(ch+n2w 544)%w=w2n ch+544) by(apply frame_slot_offset;lia).
pose proof(pbytes_call_frame b z _ _ _ hp (ch+n2w 544)%w n scratch(path_mapped _ _ _ _ M Here) H Hi (increment_eval _ _ _ (n2w 544) Cb)
Read Cap (eq_trans Key Sc) Safe ltac:(lia) Bal) as W2.
destruct(payload_checked_fields start z t ch post_balance_fields _ ret M Floor Fit After ltac:(unfold has_word;rewrite Lz;exact Cb) Next Tail) as(f & Sf & Finish & Lf & W3).
destruct(returning_sequence finish_payload_fields _ _ _ _ eq_refl Finish) as(y & Hash & Close).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Close) as(last & Release & Done).
assert(EndSite:reached payload_hash_body start finish_payload_fields f) by(eapply reached_child;[exact Sf|apply seq_left_run]).
destruct(payload_heap_at start _ M Floor _ _ EndSite eq_refl) as(hpf & Hf & Low & High).
pose proof(payload_container_call f y hpf out(path_mapped _ _ _ _ M EndSite) Hf High ltac:(unfold has_word;rewrite Lf,Lz,Lb;exact O) Room Hash) as W4.
intros a Old Sep Outside;rewrite(return_zero_state _ _ _ Done);change(memory last a=memory s a);
rewrite(release_mark_memory y last(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ EndSite)) Release).
rewrite(W4 a ltac:(lia) Outside),(W3 a Old),(W2 a ltac:(lia) Sep ltac:(left;lia));exact(W1 a Old).
Qed.
End QbGt.

Module QbGu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Definition payload_hash_allocation:=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body.


Theorem payload_reaches_transactions {F}(s t:state 64 F) hp pl out scratch n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body s payload_tx_stage u /\evaluate(payload_tx_stage,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "pl")pl /\has_word u(strlit "ch")hp /\has_word u(strlit "out")out /\w2n hp+608<=dimword 64 /\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(declared_return_view (strlit "raw") One (payload_member 0) payload_hash_allocation payload_hash_body s s t ret (reached_root _ _) Run)
as(v & z & _ & Site & Alloc & End).
set(b:=set_var(strlit "raw")v s) in *.
destruct(allocated_record_locals b z (strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body hp 608 ret
M H Hi ltac:(vm_compute;reflexivity) ltac:(intro;reflexivity) Alloc) as(c & fin & Here & Ch & Vars & Fit & Mem & Body & End2).
assert(At:reached payload_hash_body s payload_chunks_body c) by(exact(Qaa.reached_trans _ _ _ _ _ _ Site Here)).
assert(Floor:allocated_through(w2n hp)(globals s)) by(exists hp;split;[exact H|lia]).
destruct(payload_static_prefix s c fin hp ret M Floor Fit Ch At Body) as(x & AtX & Bx & Lx & Prefix).
assert(Pc:has_word c(strlit "pl")pl) by(apply(Vars(strlit "pl")pl ltac:(discriminate) ltac:(discriminate));apply bind_other;[discriminate|exact P]).
assert(Oc:has_word c(strlit "out")out) by(apply(Vars(strlit "out")out ltac:(discriminate) ltac:(discriminate));apply bind_other;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix (pl+n2w 24)%w ltac:(rewrite frame_slot_offset;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(payload_extra_prefix s x fin hp pl scratch n ret M Floor Sc Safe Fit ltac:(unfold has_word;rewrite Lx;exact Ch)
ltac:(unfold has_word;rewrite Lx;exact Pc) LenX Bound AtX Bx) as(u & Next & Tail & Lu & W).
exists u,fin;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|].
split;[unfold has_word;rewrite Lu,Lx;exact Pc|];split;[unfold has_word;rewrite Lu,Lx;exact Ch|];split;[unfold has_word;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros a Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End QbGu.

Module Qara.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Definition payload_count_at(mem:word 64->word_lab 64) pl off:=exists n,n<=2^32 /\mem(pl+n2w off)%w=panSem.Word(n2w n).
Definition payload_hash_inputs(mem:word 64->word_lab 64)(pl hp scratch:word 64):=
w2n scratch+32<=w2n pl /\w2n pl+136<=w2n hp /\payload_count_at mem pl 24 /\payload_count_at mem pl 56 /\payload_count_at mem pl 72 /\
exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs /\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32 /\
(0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp /\tx_lengths mem txs ntx.
Lemma earlier_payload_word {F}(s t:state 64 F) hp scratch pl off:w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->off+8<=136 ->
prior_payload_cells s t hp scratch ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w.
Proof. intros Low Gap Off Frame;assert(A:w2n(pl+n2w off)%w=w2n pl+off) by(apply frame_slot_offset;pose proof(w2n_lt hp);lia);apply Frame;[lia|right;lia]. Qed.
Theorem installed_payload_hash_frame {F}(s t:state 64 F) hp pl out scratch ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_hash_inputs(memory s)pl hp scratch ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi P O Sc Room (Low & Gap & (extra & ExtraBound & Extra) & (nwd & WCap & WCount) & (bal & BCap & BCount) &
txs & ntx & Tx & TxCount & TCap & TLow & TFit & Sizes) E.
assert(Safe:w2n scratch+32<=dimword 64) by(pose proof(w2n_lt pl);lia).
assert(Floor:allocated_through(w2n hp)(globals s)) by(exists hp;split;[exact H|lia]).
destruct(payload_reaches_transactions s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b & t1 & At & Body & End & Pb & Ch & Ob & ChFit & W1).
pose proof(earlier_payload_word s b hp scratch pl) as Cell1.
destruct(payload_reaches_withdrawals s b t1 hp pl out txs ntx scratch ret M Floor Sc At Ch Ob Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia) W1);exact Tx) ltac:(rewrite(Cell1 40 Low Gap ltac:(lia) W1);exact TxCount)
Safe TLow TFit ltac:(destruct(N.eq_dec ntx 0) as[->|Pos];[intros j J;lia|exact(tx_lengths_preserved s b hp scratch ntx txs (TLow ltac:(lia)) TFit Sizes W1)]) TCap ChFit Body)
as(c & t2 & roots & Next & Withdraw & End2 & Hr & Range & Cc & Oc & Pc & Mark & W2).
assert(Wc:prior_payload_cells s c hp scratch) by(intros a Old Sep;exact(eq_trans(W2 a Old Sep)(W1 a Old Sep))).
destruct(payload_withdrawal_frame s c t2 roots hp pl out scratch nwd ret M Floor Sc Next Hr Range Cc Pc Oc Mark
ltac:(rewrite(earlier_payload_word s c hp scratch pl 56 Low Gap ltac:(lia) Wc);exact WCount) WCap Safe ChFit Withdraw)
as(u & fin & Here & Tail & End3 & Cu & Pu & Ou & W3).
assert(Wu:prior_payload_cells s u hp scratch) by(intros a Old Sep;exact(eq_trans(W3 a Old Sep)(Wc a Old Sep))).
pose proof(payload_final_fields_frame s u fin hp pl out scratch bal ret M Floor Sc Here Cu Pu Ou Gap ChFit Safe Room
ltac:(rewrite(earlier_payload_word s u hp scratch pl 72 Low Gap ltac:(lia) Wu);exact BCount) BCap Tail) as Last.
intros a Old Sep D;rewrite End,End2,End3,(Last a Old Sep D);exact(Wu a Old Sep).
Qed.
End Qara.

Module QbLg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Definition payload_digest_site p:=invokes_name(strlit "htr_plist_chunks")p || invokes_name(strlit "htr_requests")p || merkle_site p.
Example payload_digest_writers:forallb(excluded_entry payload_digest_site Qcd.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_digest_observation {F}(start:state 64 F) ch scratch:
mapped start ->heap_ptr_at start ch ->w2n ch<=w2n heap_limit ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
forall p st,reached full_request_hash start p st ->payload_digest_site p=true ->
allocated_through(w2n ch)(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intros M H Hi Sc p st Path Mark;split.
- refine(runtime_heap_floor full_request_hash start _ (proj1 M) _ payload_digest_site payload_digest_writers eq_refl eq_refl _ p st Path Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) full_request_hash start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
+ exists ch;split;[exact H|lia].
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(reached_keeps_key _ _ Keys full_request_hash start p st (proj1 M) eq_refl Path));exact Sc.
Qed.
Theorem payload_request_suffix_frame {F}(start s t:state 64 F) ch si rq out scratch n ret:
mapped start ->heap_ptr_at start ch ->w2n ch<=w2n heap_limit ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached full_request_hash start after_payload_hash s ->has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->
w2n scratch+32<=w2n si ->w2n scratch+32<=w2n rq ->w2n si+40<=w2n ch ->w2n rq+80<=w2n ch ->
w2n ch+128<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
memory s(si+n2w 32)%w=panSem.Word rq ->bounded_request_table(memory s)rq ->
evaluate(after_payload_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M Hp Hlim Sc Site Si Ch Out Ss Sr SiFit RqFit ChFit Safe Count Cap Ptr Table E.
destruct(returning_sequence versioned_hashes_call _ _ _ _ eq_refl E) as(u & V & Rest).
destruct(returning_sequence parent_root_copy _ _ _ _ eq_refl Rest) as(b & Copy & End).
destruct(returning_sequence decoded_requests_hash _ _ _ _ eq_refl End) as(y & Hash & Merge).
destruct(returning_sequence payload_root_merge _ _ _ _ eq_refl Merge) as(z & Root & Tail).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(last & Release & Done).
assert(Av:reached full_request_hash start versioned_hashes_call s) by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Au:reached full_request_hash start(Seq parent_root_copy(Seq decoded_requests_hash finish_payload_root))u)
by(eapply reached_child;[exact Site|apply seq_right_run;exact V]).
assert(Ab:reached full_request_hash start(Seq decoded_requests_hash finish_payload_root)b)
by(eapply reached_child;[exact Au|apply seq_right_run;exact Copy]).
assert(Ah:reached full_request_hash start decoded_requests_hash b) by(eapply reached_child;[exact Ab|apply seq_left_run]).
assert(Ar:reached full_request_hash start payload_root_merge y)
by(eapply reached_child;[eapply reached_child;[exact Ab|apply seq_right_run;exact Hash]|apply seq_left_run]).
pose proof(payload_digest_observation start ch scratch M Hp Hlim Sc) as Obs.
destruct(Obs _ _ Av eq_refl) as((hv & Hv & Lv & HighV) & Sv);
destruct(Obs _ _ Ah eq_refl) as((hh & Hh & Lh & HighH) & Sh);
destruct(Obs _ _ Ar eq_refl) as((hr & Hr & Lr & HighR) & _).
pose proof(versioned_hashes_frame s u si ch hv scratch n (path_mapped _ _ _ _ M Av) Hv HighV Sv Si Ch Count Cap ltac:(lia) ChFit V) as Fv.
assert(Slots:forall off,off<=96 ->w2n(ch+n2w off)%w=w2n ch+off) by(intros;apply frame_slot_offset;lia).
assert(S32:w2n(si+n2w 32)%w=w2n si+32) by(apply frame_slot_offset;lia).
pose proof(proj1(discard_done _ _ _ _ V)) as Lu;pose proof(proj1(discard_done _ _ _ _ Copy)) as Lb;pose proof(proj1(discard_done _ _ _ _ Hash)) as Ly.
assert(Chu:has_word u(strlit "ch")ch) by(unfold has_word;rewrite Lu;exact Ch).
pose proof(QdG.copy_call_range u b (hash_chunk 64)(input_field 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32
(path_code _ _ (proj1 M) _ _ Au)(increment_eval _ _ _ _ Chu) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite Slots by lia;lia) Copy) as Fc.
assert(Tu:bounded_request_table(memory u)rq) by(eapply(digest_keeps_request_table s u hv scratch (ch+n2w 32)%w rq Table Sr);[lia|left;rewrite Slots by lia;lia|exact Fv]).
assert(Tb:bounded_request_table(memory b)rq).
{ apply(bounded_table_transport _ _ _ Tu);intros off Sel;assert(K:off+8<=80) by(destruct Sel as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
apply Fc;left;rewrite Slots by lia;rewrite frame_slot_offset;lia. }
assert(Pb:memory b(si+n2w 32)%w=panSem.Word rq).
{ rewrite(Fc (si+n2w 32)%w ltac:(left;rewrite Slots by lia;lia)),(Fv (si+n2w 32)%w ltac:(lia) ltac:(right;lia) ltac:(left;rewrite Slots by lia;lia));exact Ptr. }
pose proof(request_field_hash_frame b y si ch hh rq scratch(path_mapped _ _ _ _ M Ah) Hh HighH Sh
ltac:(unfold has_word;rewrite Lb,Lu;exact Si) ltac:(unfold has_word;rewrite Lb;exact Chu) Pb Sr ltac:(lia) ChFit Tb Hash) as Fh.
assert(Oy:has_word y(strlit "out")out) by(unfold has_word;rewrite Ly,Lb,Lu;exact Out).
pose proof(merkle_call_frame y z (loc "ch")(panLang.Const(n2w 4))(panLang.Const(n2w 4))(loc "out") hr out 4
(path_code _ _ (proj1 M) _ _ Ar) Hr HighR Oy eq_refl ltac:(change(4<=288230376151711744);lia) Safe Root) as Fr.
intros a Old Sep Outside;rewrite(return_zero_state _ _ _ Done);change(memory last a=memory s a);
rewrite(release_mark_memory z last (eq_trans(evaluate_code_invariant _ _ _ _ Root)(path_code _ _ (proj1 M) _ _ Ar)) Release).
rewrite(Fr a ltac:(lia) Outside),(Fh a ltac:(lia) Sep ltac:(left;rewrite Slots by lia;lia)),(Fc a ltac:(left;rewrite Slots by lia;lia)).
exact(Fv a ltac:(lia) Sep ltac:(left;rewrite Slots by lia;lia)).
Qed.
End QbLg.

Module Qbj9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Definition split_order_check:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "first");Cmp Lower(loc "len")(loc "o");Cmp Lower(loc "o")(loc "prev")]).
Lemma split_order_normal {F}(s t:state 64 F) curr first len prev:
code s=guest_table ->has_word s(strlit "o")curr ->has_word s(strlit "first")first ->has_word s(strlit "len")len ->has_word s(strlit "prev")prev ->
evaluate(split_guard,s)=(None,t) ->w2n prev<=w2n curr<=w2n len /\t=s.
Proof.
intros C O A L P E;destruct(passed_ssz_guard_state s t split_order_check (n2w 23) C E) as(G & ->);split;[|reflexivity].
cbn [split_order_check loc eval extra.OPT_MMAP] in G;rewrite O,A,L,P in G;cbn [asm.word_cmp ValWord] in G;rewrite !word_lo_w2n in G.
destruct(N.ltb_spec(w2n curr)(w2n first)),(N.ltb_spec(w2n len)(w2n curr)),(N.ltb_spec(w2n curr)(w2n prev));try discriminate G;lia.
Qed.
Lemma preceding_cell_address arr j:((arr-n2w 8)+n2w((j+1)*16))%w=tx_length_cell arr j.
Proof. unfold tx_length_cell;rewrite <-!word_add_n2w,<-!word_mul_n2w;stack_removeProof.wring. Qed.
Lemma write_descriptor_length {F}(s t:state 64 F) key high low arr j hi lo:
has_word s(strlit "arr")arr ->has_word s key(n2w(j+1)) ->has_word s(strlit high)hi ->has_word s(strlit low)lo ->w2n lo<=w2n hi ->
evaluate(panLang.Store(prior_length_address key)(Op Sub[loc high;loc low]),s)=(None,t) ->
memory t(tx_length_cell arr j)=panSem.Word(n2w(w2n hi-w2n lo)) /\
forall x,x<>tx_length_cell arr j ->memory t x=memory s x.
Proof.
intros A I H L Mono E;pose proof(prior_length_eval s key arr (j+1) A I) as Addr;rewrite preceding_cell_address in Addr.
assert(V:eval s(Op Sub[loc high;loc low])=Some(ValWord(hi-lo)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite H,L;reflexivity).
destruct(stored_word _ _ _ _ _ _ Addr V E) as(_ & W & Frame);split;[rewrite <- (word_sub_w2n hi lo ltac:(apply WORD_LS;exact Mono)),n2w_w2n;exact W|exact Frame].
Qed.
Lemma signed_positive_index {F}(s:state 64 F) j:j<1073741824 ->has_word s(strlit "i")(n2w(j+1)) ->
eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1)).
Proof.
intros Small I;cbn [eval loc];rewrite I;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64)) with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia);change(INT_MIN 64) with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808 (j+1));[lia|];destruct(Z.ltb_spec 0 (Z.of_N(j+1)));[reflexivity|lia].
Qed.
Lemma split_completed_length {F}(s t:state 64 F) arr j prev curr (len:word 64):
has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "o")curr ->has_word s(strlit "prev")prev ->
w2n prev<=w2n curr<=w2n len ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->tx_lengths(memory s)arr(j-1) ->
evaluate(if_previous,s)=(None,t) ->tx_lengths(memory t)arr j.
Proof.
intros A I O P Bounds Cap Small Fit Old E;destruct(N.eq_dec j 0) as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1) by(unfold k;lia).
rewrite J in I;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(signed_positive_index s k ltac:(lia) I) in E.
change(evaluate(previous_length_store,s)=(None,t)) in E.
destruct(write_descriptor_length s t (strlit "i") "o" "prev" arr k curr prev A I O P (proj1 Bounds) E) as(W & Frame).
intros h H;destruct(N.eq_dec h k) as[->|Ne];[exists(w2n curr-w2n prev);split;[lia|exact W]|].
destruct(Old h ltac:(lia)) as(b & B & Read);exists b;split;[exact B|rewrite Frame;[exact Read|]].
intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qbj9.

Module QbGv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Theorem split_row_lengths {F}(s t:state 64 F) arr p len first prev j:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "prev")prev ->has_word s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->tx_lengths(memory s)arr(j-1) ->
evaluate(split_row,s)=(None,t) ->tx_lengths(memory t)arr j /\exists curr,has_word t(strlit "prev")curr /\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite split_row_shape in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Body & ->);destruct(op_returns_word _ _ _ _ Read) as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s) in *.
assert(O:has_word b(strlit "o")curr) by apply bind_same.
assert(K:forall key w,key<>strlit "o" ->has_word s key w ->has_word b key w) by(intros;apply bind_other;congruence).
destruct(seq_done _ _ _ _ Body) as(u & Check & Next).
destruct(split_order_normal b u curr first len prev C O (K (strlit "first") _ ltac:(discriminate) Fst) (K (strlit "len") _ ltac:(discriminate) L)
(K (strlit "prev") _ ltac:(discriminate) Pr) Check) as(Range & Same);subst u.
destruct(seq_done _ _ _ _ Next) as(z & Maybe & Rest).
pose proof(split_completed_length b z arr j prev curr len (K (strlit "arr") _ ltac:(discriminate) A) (K (strlit "i") _ ltac:(discriminate) I) O
(K (strlit "prev") _ ltac:(discriminate) Pr) Range Cap Limit ltac:(lia) Old Maybe) as Sizes.
assert(Kept:forall key w,QaM.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(QaM.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(seq_done _ _ _ _ Rest) as(y & Ptr & Bumps).
assert(Oz:has_word z(strlit "o")curr) by(exact(Kept _ _ eq_refl O)).
assert(Pz:has_word z(strlit "p")p) by(exact(Kept _ _ eq_refl(K (strlit "p") _ ltac:(discriminate) P))).
pose proof(indexed_eval z (strlit "arr")(strlit "i") arr (n2w j) 16
(Kept _ _ eq_refl(K (strlit "arr") _ ltac:(discriminate) A)) (Kept _ _ eq_refl(K (strlit "i") _ ltac:(discriminate) I))) as Addr.
destruct(stored_word _ _ _ _ _ _ Addr (add_locals_eval z "p" "o" p curr Pz Oz) Ptr) as(_ & _ & Frame).
destruct(seq_done _ _ _ _ Bumps) as(f & Prev & Inc);destruct(assignment_state _ _ _ _ Prev) as(pv & V & ->).
change(eval y(loc "o")=Some pv) in V;assert(Oy:has_word y(strlit "o")curr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr)) in Oy;rewrite Oy in V;injection V as <-.
destruct(assignment_state _ _ _ _ Inc) as(iv & _ & ->);split.
- intros k B;destruct(Sizes k B) as(n & Nc & Cell);exists n;split;[exact Nc|];change(memory y(tx_length_cell arr k)=panSem.Word(n2w n)).
rewrite Frame;[exact Cell|];intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell,indexed_word in Eq;rewrite word_mul_n2w,!frame_slot_offset in Eq by lia;lia.
- exists curr;split;[apply leave_word;[discriminate|apply bind_other;[discriminate|apply bind_same]]|lia].
Qed.
End QbGv.

Module QbyV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Lemma split_count_guard {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s split_loop_test=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I N Le Small;cbn [split_loop_test loc eval];rewrite I,N;cbn [ValWord asm.word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem split_loop_lengths {F} arr p len first n:forall (s t:state 64 F) j prev,
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->has_word s(strlit "first")first ->
has_word s(strlit "count")(n2w n) ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->tx_lengths(memory s)arr(j-1) ->
evaluate(While split_loop_test split_row,s)=(None,t) ->tx_lengths(memory t)arr(n-1) /\exists last,has_word t(strlit "prev")last /\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(split_count_guard s j n I Count Le Small) in E.
destruct(N.ltb_spec j n) as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn [ValWord negb] in E;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in E;cbn [negb] in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Bad;destruct r;try discriminate E;contradiction.
- destruct(split_row_lengths (dec_clock s) u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia) ltac:(lia) Old Row) as(Sizes & last & Prev & Last).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(K:forall key w,QaM.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(QaM.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) ltac:(replace(j+1-1) with j by lia;exact Sizes) E).
Qed.
End QbyV.

Module QbmL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Import QbyV QbrZ.
Definition split_answer arr n:=panSem.RStruct[ValWord arr;ValWord(n2w n:word 64)].
Theorem split_written_table {F}(s t:state 64 F) arr p len first n ret:
code s=guest_table ->has_word s(strlit "arr")arr ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->
ret=split_answer arr n /\tx_lengths(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite split_after_reserve_shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init) as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first)) by(apply bind_other;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->has_word s key w ->has_word b key w)
by(intros;unfold b;apply bind_other;[congruence|apply bind_other;congruence]).
destruct(Qau.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_lengths arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) Loop) as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,QaM.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(QaM.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku (strlit "arr") _ eq_refl Ab) as Au;pose proof(Ku (strlit "count") _ eq_refl Nb) as Nu;pose proof(Ku (strlit "len") _ eq_refl Lb) as Lu.
destruct(return_after_store _ _ _ _ _ _ Tail) as(y & Put & End).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Ly.
assert(Ay:has_word y(strlit "arr")arr) by(unfold has_word;rewrite Ly;exact Au).
assert(Ny:has_word y(strlit "count")(n2w n)) by(unfold has_word;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn [split_result evaluate_body eval loc extra.OPT_MMAP] in End;rewrite Ay,Ny in End;cbn [option.OPTION_BIND option_map] in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(tx_lengths(memory y)arr n);destruct(N.eq_dec n 0) as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1) by(unfold k;lia);rewrite Eq in Nu.
destruct(write_descriptor_length u y (strlit "count") "len" "prev" arr k len last Au Nu Lu Prev (Bound ltac:(lia)) Put) as(W & Frame).
intros j J;destruct(N.eq_dec j k) as[->|Ne];[exists(w2n len-w2n last);split;[lia|exact W]|].
destruct(Sizes j ltac:(lia)) as(bytes & SmallB & Read);exists bytes;split;[exact SmallB|rewrite Frame;[exact Read|]].
intro D;apply(f_equal w2n) in D;unfold tx_length_cell in D;rewrite !frame_slot_offset in D by lia;lia.
Qed.
End QbmL.

Module QcuW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Import QbyV QbrZ.
Import QbmL ProtectedGlobal.
Theorem allocated_split_lengths {F}(s t:state 64 F) hp p len first n ret:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
has_word s(strlit "first")first ->has_word s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
ret=split_answer hp n /\tx_lengths(memory t)hp n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en z _ val (proj1 M) eq_refl Run) as(arr & Ptr & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s arr) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(heap_next hp(n2w n*n2w 16)%w)) in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64) with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end;pose proof(mapped_preserved _ _ _ _ Run M) as Mb.
assert(C:code b=guest_table) by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->has_word s k w ->has_word b k w) by(intros k w Ne V;unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(heap_next hp(n2w n*n2w 16)%w)) as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(split_written_table b fin hp p len first n ret C (bind_same _ _ _) (K (strlit "p") _ ltac:(discriminate) P)
(K (strlit "len") _ ltac:(discriminate) L)(K (strlit "first") _ ltac:(discriminate) Fst)(K (strlit "count") _ ltac:(discriminate) Nw) Small Cap ltac:(lia) Tail) as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(heap_next hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound (strlit "heap_ptr") _ (@routine_keeps_global_sound F (strlit "heap_ptr") 4) split_after_reserve eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcuW.

Module QbPP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Import QbyV QbrZ.
Import QbmL ProtectedGlobal.
Import QcuW.
Import ast.
Definition ssz_check_at_head(p:prog 64):=match p with Seq q _=>q|_=>panLang.Skip end.
Definition split_shift_count:=panLang.Shift Lsr(loc "first")(panLang.Const(n2w 2)):exp 64.
Lemma split_nonempty_layout {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_nonempty,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=split_answer hp n /\tx_lengths(memory t)hp n /\allocated_through(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(returning_sequence (ssz_check_at_head split_nonempty) split_first_decl _ _ _ eq_refl E) as(u & Low & Decl).
destruct(passed_ssz_guard_state s u _ (n2w 20)(proj1 M) Low) as(_ & ->).
destruct(returned_decl (strlit "first") One split_first_value split_first_tail _ _ _ Decl) as(v & z & R & Body & ->).
destruct(installed_split_first F s v R) as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s) in *.
destruct(returning_sequence (ssz_check_at_head split_first_tail) (Dec(strlit "count")One split_shift_count split_count_tail) _ _ _ eq_refl Body) as(w & Checked & Counted).
destruct(passed_ssz_guard_state b w _ (n2w 21)(proj1 M) Checked) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted) as(v & fin & Count & More & ->).
assert(Fb:has_word b(strlit "first")first) by apply bind_same.
cbn [split_shift_count loc eval] in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b) in *.
destruct(returning_sequence (ssz_check_at_head split_count_tail) split_array_site _ _ _ eq_refl More) as(y & Lim & Alloc).
destruct(passed_ssz_guard_state c y _ (n2w 22)(proj1 M) Lim) as(_ & ->).
assert(Small:w2n cnt<1073741824) by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->has_word s k w ->has_word c k w) by(intros;unfold c,b;apply bind_other;[congruence|apply bind_other;congruence]).
exists(w2n cnt);split;[exact Small|];exact(allocated_split_lengths c fin hp p len first (w2n cnt) ret M H Hi
(K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)(K (strlit "len") _ ltac:(discriminate) ltac:(discriminate) L)
ltac:(apply bind_other;[discriminate|exact Fb]) ltac:(rewrite n2w_w2n;apply bind_same) Small Cap Alloc).
Qed.
Theorem installed_split_lengths {F}(s t:state 64 F) hp p len ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=split_answer arr n /\n<1073741824 /\tx_lengths(memory t)arr n /\(0<n ->arr=hp) /\allocated_through(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0) then n2w 1 else n2w 0))) by(cbn [loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn split_first_guard s) in E;change split_first_guard with (If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) in E;cbn [evaluate_body] in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s) with
|(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n heap_limit);lia]].
- change(match evaluate(panLang.Skip,s) with |(None,u)=>evaluate(split_nonempty,u)|(Some _ as r,u)=>(r,u) end=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn panLang.Skip s) in E;destruct(split_nonempty_layout s t hp p len ret M H Hi P L Cap E) as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End QbPP.

Module QaYL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Import QbyV QbrZ.
Import QbmL ProtectedGlobal.
Import QcuW.
Import ast.
Import QbPP QaV8.
Definition payload_split_tail:=match payload_split_binding with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition payload_tx_start:exp 64:=Op Add[loc "p";loc "o_txs"].
Definition payload_tx_bytes:exp 64:=Op Sub[loc "o_wd";loc "o_txs"].
Example payload_split_instruction:payload_split_binding=DecCall(strlit "txs")(Comb[One;One])(strlit "ssz_split_var_list")
[payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)]payload_split_tail.
Proof. reflexivity. Qed.
Lemma payload_split_lookup (a l lim:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_split_var_list")[ValWord a;ValWord l;ValWord lim]=Some(pc,(ls,rt)) -> pc=split_ssz_body /\ ls=(FEMPTY |+ (strlit "p",ValWord a) |+ (strlit "len",ValWord l) |+ (strlit "lim",ValWord lim)).
Proof. assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem payload_split_result {F}(s t:state 64 F) hp p lo hi out:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->
evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists arr n (b last:state 64 F),n<1073741824 /\tx_lengths(memory b)arr n /\(0<n ->arr=hp) /\
allocated_through(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(split_answer arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
cbn [extra.OPT_MMAP payload_tx_start payload_tx_bytes loc eval] in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M) in Look;destruct(payload_split_lookup _ _ _ _ _ _ Look) as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32) by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(installed_split_lengths en z hp (p+(lo+n2w 0))%w (hi-lo)%w val M H Fit ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) ltac:(unfold has_word;cbn [set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) B Call) as(arr & n & -> & Small & Sizes & Where & Heap) end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(mapped_preserved _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End QaYL.

Module Qa3N.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Qly Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QajD Qaly Qez Qalc QalG Qju Qck QgR Qf2 Qcv Qjh Qjs QbR.
Import Qaq8 QabX QakI.
Import QaBm QgY Qcd QcZ Qaug.
Import QasP.
Import QaCn Qalv.
Import QaEJ QaBl Qaqr.
Import QlB Qayx Qazc QayL.
Import QaHR QapU Qaq9 QaBQ QaFM.
Import QaxC QaHS.
Import QaJe.
Import QaJV.
Import QazP Qgr Qji.
Import QazQ QaCV Qxz QdV.
Import QaNe QaNf Qazd QaoW.
Import QaN0.
Import QaOP QPy.
Import QawM Q2I QaNc QaNd.

Import QaQz Qg8 Qau.
Import QaEK QaDE.
Import Qi3 QaC QaMq.
Import QaBR QaTo.
Import QaUv.
Import QaVl.
Import QaJf QaV9 QaNY.
Import QaWa QaPG.
Import QaYK.
Import QaZ4 QaoW QaZ5.
Import Qa1o.
Import Qa2C Qa2D.
Import Qa3L.
Import Qa3M Qazd.
Import Qa5c.
Import QaxC.
Import Qa8Z Qa80.
Import QbaU.
Import QbaT QazQ QcE QaF QaN.
Import Q5r QazP.
Import Qe0.
Import Qbj7 Qbj8.
Import QbmK.
Import Qbps.
Import Qbr1.
Import Qbvo.
Import QbyU.
Import QbCG.
Import QbGt QbGu.
Import Qara QbLg.
Import QgX QOf QPi.
Import Qbj9.
Import QbGv.
Import QbyV QbrZ.
Import QbmL ProtectedGlobal.
Import QcuW.
Import ast.
Import QbPP QaV8.
Import QaYL.
Definition payload_nwd_call:=match payload_split_tail with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem payload_transaction_fields {F}(s t:state 64 F) pl arr n out:has_word s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(split_answer arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->tx_lengths(memory s)arr n ->
evaluate(payload_split_tail,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\tx_lengths(memory u)arr n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(payload_nwd_call,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(u & Save & End).
destruct(store_keeps_bindings _ _ _ _ Put) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Save) as(Lu & Gu).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr)) by(cbn [eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n))) by(cbn [eval loc];rewrite Lb,Tx;reflexivity).
destruct(stored_word s b _ _ _ _ (increment_eval s (strlit "pl") pl (n2w 32) P) F0 Put) as(_ & W0 & R0).
destruct(stored_word b u _ _ _ _ (increment_eval b (strlit "pl") pl (n2w 40) Pb) F1 Save) as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
intros j J;destruct(Sizes j J) as(bytes & Bound & V);exists bytes;split;[exact Bound|rewrite Frame;[exact V| |]];
intro Eq;apply(f_equal w2n) in Eq;unfold tx_length_cell in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qa3N.

Module QbmM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgX QaI Qcy QaC Qba QaM Qhj Qaj Q64 QaVi.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa5b QaBR QPy Qa3N QaYL.
Import QaU Qau Qcn.
Import QaEK QaDE Qgr QawM Q2I.
Theorem payload_validated_offsets {F}(s t:state 64 F) offs len extra tx wd bal ret:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "fixed")(n2w 540) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 4) ->
memory s(indexed_word offs(n2w 0)8)=panSem.Word extra ->memory s(indexed_word offs(n2w 1)8)=panSem.Word tx ->
memory s(indexed_word offs(n2w 2)8)=panSem.Word wd ->memory s(indexed_word offs(n2w 3)8)=panSem.Word bal ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C O X L Count E0 E1 E2 E3 E.
assert(Next:forall k a b,k+1<4 ->memory s(indexed_word offs(n2w k)8)=panSem.Word a ->
memory s(indexed_word offs(n2w(k+1))8)=panSem.Word b ->w2n a<=w2n b).
{ intros k a b K A B;destruct(installed_ssz_offset_order s t offs (n2w 540) len 4 k ret C O X L Count K ltac:(lia) E)
as(x & y & Rx & Ry & Bound);rewrite A in Rx;rewrite B in Ry;congruence. }
destruct(installed_ssz_offset_range s t offs (n2w 540) len 4 3 ret C O X L Count ltac:(lia) ltac:(lia) E) as(last & Read & Range).
rewrite E3 in Read;injection Read as <-;split;[exact(Next 0 extra tx ltac:(lia) E0 E1)|];split;[exact(Next 1 tx wd ltac:(lia) E1 E2)|];split;[exact(Next 2 wd bal ltac:(lia) E2 E3)|lia].
Qed.
Definition payload_offsets_call:prog 64:=panLang.Call(Some(None,None))(strlit "ssz_check_offsets")
[Var Global(strlit "ssz_offs");panLang.Const(n2w 4);panLang.Const(n2w 540);loc "len"].
Lemma payload_offsets_lookup (scratch len:word 64) pc ls rt:
lookup_code guest_table(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 4);ValWord(n2w 540);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 4)) |+ (strlit "fixed",ValWord(n2w 540)) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate].
Qed.
Theorem payload_check_validates {F}(s t:state 64 F) scratch len extra tx wd bal:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "len")len ->
memory s(indexed_word scratch(n2w 0)8)=panSem.Word extra ->memory s(indexed_word scratch(n2w 1)8)=panSem.Word tx ->
memory s(indexed_word scratch(n2w 2)8)=panSem.Word wd ->memory s(indexed_word scratch(n2w 3)8)=panSem.Word bal ->
evaluate(payload_offsets_call,s)=(None,t) ->
w2n extra<=w2n tx /\w2n tx<=w2n wd /\w2n wd<=w2n bal /\w2n bal<=w2n len.
Proof.
intros C G L E0 E1 E2 E3 Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP eval loc] in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(payload_offsets_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(payload_validated_offsets en z scratch len extra tx wd bal rv C eq_refl eq_refl eq_refl eq_refl E0 E1 E2 E3 Body) end.
Qed.
End QbmM.

Module Qbka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgX QaI Qcy QaC Qba QaM Qhj Qaj Q64 QaVi.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa5b QaBR QPy Qa3N QaYL.
Import QaU Qau Qcn.
Import QaEK QaDE Qgr QawM Q2I.
Import Q5p QbmM QaJf QJ Qaa.
Fixpoint store_payload_offsets off(keys:list string)(tail:prog 64):prog 64:=
match keys with []=>tail|k::ks=>Seq(panLang.Store(scratch_field off)(loc k))(store_payload_offsets(off+8)ks tail) end.
Fixpoint scratch_values(mem:word 64->word_lab 64)(scratch:word 64)(off:N)(values:list(word 64)):Prop:=
match values with []=>True|x::xs=>mem(scratch+n2w off)%w=panSem.Word x /\scratch_values mem scratch(off+8)xs end.
Lemma store_payload_offsets_sound {F} keys:forall off tail (s t:state 64 F) scratch (v:string->word 64) ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->has_word s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off ->memory u a=memory s a) /\
(forall root start,reached root start (store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(return_after_store _ _ _ _ _ _ E) as(b & Put & Run).
destruct(stored_word s b _ (loc k) _ (v k) (scratch_field_address s scratch off G)(L k (or_introl eq_refl)) Put) as(_ & W & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G) ltac:(intros key K;unfold has_word;rewrite Loc;apply L;right;exact K) ltac:(lia) Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off) by(apply frame_slot_offset;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by lia;exact W|exact Fields]|].
split;[intros a B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n) in Eq;lia|].
split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body].
Qed.
Definition payload_offset_names:=["o_extra";"o_txs";"o_wd";"o_bal"].
Definition payload_offset_stage:=match after_raw_install with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition payload_checked_tail:=match payload_offset_stage with Seq _ (Seq _ (Seq _ (Seq _ (Seq _ q))))=>q|_=>panLang.Skip end.
Example installed_offset_writes:payload_offset_stage=store_payload_offsets 0 payload_offset_names(Seq payload_offsets_call payload_checked_tail).
Proof. reflexivity. Qed.
End Qbka.

Module QcMc.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q5q QawM QaEK QaDE Qgr Qau Qao Q2I Qi3 Q1R.
Lemma request_offsets_lookup(scratch len:word 64)pc ls rt:
lookup_code guest_table(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord len]=Some(pc,(ls,rt)) ->
pc=offsets /\ls=(FEMPTY |+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 3)) |+ (strlit "fixed",ValWord(n2w 44)) |+ (strlit "len",ValWord len)).
Proof. assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Lemma request_interval_order {F}(s t:state 64 F) scratch lo vh rq len:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "nlen")len ->
memory s(scratch+n2w 0)%w=panSem.Word lo ->memory s(scratch+n2w 8)%w=panSem.Word vh ->memory s(scratch+n2w 16)%w=panSem.Word rq ->
evaluate(check_request_offsets,s)=(None,t) ->w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros C G L E0 E1 E2 E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP loc eval] in Args;rewrite L,G in Args;injection Args as <-.
rewrite C in Look;destruct(request_offsets_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(installed_ssz_offset_order entry z scratch (n2w 44) len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(a & b & A & B & H).
pose proof(installed_ssz_offset_order entry z scratch (n2w 44) len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(c & d & C1 & D & I).
destruct(installed_ssz_offset_range entry z scratch (n2w 44) len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Body) as(e & J & End).
change(memory s(scratch+n2w 0)%w=panSem.Word a) in A;change(memory s(scratch+n2w 8)%w=panSem.Word b) in B;
change(memory s(scratch+n2w 8)%w=panSem.Word c) in C1;change(memory s(scratch+n2w 16)%w=panSem.Word d) in D;change(memory s(scratch+n2w 16)%w=panSem.Word e) in J.
rewrite E0 in A;rewrite E1 in B,C1;rewrite E2 in D,J;injection A as <-;injection B as <-;injection C1 as <-;injection D as <-;injection J as <-;lia.
Qed.
End QcMc.

Module QaK4.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qbka QcMc Q5q QabW QaA Qf8 Qbl Qag Qab Qau.
Definition new_request_offsets:=["o_pl";"o_vh";"o_rq"].
Lemma request_offset_instructions:payload_offsets_site=store_payload_offsets 0 new_request_offsets (Seq check_request_offsets input_payload_binding).
Proof. reflexivity. Qed.
Theorem checked_request_binding {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached QG.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached QG.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_payload_offsets_sound new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & _ & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached QG.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End QaK4.

Module QbyW.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qae Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Q6q Qag QaIs Q8D QaIt QaL QgX Qau QaU QaB.
Import Qat QaGi Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU Qoc Qn5 Qaj QlI QaC.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qbpq Qak Qk2 Qwf.
Import QHT Qbvm Qly QbyS QbPO QaK4 QaI Qae Qab.
Definition request_decoder_view input (start final:state 64 HostMemory) base scratch:=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in let np:=(base+n2w 18)%w in
exists b z n ret,reached QG.entry_call start request_payload_declarations b /\
evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),z) /\memory final=memory z /\
has_word b(strlit "np")np /\has_word b(strlit "nlen")n /\has_word b(strlit "si")si /\
FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at b pl /\
w2n np+w2n n<=w2n si /\w2n scratch+32<=w2n np /\w2n si+96<=w2n pl /\w2n pl<=w2n heap_limit /\
input_window b np input 18 (w2n n).
Theorem decoded_request_view input (start final:state 64 HostMemory) base scratch:
mapped start ->stateless_input_bytes input start final base scratch ->payload_start input=62 /\request_decoder_view input start final base scratch.

Proof.
intros M (en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
set(n:=n2w(LENGTH input):word 64) in *;change(guest_input_length input) with (w2n n) in *.
change(w2n si<=2952790016) in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n) by(unfold stop;rewrite <- (n2w_w2n n) at 1;apply frame_slot_offset;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64) by(change(w2n scratch+16<18446744073709551616);lia).
destruct(checked_outer_input input start en last scratch base n stop ret M Visit Sc ltac:(lia) P Len ltac:(lia) Bytes Ev)
as(First & outer & R1 & E1 & G1 & P1 & N1 & Fit1 & Cells1).
destruct(outer_allocation_data start outer last scratch (base+n2w 2)%w (n-n2w 2)%w si stop ret M R1
ltac:(rewrite G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G1;exact Hp) P1 N1 ltac:(lia) Cap Fit1 E1)
as(alloc & done1 & wit & R2 & E2 & M1 & G2 & P2 & O & W & Fit2 & Cells2).
destruct(allocated_request_words start alloc done1 scratch (base+n2w 2)%w wit si ret M R2
ltac:(rewrite G2,G1;exact Sc) ltac:(unfold heap_ptr_at in *;rewrite G2,G1;exact Hp) P2 O W ltac:(lia) Cap E2)
as(b & done2 & R3 & E3 & M2 & G3 & SiRoom & Hi & Si & Np & Nlen & Min & Cells3).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16) with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18) by(apply frame_slot_offset;change(w2n base+18<18446744073709551616);lia).
assert(Window:input_window b (base+n2w 18)%w input (request_start input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes (18+j) ltac:(lia)) as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j)) by(apply frame_slot_offset;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j /\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j /\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(Dom:memaddrs b=memaddrs en) by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en) by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by (try lia;intro Eq;apply(f_equal w2n) in Eq;lia);exact Original. }
pose proof(checked_payload_start input start b done2 scratch (base+n2w 18)%w (wit-n2w 16)%w stop ret M R3
ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc) Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia) E3) as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem (eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold heap_ptr_at;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem decoded_payload_coordinate input (start final:state 64 HostMemory) base scratch:
mapped start ->stateless_input_bytes input start final base scratch ->payload_start input=62.
Proof. intros M View;exact(proj1(decoded_request_view input start final base scratch M View)). Qed.
Local Opaque guestAst evaluate_decls stateless_input_bytes.
Theorem installed_payload_start input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
payload_start input=62.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run) as(base & scratch & _ & Bytes).
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(decoded_payload_coordinate input (set_clock k s0) t base scratch M Bytes).
Qed.
End QbyW.

Module Q8E.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qan QbY Qcn QaR QeV QG Qao Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qcl QgT Qaf QU.
Import QgN QaV QeW Qcy QaL.
Import Qcz QkT Qcp Qa5.
Import QcZ Qa0.
Import QaM QY QbD Qat Qa8 Qfi Qay Qae QgQ Qag Qls Qm5 Qaj QZ Qa9 QQ Qnf Qbi Qbp.
Import Parameters.
Import lemmas.
Import Qlc Qdk Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import Qn9.
Import Qj6 Qc2 Qes Qh0 Qeo QaA QdT QaP QaW Qho QbW.
Import QaU QEQ QgK Qzq QiV QpG Qnk.
Import Qbu Qb6 QGj Qbs Qw8 QDj Qv5 QdC Qbq.
Import QFV QFp Qfi QbK Qbo QEB QwP Qko Qcz.
Import QGa Qaa.
Import QbH.
Import Qba Qau Qcg Qft Qg5 Qm2 QmH QwK Qeb Qe9 Qgi Qi8 QcF Qad Qtz QsT Qpd QaD.
Import alignment.
Import Qpk Qah Qb5 QeQ QrN QdQ.
Local Opaque guest_table guestAst evaluate.
Import Qn8 QcM QfP.
Import QrF.
Import Qg5 QmH.
Import QuY QaP Qgr.
Import QYN QhO QjE.


Import QXK Qab.
Import QsL Q2w.
Import Q2Z QZz QaG QbT QdG QeJ QlM QTX Qhj.
Import Q1j Qa1 QaZ Q0g Qgg.
Import QAK Qap.
Import Qnj Qfo QZ QU QbQ.
Import asm.
Import Q3g Qsh QaB QOM QUo.
Import QYt.
Import QZH Qfn.
Import Q4a.
Import QTY Qzr QIT QoH.
Import QaA QcD.
Import Q59.
Import Qdb.
Import Q5Q Qci.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Q63 Qt1.
Import Qf8 Qbl Qce Q5a Q62 QjY.

Import Qgr QZ QcD.
Import QdV QP8 QPi QPn.
Import QOf QcM.
Import QQ8 QaU.
Import Q5p QPy Qhj QgX.
Import Q1R Q64 Q8X.
Import Qaio.
Import Q6p QabW.
Import Q5q.
Import QahQ.
Import Q6r Q6q.
Import Q7D.
Import Q8C Q2I.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QON QadE Q9A Q4o.
Import Qam8 Q8D Qaed Qzg.
Import Qae9 Qafo Qafn QadT.
Import Qagw Qae5 Qk2 QkZ QmS Qnk.
Import Qapd Qag8 Qahw QabX QafU QaeR Qak Qav QMP Qwf QLy Qbc.
Import QAK.
Import Qez QHT Qbpq Qoc Q65 QH7 QaYI Qly.
Definition attempt_mark(p:prog 64):=match p with
|Dec k _ _ (Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") && bool_decide(f=strlit "validate_headers")
|_=>false end.
Example attempt_mark_body:attempt_mark(function_body guestFn_run_attempt)=true.
Proof. reflexivity. Qed.
Example attempt_excluded_callers:forallb(excluded_entry attempt_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition attempt_crosses_decoder (q:prog 64):=forall F root(start s u:state 64 F) p,
mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->
exists d c,reached root start input_call d /\evaluate(input_call,d)=(None,c) /\reached after_decode c p u.
Lemma attempt_crosses_sequence a b:excludes_site attempt_mark outside_array_callers a=true ->
attempt_crosses_decoder b ->attempt_crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ attempt_excluded_callers _ _ _ _ (proj1(path_mapped _ _ _ _ M At)) X Tail);congruence.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->attempt_crosses_decoder b ->attempt_crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->
attempt_crosses_decoder b ->attempt_crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At)) as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(excluded_reach _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M (reached_child _ _ _ _ _ _ At Edge) Tail Mark).
Qed.
Lemma attempt_crosses_input:attempt_crosses_decoder(Seq input_call after_decode).
Proof.
intros F root start s u p M At Path Mark;destruct(reach_first _ _ _ _ Path) as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ attempt_excluded_callers input_call _ p u (proj1(path_mapped _ _ _ _ M At)) eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_attempt_crosses_decoder:attempt_crosses_decoder(function_body guestFn_main).
Proof. repeat first[exact attempt_crosses_input|apply attempt_crosses_sequence;[reflexivity|]|apply attempt_crosses_allocation;[reflexivity|]|apply attempt_crosses_declaration;[reflexivity|]]. Qed.
Import QbyW Qn5.
Definition request_admitted input:= (request_start input =? 18) && (payload_start input =? 62) && (guest_input_length input <=? 134217712).
Theorem installed_attempt_admitted input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(function_body guestFn_run_attempt) u ->request_admitted input=true.
Proof.
intros D Path;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_attempt_crosses_decoder HostMemory _ start _ u _ M Site Tail attempt_mark_body) as(d & c & At & Run & Suffix).
unfold request_admitted;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(installed_request_start input ctxt s0 k d c D At Run)|exact(installed_payload_start input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(installed_copy_limit input ctxt s0 k d c D At Run).
Qed.
Import QNB.
End Q8E.

Module QQy.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Import Qgw QZ4 Q0W QPa QIu.
Definition root_startup:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition driver_allowance:N:=10^83.
Definition message_seed_at (driver:N):=depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup) |+ (strlit "run_frames",driver).
Definition message_helpers:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition message_table_at driver:=fold_left add_counted_call message_helpers (message_seed_at driver).


Import QrC Qg3 QbW Qxh QdD Q1s QbhY QaFj Qvc Qay QU QcE.
Import alignment.


Example startup_budget_checked:entry_quote bounded_inverse_dispatch=Some root_startup.
Proof. vm_compute;reflexivity. Qed.


Definition message_price:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.


Local Opaque depth_table root_startup driver_allowance guest_table function_body.
End QQy.

Module Q66.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Import Qgw QZ4 Q0W QPa QIu.
Import QQy Qbf QbF QuP QHn QcE QbW Q1s QdD QbyG QaF Qg3.
Definition frame_helpers:=List.map strlit [
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].




Definition frame_iteration_price:=89571714699644032633136825656356630775826095516828596769357053642407980.






Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End Q66.

Module Q6a.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import QbVt QbVn QrV Qgw QdD Qg3 QrC QaF QcE QbW QT QN.
Open Scope N_scope.
Import Qxh Qq2.
Import panSem.
Import QSU QasJ QJ.
Definition incorporation_calls (builder merge:N) f :=
if decide (f=strlit "update_builder_from_tx") then Some builder else
if decide (f=strlit "merge_tx_into_block") then Some merge else None.
Definition incorporation_quote a b := normal_quote (incorporation_calls a b) (function_body guestFn_incorporate_tx_into_block).
Definition incorporation_work := 6+builder_work+block_merge_work.
Example checked_incorporation_quote : incorporation_quote builder_work block_merge_work=Some incorporation_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table builder_work block_merge_work.
End Q6a.

Module QXv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaN QgH QaF Qg3 QT QN QQ QcE Qq2.
Open Scope N_scope.

Import Qay Qfz QdD.
Import Q0o.
Import Ast.
Import QLI QbW QrV Qgw.
Import QUT Qajj Qtv.
Local Opaque guest_table.
Import Qa3I Qzq.
Import Qa2z.
Import QDj.
Import Qaa5 QZG Q6a Qbs Qo0 Qao Qb3 QeC QJ Qa5 QbA Qaa.






Lemma loop_enters_children {F} root (start s u:state 64 F):
reached root start tx_loop s -> enters_loop tx_guard s=true -> evaluate(tx_iteration,dec_clock s)=(None,u) ->
reached root start tx_iteration (dec_clock s) /\ reached root start tx_loop u.
Proof.
intros R G B;unfold enters_loop in G;destruct (eval s tx_guard) as [[[w]|xs|name xs]|] eqn:E;try discriminate.
apply Bool.andb_true_iff in G as [W C];apply Bool.negb_true_iff in W,C.
assert (NZ:w<>n2w 0) by (intro Z;assert (K:bool_decide(w=n2w 0)=true) by (apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End QXv.

Module Qa6F.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Definition message_allowance:N:=10^84.






Import Qaa QIu QdD QbA Qaj QXv.
Definition funded_tx_price:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.


Local Opaque funded_tx_price full_incorporation_work message_allowance helper_lookup sender_table hash_precompile_table.
End Qa6F.

Module QWj.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Import Qgw QZ4 Q0W QPa QIu.
Import QQy Qbf QbF QuP QHn QcE QbW Q1s QdD QaF Qg3.
Import Q66 QUT Qi2 Qa6F QbyG.
Definition decoder_frame_seed decoder:=(depth_table |+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",root_startup))
|+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+truncate_cost (2^64)).
Definition decoder_frame_table decoder:=fold_left add_counted_call frame_helpers (decoder_frame_seed decoder).
Definition decoder_frame_quote decoder:=normal_quote(normal_lookup(decoder_frame_table decoder)) frame_iteration.
Definition ordered_row:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:decoder_frame_quote public_decoder_work=Some ordered_row.
Proof. vm_compute;reflexivity. Qed.
Local Opaque depth_table root_startup guest_table function_body witness_decode_work truncate_cost.
End QWj.

Module QHL.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QZG Q0z QJV QPO Qao.
Import QWj Qa6F QIu QXv Q6a.
Definition transaction_calls msg incorporation f:=if bool_decide(f=strlit "process_message_call") then Some msg
else if bool_decide(f=strlit "incorporate_tx_into_block") then Some incorporation
else helper_lookup sender_table hash_precompile_table f.
Definition transaction_cost msg inc:=framed_quote(transaction_calls msg inc) 2 tx_body.
Local Opaque guest_table merge_body tx_body helper_lookup sender_table hash_precompile_table function_body framed_quote.
Theorem transaction_cost_sound {F} root (start:state 64 F) msg inc price:
transaction_cost msg inc=Some price ->
reached_budget root start (function_body guestFn_process_message_call) msg ->
reached_budget root start merge_body inc ->reached_budget root start tx_body price.
Proof.
intros Q Msg Build;apply(reached_framed_quote root start (transaction_calls msg inc) 2);[|exact Q].
assert(Helpers:reached_env root start (helper_lookup sender_table hash_precompile_table)).
{ intros f ps p sh n D P;apply everywhere_reached;exact(tx_helpers_sound _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some inc else helper_lookup sender_table hash_precompile_table f).
assert(Merge:reached_env root start merge_calls).
{ unfold merge_calls;refine(reached_override root start _ (strlit "incorporate_tx_into_block") [] merge_body One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Build. }
change(reached_env root start (fun f=>if bool_decide(f=strlit "process_message_call") then Some msg else merge_calls f)).
refine(reached_override root start _ (strlit "process_message_call") [(strlit "msg",One)] (function_body guestFn_process_message_call) One _ Merge _ _).
- vm_compute;reflexivity.
- intros n [= <-];exact Msg.
Qed.
End QHL.

Module Q8f.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QaMr.
Definition sorted_bal_price:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End Q8f.

Module QaUw.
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
Import QT QU QaI QaU QN QbQ Qa9 QoY Qnj QdQ QaZ QZ Qau.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qfo Qat QgQ Qay Qcu QaDD Qhl QcS QQ Qek.
Import QasK Qe2 QaC.
Import Qnk Qh0.
Import QZR Qae QG4.
Import Parameters.
Import alist.
Import Qi3 QaK2 QaNW QZ Qnk Qat QaB.
Import QxQ.
Import QJ QU QdQ QaM QaI QbQ QaZ QyE.
Import Qky Qag Qce QY Qg8.
Import Qat1 QasL Qeu.
Import QyJ Qaf.
Import QgS Qjc Qg6 QcE Qlj Qla Qjk Qav6 QQ QaF Qg3 QjP.
Import Qk4 Qhi Qgw QdD Qaz9 Q1s QbW Qxh QIu Qip.
Definition loop_extra p ticks cap :=(4+segment_price p ticks)*cap.








Definition packed_delete_cost:=635392250123051364570218746521627260942264.
Definition bounded_fill_cost:=1759453929110314608297175695559076690031691968793.




Local Opaque trie_ops_table segment_price guest_table evaluate.








Definition packed_set_cost:=4621034552770935630870110555890394588754577.
Definition packed_root_cost:=1759453929110314609384625226431293441707975661135.
End QaUw.

Module Qbh2.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QaMr.
Import Q8f Qa6F.
Import QQy QPO Qao.
Import Q66 Qi2 Qgw.
Import QjP Qaz9.
Import QH7 QkZ QNB QaYC.
Import HostMemory.
Import Qbf.
Section Prices.
Variables message_price transaction_price:N.
Definition outside_at_price:=remaining_prices message_price full_incorporation_work sorted_bal_price layout_root_work.







Local Opaque sorted_bal_price guest_table.


End Prices.
End Qbh2.

Module Qbkb.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QPO QaF QaN Qao.
Definition transaction_count_cap:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*transaction_count_cap.
End Qbkb.

Module Qdap.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QawR QdQ QPO.
Import QbLe Qhi QaMr QcE QJ QQ QaF QaN QYr QbA.
Definition signed_local a b:exp 64:=Cmp Less (Var Local(strlit a))(Var Local(strlit b)).
Definition test_nonzero (e:exp 64):=Cmp NotEqual (Const(n2w 0)) e.
Definition both_taken (p q:exp 64):=Op And [test_nonzero p;test_nonzero q].
Lemma both_taken_sound {F} (s:state 64 F) p q w:
eval s(both_taken p q)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0 /\ b<>n2w 0.
Proof.
cbn [both_taken test_nonzero eval extra.OPT_MMAP].
destruct(eval s p) as [[[a]| | ]|] eqn:P;try discriminate.
destruct(eval s q) as [[[b]| | ]|] eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=b)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
- cbn [ValWord word_cmp] in E;change (bool_decide(n2w 0=n2w 0:>word 64)) with true in E.
destruct(bool_decide(n2w 0=a)) in E;change (Some(ValWord(n2w 0))=Some(ValWord w)) in E;injection E as <-;reflexivity.
Qed.
Definition signed_cursor_sum {F} (s:state 64 F):=
ordered_index signed_index s (strlit "i")+ordered_index signed_index s (strlit "j").
Definition merge_limit:=2*(dimword 64-1).
Lemma merge_guard_slots {F} (s:state 64 F) w:eval s (fst merge_parts)=Some(ValWord w) ->w<>n2w 0 ->
exists a b,cursor_slots (strlit "i")(strlit "j") s a b /\ signed_index a<dimword 64-1 /\ signed_index b<dimword 64-1.
Proof.
intros G Nz;destruct(both_taken_sound s (signed_local "i" "mid")(signed_local "j" "right") w G Nz)
as (x & y & X & Y & Nx & Ny).
destruct(signed_guard_taken _ _ _ _ X Nx) as (a & A & I).
destruct(signed_guard_taken _ _ _ _ Y Ny) as (b & B & J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.

Lemma signed_cursor_values {F} (s:state 64 F) a b:cursor_slots(strlit "i")(strlit "j") s a b ->
signed_cursor_sum s=signed_index a+signed_index b.
Proof.
intros(A & B);unfold signed_cursor_sum;rewrite(ordered_index_word _ _ _ _ A),(ordered_index_word _ _ _ _ B);reflexivity.
Qed.
Theorem merge_loop_work {F} root (start:state 64 F) price:
reached_budget root start (snd merge_parts) price ->
reached_budget root start (sort_loop merge_parts) (row_cost merge_parts price merge_limit).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>merge_limit-signed_cursor_sum st).
eapply N.le_trans with (m:=row_cost merge_parts price (rank s));[|unfold row_cost,rank;nia].
eapply(ranked_fine_work statement_steps (fst merge_parts)(snd merge_parts)
(fun st n=>reached root start (sort_loop merge_parts) st /\ mapped st /\ n=rank st) price);
[|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u (Here & Map & ->) G NZ Fuel B Nt.
destruct(merge_guard_slots st v G NZ) as (a & b & Slots & I & J).
assert(Room:signed_cursor_sum st<merge_limit) by(rewrite(signed_cursor_values _ _ _ Slots);unfold merge_limit;lia).
split.
- intros h H;refine(Cost (dec_clock st) res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as [exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(no_continue_checked (snd merge_parts) eq_refl _ _ B)].
pose proof(merge_advances (dec_clock st) u a b Slots B) as Step.
assert(Grow:signed_cursor_sum u=signed_cursor_sum st+1).
{ rewrite(signed_cursor_values _ _ _ Slots);destruct Step as [Step|Step];rewrite(signed_cursor_values _ _ _ Step).
- rewrite(signed_index_step a 1 (dimword 64-1) I ltac:(vm_compute;reflexivity));lia.
- rewrite(signed_index_step b 1 (dimword 64-1) J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(mapped_preserved _ _ _ _ B Map) eq_refl).
Qed.
End Qdap.

Module QbCH.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QawR QdQ QPO.
Import QbLe Qhi QaMr QcE QJ QQ QaF QaN QYr QbA.
Import Qdap QxI Qgw QdD Qfz Qjc.
Definition pass_loop_price g p:=match sort_leaf p with
|Some k=>match g with Cmp Less _ _=>framed_iteration g p k
|_=>Some((statement_steps(While g p)+k)*merge_limit) end
|None=>None end.
Definition merge_pass_quote:=normal_quote_using pass_loop_price bal_fixed (snd left_parts).
Lemma leaf_budget {F} root (start:state 64 F) p n:sort_leaf p=Some n ->reached_budget root start p n.
Proof. intro C;exact(reached_quote_sound root start _ _ (reached_bal_fixed _ _) p n (default_loops _) C). Qed.
Local Opaque bal_fixed sort_leaf.
Lemma copy_signed_row {F} root (start:state 64 F) parts:
(parts=copy_i_parts \/ parts=copy_j_parts) ->
forall e,pass_loop_price(fst parts)(snd parts)=Some e ->
reached_budget root start (sort_loop parts)(statement_steps(sort_loop parts)+e).
Proof.
intros [Ei|Ej] e Q;subst parts;unfold pass_loop_price in Q;
destruct(sort_leaf _) as [n|] eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with sort_leaf (snd ?parts)=Some ?num => eapply (framed_iteration_price (reached root start) (fst parts)(snd parts) num e) end;[intros;eapply reached_child;eassumption|exact Q|];
exact(leaf_budget root start _ _ C).
Qed.
Lemma merge_signed_row {F} root (start:state 64 F):forall e,pass_loop_price (fst merge_parts)(snd merge_parts)=Some e ->
reached_budget root start (sort_loop merge_parts)(statement_steps(sort_loop merge_parts)+e).
Proof.
intros e Q;unfold pass_loop_price in Q;destruct(sort_leaf(snd merge_parts)) as [n|] eqn:C;[|discriminate].
change(Some((statement_steps(sort_loop merge_parts)+n)*merge_limit)=Some e) in Q;injection Q as <-.
apply merge_loop_work;exact(leaf_budget root start _ _ C).
Qed.
Theorem merge_pass_sound {F} n:merge_pass_quote=Some n ->
@fine_budget F statement_steps (snd left_parts) n.
Proof.
intros Q s r t k M;refine(reached_quote_with_loops (snd left_parts) s _ _ (reached_bal_fixed _ _) _ _ _ Q _ r t k (reached_root _ _) M).
cbn [snd left_parts loop_parts width_parts outer_loops List.nth function_body guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(merge_signed_row (snd left_parts) s).
- exact(copy_signed_row (snd left_parts) s copy_i_parts (or_introl eq_refl)).
- exact(copy_signed_row (snd left_parts) s copy_j_parts (or_intror eq_refl)).
Qed.
Definition merge_pass_price:=21778071765242379273892757087213689503233.
Example merge_pass_checked:merge_pass_quote=Some merge_pass_price.
Proof. vm_compute;reflexivity. Qed.
End QbCH.

Module QbLh.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import QgH.
Definition swap_work:=match sort_leaf swap_tail with Some cost=>cost|None=>0 end.
Example swap_checked:sort_leaf swap_tail=Some swap_work.
Proof. vm_compute;reflexivity. Qed.
End QbLh.

Module Q6M.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import QgH.
Import QbLh Qacr.
Definition sort_fn:=function_body guestFn_sort_elems.
Definition sort_remainder:=match sort_fn with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ q))))))=>q|_=>Skip end.
Definition width_tail:=Seq(sort_loop width_parts) sort_remainder.
Definition sort_n_budget {F} p cost:=forall (s:state 64 F) n,mapped s ->has_word s(strlit "n") n ->
w2n n<=4294967296 ->work_at s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@sort_n_budget F p price ->
@sort_n_budget F (Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P (set_var key v s) n M);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.







Definition sort_small_guard:=match sort_fn with Seq a _=>a|_=>Skip end.
Definition opt_price (o:option N):=match o with Some n=>n|None=>0 end.


Lemma sort_guard_checked:sort_leaf sort_small_guard=Some(opt_price(sort_leaf sort_small_guard)).
Proof. vm_compute;reflexivity. Qed.
End Q6M.

Module QRB.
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
Import Qa1 QU QT QdD Qw3 Qfz QaF QQ QN Qg3 Qgw Qm4 QId QLI QcE QmS Qk2 QPV QdQ Qq2 QgH QaN.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import QajC Qacr QaeP Q0o Qakm QDN QgE Qtv.
Import QkZ.
Import Qagb Qhv QrV QqU Qafl.
Import list.

Import Qg6 Qu3 Qfn QkZ.
Import QH7 QPN Qxh.
Import QKz QvI Qrv QbW.
Import Qy3 Qahu QIx QvT.
Import QanM.
Import QrI QIu.
Import QrO QYr.
Import QPO QJ QaqL QAb QaUw QuB.
Definition full_root_calc u d w:=framed_quote (state_calls u d w) 3 (function_body guestFn_compute_state_root).
Lemma full_root_budget {F} root (start:state 64 F) u d w n:
reached_budget root start (function_body guestFn_mpt_set) u ->
reached_budget root start (function_body guestFn_mpt_root) d ->
reached_budget root start (function_body guestFn_mpt_from_witness) w ->
full_root_calc u d w=Some n ->reached_budget root start (function_body guestFn_compute_state_root) n.
Proof.
intros U D W Q;refine(reached_framed_quote root start (state_calls u d w) 3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold state_calls;destruct(bool_decide(f=strlit "mpt_set")) eqn:S.
{ apply bool_decide_spec in S;subst;intros [= <-];use_decl Decl "mpt_set" guestFn_mpt_set [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)] One U. }
destruct(bool_decide(f=strlit "mpt_root")) eqn:T.
{ apply bool_decide_spec in T;subst;intros [= <-];use_decl Decl "mpt_root" guestFn_mpt_root [(strlit "m",One);(strlit "out",One)] One D. }
destruct(bool_decide(f=strlit "mpt_from_witness")) eqn:E.
{ apply bool_decide_spec in E;subst;intros [= <-];use_decl Decl "mpt_from_witness" guestFn_mpt_from_witness [(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)] One W. }
intros V;apply everywhere_reached;exact(root_lookup_sound _ _ _ _ _ Decl V).
Qed.



Definition full_root_price:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End QRB.

Module QbLi.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QawR Qcy.
Definition normal_finish {F} p (s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma enter_word_decl {F} key e body (s:state 64 F) w:eval s e=Some(ValWord w) ->
normal_finish body (set_var key (ValWord w)s) ->normal_finish (Dec key One e body) s.
Proof.
intros V (u & B);unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by (apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q (s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A (u & B);exists u;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma zero_while {F} g p (s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn [evaluate_body];rewrite G;reflexivity. Qed.
Lemma unclamped_zero {F} key (s:state 64 F) n:
has_word s(strlit "n") n ->has_word s key(n2w 0) ->evaluate(clamp_to_n key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn [clamp_to_n evaluate_body eval loc];rewrite Nn,Zero;
cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64)) with 0;replace (w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma assign_existing {F} k e (s:state 64 F) old w:has_word s k old ->eval s e=Some(ValWord w) ->
normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn [evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with |-context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold has_word in *;cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first [assumption|reflexivity].
Lemma copy_guard_zero {F} (s:state 64 F) i j:has_word s i (n2w 0) ->has_word s j (n2w 0) ->
eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn [eval];rewrite A,B;reflexivity. Qed.
Lemma merge_guard_zero {F} (s:state 64 F):has_word s(strlit "i")(n2w 0) ->has_word s(strlit "mid")(n2w 0) ->
has_word s(strlit "j")(n2w 0) ->has_word s(strlit "right")(n2w 0) ->eval s(fst merge_parts)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst merge_parts) with (Op And [Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn [eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma zero_sort_left_finishes {F} (s:state 64 F) n:has_word s(strlit "n") n ->
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->normal_finish(snd left_parts)s.
Proof.
intros Nn Left Width;rewrite left_row_shape;unfold add_clamped.
Ltac add_zero:=apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval extra.OPT_MMAP];unfold has_word in *;
cbn [locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_ |- _=>rewrite H end;reflexivity|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
add_zero;apply skip_prefix;[eapply (unclamped_zero _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with |-normal_finish _ ?st=>change (normal_finish (Dec(strlit "i") One(loc "left")(Dec(strlit "j") One(loc "mid")(Dec(strlit "k") One(loc "left")
(Seq(sort_loop merge_parts)(Seq(sort_loop copy_i_parts)(Seq(sort_loop copy_j_parts)finish_left)))))) st) end.
do 3 (apply(enter_word_decl _ _ _ _ (n2w 0));[cbn [eval loc];zero_slot|]).
apply skip_prefix;[apply zero_while;apply merge_guard_zero;zero_slot|].
do 2 (apply skip_prefix;[apply zero_while;apply copy_guard_zero;zero_slot|]).
apply(assign_existing _ _ _ (n2w 0)(n2w 0));[zero_slot|cbn [eval loc];zero_slot].
Qed.
End QbLi.

Module Qci5.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QawR Qcy.
Import QbLi.
Lemma clipped_zero n:clipped n (n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64)) with 0;replace(w2n n<?0) with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma zero_guard_value {F} (s:state 64 F) n:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "n") n ->
eval s(fst left_parts)=Some(ValWord(if (n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst left_parts) with (Cmp Less(loc "left")(loc "n"));cbn [eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem zero_width_timeout {F} (s:state 64 F) n r t:
has_word s(strlit "left")(n2w 0) ->has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n") n ->
(n2w 0<n)%w=true ->evaluate(sort_loop left_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s) as fuel;revert s r t Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s r t -> L Width Nn Pos E;unfold sort_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(zero_guard_value s n L Nn),Pos in E;change (negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E.
destruct(clock s=?0) eqn:C;[injection E as <- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(zero_sort_left_finishes (dec_clock s) n Nn L Width) as (u & B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B) as Fuel;change(clock u<=clock s-1) in Fuel.
apply(IH (clock u) ltac:(lia) u r t eq_refl);try assumption.
- pose proof(sort_left_step (dec_clock s) u _ _ _ L Width Nn B) as Next;rewrite !clipped_zero in Next;exact Next.
- exact(kept_word (strlit "width")(snd left_parts)(dec_clock s) u _ eq_refl B Width).
- exact(kept_word (strlit "n")(snd left_parts)(dec_clock s) u _ eq_refl B Nn).
Qed.
End Qci5.

Module QbPQ.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import Qci5.
Definition halfword:N:=9223372036854775808.
Definition full_left_inputs {F} (s:state 64 F) n w l:=
has_word s(strlit "n")n /\has_word s(strlit "width")w /\has_word s(strlit "left")l /\
w2n n<halfword /\0<w2n w<=halfword /\w2n l<=w2n n.
Lemma full_left_advances {F} (s t:state 64 F) n w l bit:
full_left_inputs s n w l ->eval s(fst left_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd left_parts,dec_clock s)=(None,t) ->exists next,full_left_inputs t n w next /\w2n l<w2n next.
Proof.
intros(Nn & W & L & Size & Width & Range) G Nz Run.
assert(Less:w2n l<w2n n) by(apply(small_signed_lt s _ _ l n bit L Nn);try assumption;change(INT_MIN 64) with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w)) by(apply clipped_value;unfold halfword in *;lia).
exists next;split;[|lia];unfold full_left_inputs;split;[exact(kept_word (strlit "n")(snd left_parts)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word (strlit "width")(snd left_parts)(dec_clock s)t w eq_refl Run W)|].
split;[exact(sort_left_step (dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition full_left_work:=row_cost left_parts merge_pass_price halfword.
Lemma full_left_pass {F} (s:state 64 F) n w l:mapped s ->full_left_inputs s n w l ->
work_at s (sort_loop left_parts) full_left_work.
Proof.
intros M H r t k E NT W;set(inv:=fun (st:state 64 F) d=>mapped st /\ exists left,full_left_inputs st n w left /\ d=halfword-w2n left).
eapply N.le_trans with (m:=row_cost left_parts merge_pass_price (halfword-w2n l));[|unfold full_left_work,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst left_parts)(snd left_parts) inv merge_pass_price);
[|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u (Map & old & Inputs & ->) G NZ Fuel Run Good.
split.
- intros h Grade;exact(merge_pass_sound merge_pass_price merge_pass_checked (dec_clock st) result u h Map Run Good Grade).
- destruct Inputs as (Nn & Wh & L & Size & Width & Range).
assert(Less:w2n old<w2n n) by(eapply small_signed_lt;[exact L|exact Nn|change(INT_MIN 64) with halfword;lia|change(INT_MIN 64) with halfword;lia|exact G|exact NZ]).
destruct result as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd left_parts)) by(rewrite left_row_shape;unfold add_clamped;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ destruct(full_left_advances st u n w old bit ltac:(repeat first [assumption|split]) G NZ Run) as (next & Inputs & Grow).
exists(halfword-w2n next);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|exists next;auto]].
Qed.
End QbPQ.

Module QbyX.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import Qci5.
Import QbPQ QbLh QbLi.
Definition width_word (e:N):word 64:=n2w(2^e).
Lemma width_value e:e<=63 ->0<w2n(width_word e)<=halfword.
Proof.
intro Le;unfold width_word;rewrite w2n_n2w.
assert(B:2^e<=2^63) by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^63) with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma next_width_word e:(width_word e*n2w 2)%w=width_word (N.succ e).
Proof. unfold width_word;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition full_width_row:=2+(1+(full_left_work+swap_work)).
Lemma power_width_work {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "width")(width_word e) ->has_word s(strlit "n")n ->w2n n<halfword ->e<=63 ->
work_at s (snd width_parts) full_width_row.
Proof.
intros M Wh Nn Size Exp;rewrite width_row_shape;intros r t k E NT W;
refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as <-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(seq_after_work st width_prefix swap_tail full_left_work swap_work).
- apply(full_left_pass st n (width_word e)(n2w 0) M);unfold full_left_inputs,has_word,st;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first [assumption|reflexivity|apply width_value;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget swap_tail z swap_tail swap_work swap_checked z res fin cost (reached_root _ _) _);exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma width_guard_value {F} (s:state 64 F) n w:
has_word s(strlit "width")w ->has_word s(strlit "n")n ->eval s(fst width_parts)=Some(ValWord(if (w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma active_zero_width {F} (s t:state 64 F) n bit r:
has_word s(strlit "width")(n2w 0) ->has_word s(strlit "n")n ->
eval s(fst width_parts)=Some(ValWord bit) ->bit<>n2w 0 ->
evaluate(snd width_parts,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(width_guard_value s n _ W Nn) in G;destruct((n2w 0<n)%w) eqn:Pos;[|injection G as <-;contradiction].
rewrite width_row_shape in E;rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true) by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals (locals s |+ (strlit "left",ValWord(n2w 0))) s) with st in E.
destruct(evaluate(Seq width_prefix swap_tail,st)) as [res mid] eqn:Seq;injection E as <- _.
rewrite evaluate_eqn in Seq;cbn [evaluate_body] in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(width_prefix,st)) as [out fin] eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(zero_width_timeout st n out fin);[| | |exact Pos|exact Pass];
unfold st,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
subst;injection Seq as <- _;reflexivity.
Qed.
End QbyX.

Module Qb11.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import Qci5.
Import QbPQ QbLh QbLi.
Import QbyX QgH.
Definition whole_width_loop:=row_cost width_parts full_width_row 65.
Theorem nonnegative_width_loop {F} (s:state 64 F) n e:mapped s ->
has_word s(strlit "n") n ->has_word s(strlit "width")(width_word e) ->w2n n<halfword ->e<=64 ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun (st:state 64 F) d=>mapped st /\ has_word st(strlit "n")n /\
exists exp,exp<=64 /\has_word st(strlit "width")(width_word exp) /\d=65-exp).
eapply N.le_trans with (m:=row_cost width_parts full_width_row (65-e));[|unfold whole_width_loop,row_cost;nia].
eapply(ranked_fine_work statement_steps (fst width_parts)(snd width_parts) inv full_width_row);
[|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u (Map & Nslot & exp & Bound & Width & ->) G Nz Fuel Run Good.
destruct(N.eq_dec exp 64) as [->|Ne].
{ change(width_word 64) with (n2w 0:word 64) in Width.
exfalso;apply Good;exact(active_zero_width (dec_clock st) u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(power_width_work (dec_clock st)n exp Map Width Nslot Size ltac:(lia) res u h Run Good Grade).
- destruct res as [exit|];[destruct exit|];try solve[lia].
+ exfalso;assert(Free:continuing_free(snd width_parts)) by(rewrite width_row_shape;repeat first [apply decl_cont_free|apply seq_cont_free|solve[intros F0;apply while_no_continue]|solve[intros F0;apply no_continue_checked;reflexivity]]).
exact(Free F _ _ Run).
+ exists(65-N.succ exp);split;[lia|split;[exact(mapped_preserved _ _ _ _ Run Map)|]].
split;[exact(kept_word (strlit "n")(snd width_parts)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite <-next_width_word;exact(sort_width_step (dec_clock st) u (width_word exp) Width Run)|reflexivity]].
Qed.
Lemma large_signed_guard n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64)) with 1%Z;unfold Zs.
destruct(N.leb_spec (INT_MIN 64)(w2n n)) as [On|Off];[|change(INT_MIN 64) with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem initial_width_loop {F} (s:state 64 F) n:mapped s ->has_word s(strlit "n")n ->
has_word s(strlit "width")(n2w 1) ->work_at s(sort_loop width_parts)whole_width_loop.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases (w2n n) halfword) as [Small|Large].
- exact(nonnegative_width_loop s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W.
unfold enters_loop in W;rewrite(width_guard_value s n _ Wh Nn),(large_signed_guard n Large) in W.
change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
End Qb11.

Module Q7E.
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
Import QU QSE Qgz QT QN QaM QXj Qjc QaB QaZ Qcy.
Open Scope N_scope.
Import QdQ QPO.
Import QbLe QaMr QcE QJ QQ QaF QaN QYr QbA.
Import QawR.
Import Qav6 Qhi QbCH Qa3K Qtv Qfz Qw3 QxI QdD.
Import Qci5.
Import QbPQ QbLh QbLi.
Import QbyX QgH.
Import Qb11 Q6M Qacr.
Lemma width_ready {F} (s:state 64 F):mapped s ->has_word s(strlit "width")(n2w 1) ->
work_at s(sort_loop width_parts) whole_width_loop.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n")) as [v|] eqn:Nn;[destruct v as [a|fs|nm fs];[destruct a as [n];exact(initial_width_loop s n M Nn Wh)| |]|].
all: assert(G:eval s(fst width_parts)=None) by(change(fst width_parts) with (Cmp Less(loc "width")(loc "n"));cbn [eval loc];rewrite Wh,Nn;reflexivity).
all: intros r t k E Nt W;unfold sort_loop in W;rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W;rewrite G in W;change(Some(statement_steps(sort_loop width_parts)+0)=Some k) in W;injection W as <-;unfold whole_width_loop,row_cost;lia.
Qed.
Definition sort_budget {F} p k:=@fine_budget F statement_steps p k.
Lemma whole_width_start {F}:@sort_budget F (Dec(strlit "width") One(Const(n2w 1)) width_tail)
(2+(1+(whole_width_loop+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as <-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(seq_after_work st (sort_loop width_parts) sort_remainder whole_width_loop 3825909825659).
- apply width_ready;[exact M|unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget sort_remainder u sort_remainder 3825909825659 _ u out fin cost (reached_root _ _) _).
+ vm_compute;reflexivity.
+ exact(mapped_preserved _ st _ _ Run M).
Qed.
Lemma whole_decl {F} key sh e p cost:@sort_budget F p cost ->
@sort_budget F (Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(fine_decl_at _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P (set_var key v s) o u h M).
Qed.
Lemma whole_bind {F} key sh f args p a b:bal_fixed f=Some a ->@sort_budget F p b ->
@sort_budget F (DecCall key sh f args p)(statement_steps(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(returned_binding_work_at _ _ _ _ _ _ _ s (fun _ _=>True) M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(bal_fixed_sound _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P (set_var key v(set_locals(locals s)u)) rr tt kk Map).
Qed.
Lemma whole_prefix {F} a b k rest:sort_leaf a=Some k ->@sort_budget F b rest ->@sort_budget F (Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply seq_after_work.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk (reached_root _ _) M).
- intros u Run rr tt kk;exact(P u rr tt kk (mapped_preserved a s u None Run M)).
Qed.
Definition whole_sort_quote:=normal_quote_using (fun (_:exp 64) (_:prog 64)=>Some((statement_steps(sort_loop width_parts)+full_width_row)*65)) bal_fixed sort_fn.
Definition whole_sort_price:=opt_price whole_sort_quote.
Lemma total_cast {F} p x y:@sort_budget F p x ->x=y ->@sort_budget F p y.
Proof. intros S <-;exact S. Qed.
Theorem whole_sort_sound {F}:@sort_budget F sort_fn whole_sort_price.
Proof.
eapply total_cast.
- unfold sort_fn,function_body;cbn [guestFn_sort_elems body].
eapply whole_prefix;[exact sort_guard_checked|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "heap_mark")=Some 2)|].
eapply whole_bind;[exact (ltac:(vm_compute;reflexivity):bal_fixed(strlit "alloc")=Some 84)|].
do 2 eapply whole_decl;exact(@whole_width_start F).
- vm_compute;reflexivity.
Qed.
End Q7E.

Module Qdaq.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ QZ4 QUT QIu Q1s Qgw QdD QbW QrC Qg3.
Open Scope N_scope.
Definition storage_path:=map strlit ["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=depth_table |+ (strlit "decode_witness_to_mpt",public_decoder_work).
Definition storage_table:=fold_left add_counted_call storage_path storage_seed.
Definition storage_price_opt:=normal_lookup storage_table(strlit "idx_start_storage").
Definition shared_index_price:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque guest_table depth_table public_decoder_work.
Lemma storage_path_env {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_env root s (normal_lookup storage_table).
Proof.
intro Paid;unfold storage_table;apply(fold_property add_counted_call (fun m=>reached_env root s(normal_lookup m)) (add_counted_reached root s)).
unfold storage_seed;apply(reached_put root s depth_table (strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (function_body guestFn_decode_witness_to_mpt) One public_decoder_work).
- intros f ps p sh n D Q;apply everywhere_reached;exact(depth_env _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:storage_price_opt=Some shared_index_price.
Proof. vm_compute;reflexivity. Qed.
Lemma shared_index_budget {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_idx_start_storage) shared_index_price.
Proof.
intro H;refine(storage_path_env root s H (strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)] _ (Comb [One;One;One;One]) _ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End Qdaq.

Module Q8Y.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ QZ4 QUT QIu Q1s Qgw QdD QbW QrC Qg3.
Open Scope N_scope.
Import QaF Qq2 Qdaq QaLO QasJ Q6a QSU QYr Qxh QQ.
Example shared_index_matches:shared_index_price=storage_index_work.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_lookup function_body storage_index_work builder_table builder_work block_merge_work guest_table incorporation_work.
Lemma witness_builder {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_update_builder_from_tx) builder_work.
Proof.
intro W;apply(@reached_counted_quote F root s builder_calls 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold builder_calls in Q;destruct(decide _) as [->|Diff].
- apply (f_equal (fun x:option N=>match x with Some j=>j|None=>0 end)) in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;rewrite <-shared_index_matches;exact(shared_index_budget root s W).
- apply everywhere_reached;exact(builder_table_sound _ _ _ _ _ D Q).
Qed.
Lemma witness_incorporation {F} root (s:state 64 F):
reached_budget root s (function_body guestFn_decode_witness_to_mpt) public_decoder_work ->
reached_budget root s (function_body guestFn_incorporate_tx_into_block) incorporation_work.
Proof.
intro H;apply (@reached_quote_sound F root s (loop_extra_price statement_steps) (incorporation_calls builder_work block_merge_work));[|apply default_loops|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold incorporation_calls in Q;destruct(decide _) as [->|other].
- injection Q as <-.
assert(D:FLOOKUP guest_table(strlit "update_builder_from_tx")=Some([],(function_body guestFn_update_builder_from_tx,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact(witness_builder root s H).
- destruct(decide _) as [->|];[injection Q as <-|discriminate].
assert(D:FLOOKUP guest_table(strlit "merge_tx_into_block")=Some([],(function_body guestFn_merge_tx_into_block,One))) by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;apply everywhere_reached,block_merge_budget.
Qed.
End Q8Y.

Module Qbkc.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QaMr.
Import Q8f Qa6F.
Import QQy QPO Qao.
Import Q66 Qi2 Qgw.
Import QjP Qaz9.
Import QH7 QkZ QNB QaYC.
Import HostMemory.
Import Qbf.
Import QaUw Qbh2 QWj QasK Qly QLy.
Import QZS.
Definition capped_message_price:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.


Definition capped_tx_price:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End Qbkc.

Module QbmN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QaMr.
Import Q8f Qa6F.
Import QQy QPO Qao.
Import Q66 Qi2 Qgw.
Import QjP Qaz9.
Import QH7 QkZ QNB QaYC.
Import HostMemory.
Import Qbf.
Import QaUw Qbh2 QWj QasK Qly QLy.
Import Qbkb QcG.
Import Q6M QU QRB QHL QasJ Q6a.
Import Q7E Q8Y QUT Qn7 QMH.
Import Qbkc.
Definition capped_word_price:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End QbmN.

Module Q8F.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qpc QG QT QQ Qay QJ QUm Qwf QE9 Qy3 QKz.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QFU QvT Qb3 QE3 Qt1 QXu QIx QN.
Import QHE QrI QrO QHJ.
Import QuB QAb.
Import QYs QSF QSU Qzv Qo0.
Import QZm QxI.
Import QaMr.
Import Q8f Qa6F.
Import QQy QPO Qao.
Import Q66 Qi2 Qgw.
Import QjP Qaz9.
Import QH7 QkZ QNB QaYC.
Import HostMemory.
Import Qbf.
Import QaUw Qbh2 QWj QasK Qly QLy.
Import Qbkb QcG.
Import Q6M QU QRB QHL QasJ Q6a.
Import Q7E Q8Y QUT Qn7 QMH.
Import QoN Qbkc QbmN.
Definition counted_access_price:=opt_price(bal_quote whole_sort_price).
Example counted_access_checked:bal_quote whole_sort_price=Some counted_access_price.
Proof. vm_compute;reflexivity. Qed.














Local Opaque sorted_bal_price capped_word_price full_root_price counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Q8F.

Module Qb12.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import QaCm QLf Qec Qbf QcY QaT Qi2 QbF QMH Qpx QjJ QoN QJ.
Definition paid_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition paid_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>paid_leaf guest_table leaf|_=>None end.
Lemma paid_leaf_lookup tab leaf w:paid_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold paid_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem paid_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->paid_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold paid_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(paid_body_sound p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Qb12.

Module QFv.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import QaCm QLf Qec Qbf QcY QaT Qi2 QbF QMH Qpx QjJ QoN QJ.
Import QaV7 Qb12 QEa QbS Qee Qbcz.
Lemma nullary_leaf_throws {F} f b (s t:state 64 F) tag val:
lookup_code(code s)f (@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->
evaluate(nullary_leaf f,s)=(Some(Exception tag val),t) ->
exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\memory_globals t=memory_globals u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn [nullary_leaf evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _)) in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite L in E;destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [[res|] u] eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _) in E;[discriminate E|];rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma paid_dispatch_failure {F} (s t:state 64 F) ev rec tail b w tag err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->has_word s(strlit "op")(w2w b) ->
paid_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold paid_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(paid_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(paid_throw_sound p w Paid Pos en u ev rec tail tag err M Ce Place Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_paid_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
paid_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(paid_dispatch_failure en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QFv.

Module QPP.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qta QayK QoH Qce QhS Qc7.
Import QaCm QLf Qec Qbf QcY QaT Qi2 QbF QMH Qpx QjJ QoN QJ.
Import QaV7 Qb12 QEa QbS Qee Qbcz.
Import QaF Qfm QFv QRR QAq Qbz Qasq Qn7.
Import SourceSemantics.
Definition positive_quote b:=match paid_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition needs_transition_proof e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>positive_quote b=false end /\unpriced_spill_case e.
End QPP.

Module QcuX.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import Qu1 Qk3 QhH.
Import Qb9i QuR Qaq.
Definition push_call_post {F} (s t:state 64 F) ev rec tail (r:option(result 64)):Prop:=
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Theorem push_word_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_word")=Some([(strlit "w",One)],(function_body guestFn_stack_push_word,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_word)) in Outer;cbn [function_body guestFn_stack_push_word body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x)) as [[out|] u] eqn:Push;
pose proof(placed_push_effect x u ev rec tail args _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(frame_statement_exit p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End QcuX.

Module Qdar.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import Qu1 Qk3 QhH.
Import Qb9i QuR Qaq.
Import QcuX.
Definition choose_push cond lhs rhs:prog 64:=If cond (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma choose_push_effect {F} (s t:state 64 F) ev rec tail cond lhs rhs r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(choose_push cond lhs rhs,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn [choose_push evaluate_body] in R.
destruct(eval s cond) as [[[w]| | ]|];try solve[injection R as <- <-;exact I].
destruct(negb _) in R;[exact(placed_push_effect s t ev rec tail lhs r M Ch P Lay R)|exact(placed_push_effect s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem push_bool_call_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->push_call_post s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP guest_table(strlit "stack_push_bool")=Some([(strlit "b",One)],(function_body guestFn_stack_push_bool,One))) by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn [evaluate_body] in Outer;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection Outer as <- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_ && _)%bool in Outer;[|injection Outer as <- <-;exact I].
destruct(clock s=?0) in Outer;[injection Outer as <- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st) in Outer end.
rewrite(evaluate_eqn(function_body guestFn_stack_push_bool)) in Outer;cbn [function_body guestFn_stack_push_bool body evaluate_body] in Outer;rewrite fix_clock_evaluate in Outer.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & W).
lazymatch type of Outer with context[evaluate(If ?g (Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(choose_push g lhs rhs,x)) as [[out|] u] eqn:Push;
change(evaluate(choose_push g lhs rhs,x)) with (evaluate(If g (Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x)) in Push;
rewrite Push in Outer;pose proof(choose_push_effect x u ev rec tail g lhs rhs _ M Cx Place (same_memory_operands s x _ _ _ eq_refl Layout) Push) as Eff end.
- destruct out;try solve[injection Outer as <- <-;exact I].
+ exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(falls_through_sound p eq_refl _ _ _ Push) end.
+ injection Outer as <- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _)) in Outer;cbn [evaluate_body eval] in Outer;destruct(_<=?_) in Outer;[|injection Outer as <- <-;exact I].
destruct(negb _) in Outer;[injection Outer as <- <-;exact I|];injection Outer as <- <-;destruct Eff as (Cu & Bound).
split;[exact(proj1(same_memory_chain u (set_locals(locals s)(empty_locals u)) ev rec tail eq_refl Cu))|change(chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail));lia].
Qed.
End Qdar.

Module Qadm.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import Qk3 QhH.
Import Qdar Qu1 Qb9i QcuX QuR.
Definition push_and_finish f args q:=Seq (Call(Some(None,None)) f args) q:prog 64.
Definition single_push (p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) | p=push_and_finish(fst v)(fst(snd v))(snd(snd v))}:=
match p as z return option {v | z=push_and_finish(fst v)(fst(snd v))(snd(snd v))} with
|Seq(Call(Some(None,None)) f args)q=>Some(exist _ (f,(args,q)) eq_refl)
|_=>None end.
Definition is_push f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition checked_push_suffix p:=match single_push p with
|Some(exist _ (f,(_,q)) _)=>is_push f && cap_check pc_calls [] common_slots q|None=>false end.
Definition observed_push_exit (r:option(result 64)):=match r with
|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma checked_push_suffix_sound {F} p (s t:state 64 F) ev rec tail r:
checked_push_suffix p=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_layout s ev rec tail ->evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
unfold checked_push_suffix;destruct(single_push p) as [[[f [args q]] Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as [PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn [push_and_finish evaluate_body fst snd] in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None)) f args:prog 64) in *;destruct(evaluate(c,s)) as [[out|] u] eqn:P.
- injection Run as <- <-;destruct out;cbn [observed_push_exit] in Seen;try contradiction.
+ exfalso;exact(frame_statement_exit c eq_refl _ _ _ P).
+ assert(Same:memory_globals u=memory_globals s).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(same_memory_chain _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:current_chain u ev rec tail /\chain_weight u ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)).
{ unfold is_push in PushOK;apply Bool.orb_true_iff in PushOK as [A|A];[|apply Bool.orb_true_iff in A as [A|A]];apply bool_decide_spec in A;subst f.
- exact(placed_push_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_word_call_effect s u ev rec tail args _ M Ch Place Layout P).
- exact(push_bool_call_effect s u ev rec tail args _ M Ch Place Layout P). }
exact(cap_check_sound ev rec tail _ pc_calls common_slots Place common_unmetered (pc_calls_sound _ _ _ _ Place)
q [] Finish u t r (mapped_preserved _ _ _ _ P M) (fun k In=>False_rect _ In) Bound Run).
Qed.
End Qadm.

Module Qdas.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import Qk3 QhH.
Import Qu1 Qb9i QcuX QuR.
Import Qadm Qbl.
Fixpoint computed_push_suffix (p:prog 64):bool:=match p with
|Dec _ _ _ q=>computed_push_suffix q
|DecCall _ _ f _ q=>arithmetic_reader 5 f && computed_push_suffix q
|_=>checked_push_suffix p end.
Lemma computed_push_sound {F} p:computed_push_suffix p=true ->forall (s t:state 64 F) ev rec tail r,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;cbn [computed_push_suffix];try solve[intros; eapply checked_push_suffix_sound;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(same_memory_chain st x _ _ _ eq_refl Ch) as (Cx & Before);
destruct(IHp Q x u ev rec tail _ M Cx Place (same_memory_operands st x _ _ _ eq_refl Layout) B Seen) as (Cu & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia] end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as [Read Next].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;contradiction].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as [o u] eqn:B.
assert(Mem:memory_globals u=memory_globals st) by(exact(arithmetic_reader_sound 5 _ Read _ _ _ _ L _ _ o (proj1 M:code(set_locals ls(dec_clock st))=guest_table) B)).
destruct(same_memory_chain st u _ _ _ Mem Ch) as (Cu & Before).
destruct o as [res|];[destruct res|];try solve[injection E as <- <-;contradiction].
+ destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_)) as [z y] eqn:Y;injection E as <- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(same_memory_chain u x _ _ _ eq_refl Cu) as (Cx & Enter);
destruct(IHp Next x y ev rec tail _ (mapped_preserved _ _ _ _ B M:mapped x) Cx Place (same_memory_operands st x _ _ _ Mem Layout) Y Seen) as (Cy & Bound) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain y last _ _ _ eq_refl Cy) as (Ct & Eq);split;[exact Ct|lia] end.
+ injection E as <- <-;lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Ct & Eq);split;[exact Ct|lia] end.
Qed.
End Qdas.

Module Qci6.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1.
Import Qk3 QhH.
Import Qdas Qadm QuR Qu1 QciT QaV7.
Definition push_opcode_charge p:=match first_debit p with
|Some(exist _ (w,q) _)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma paid_push_finish {F} q w (s paid t:state 64 F) ev rec tail rv r:
computed_push_suffix q=true ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,set_locals (FEMPTY |+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->
evaluate(q,set_locals(locals s)paid)=(r,t) ->observed_push_exit r ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & Before).
destruct(charge_placed_chain entry paid ev rec tail w rv M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid ev rec tail rv (proj1 Ce) (same_memory_operands s entry _ _ _ eq_refl Layout) Pay) as Lp.
set(x:=set_locals(locals s)paid) in *.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
destruct(computed_push_sound q Q x t ev rec tail r (mapped_preserved _ _ _ _ Pay M:mapped x) Cx Place (same_memory_operands paid x _ _ _ eq_refl Lp) Rest Seen) as (Ct & Bound);split;[exact Ct|lia].
Qed.
Theorem push_opcode_returns {F} p w (s t:state 64 F) ev rec tail ret:
push_opcode_charge p=Some w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] M Ch Place Layout R;rewrite Eq in R.
destruct(literal_call_then_return _ _ _ _ _ q s t ret (proj1 M) (literal_charge_lookup w) R) as (v & paid & Pay & Rest).
exact(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem push_opcode_fails {F} p w (s t:state 64 F) ev rec tail err:
push_opcode_charge p=Some w ->0<w2n w ->mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
unfold push_opcode_charge;destruct(first_debit p) as [[[amount q] Eq]|];[|discriminate].
destruct(computed_push_suffix q) eqn:Q;[|discriminate];intros [= ->] Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=literal_charge_lookup w);rewrite <-(proj1 M) in L.
destruct(exceptional_literal_prefix _ _ _ _ _ _ s t _ err L R) as [(u & Failed & End)|(v & paid & Pay & Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(failure_same s t _ _ _ (eq_trans End (charge_exception_unchanged st u _ err (proj1 M) Failed)) Ch) end.
- destruct(paid_push_finish q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl) as (Ct & Bound).
assert(B:runnable_bit s ev rec<=1) by(unfold runnable_bit;destruct(_ && _)%bool;lia);split;[exact Ct|lia].
Qed.
End Qci6.

Module Qdat.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import Qu1 Qk3 QhH.
Import QuR.
Lemma returning_pop_nonempty {F} (s t:state 64 F) sp ret:
eval s(gas_load(strlit "ev")16)=Some(ValWord sp) ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Body & _).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;rewrite Stack in Read;injection Read as <-.
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as (Guard & _).
destruct(N.eq_dec(w2n sp)0) as [Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change (Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64)) in Guard;discriminate Guard.
Qed.
Theorem pop_preserves_operands {F} (s t:state 64 F) ev rec tail v:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros M Ch Place (base & sp & cap & Region & B & S & C & Height & Range & Arena) Run.
assert(D:memaddrs s(ev+n2w 16)%w) by(apply(scalar_frame_access _ _ _ M (proj1 Place));vm_compute;congruence).
pose proof(frame_slot_read _ ev 16 sp (proj1 Ch) D S) as Read.
pose proof(returning_pop_nonempty s t sp v Read Run) as Pos.
destruct(stack_pop_frame s t ev sp v (proj1 Ch) Read Run) as (Gl & New & Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold gas_cell;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold gas_cell;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in *;rewrite Gl;exact Arena.
Qed.
End Qdat.

Module QcuY.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl Qsc QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1.
Import Qu1 Qk3 QhH.

Import Qci6 Qadm Qdat QuR QciT Qiu QaV7.
Fixpoint pop_push_charge p:=match p with
|DecCall _ _ f [] q=>if bool_decide(f=strlit "stack_pop") then pop_push_charge q else None
|Seq _ _=>push_opcode_charge p|_=>None end.
Theorem pop_push_returns {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F) ev rec tail ret,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n w<=chain_weight s ((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_returns _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & v & z & u & _ & L & Pop & End & ->).
rewrite(proj1 M) in L;rewrite(lookup_body _ _ _ _ _ _ _ _ stack_lookup L) in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & Initial);
destruct(returned_pop_chain st z ev rec tail _ M Cs Place Pop) as (Cz & After);
pose proof(pop_preserves_operands st z ev rec tail _ M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(same_memory_chain z st _ _ _ eq_refl Cz) as (Ce & Enter);
destruct(IHp Q st u ev rec tail _ (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands z st _ _ _ eq_refl Lz) End) as (Cu & Paid) end.
lazymatch goal with |-current_chain ?last _ _ _ /\ _=>destruct(same_memory_chain u last _ _ _ eq_refl Cu) as (Cf & Final);split;[exact Cf|lia] end.
Qed.
Theorem pop_push_fails {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F) ev rec tail err,
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->failure_bound s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(push_opcode_fails _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as [|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop") then pop_push_charge p else None)=Some w) in Q.
destruct(bool_decide _) eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(function_body guestFn_stack_pop,(FEMPTY,pop_decl))).
{ unfold lookup_code;rewrite(proj1 M),stack_lookup;match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(exceptional_binding _ _ _ [] _ _ _ _ start fin [] (strlit "EvmErr") err eq_refl L Run) as [(u & Bad & End)|(v & u & z & Pop & Body & End)].
+ lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(pop_exception_memory st u (strlit "EvmErr") err (proj1 M) Bad) as Same end.
exact(failure_same start fin ev rec tail (eq_trans End Same) Ch).
+ lazymatch type of Pop with evaluate(_,?st)=_=>destruct(same_memory_chain start st _ _ _ eq_refl Ch) as (Cs & W);
destruct(returned_pop_chain st u ev rec tail v M Cs Place Pop) as (Cu & EqW);
pose proof(pop_keeps_runnable st u ev rec tail v M Cs Place Pop) as Bit;
pose proof(pop_preserves_operands st u ev rec tail v M Cs Place (same_memory_operands start st _ _ _ eq_refl Layout) Pop) as Lu;
change(runnable_bit st ev rec) with (runnable_bit start ev rec) in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain u st _ _ _ eq_refl Cu) as (Ce & Enter);
destruct(IHp Q Pos st z ev rec tail err (mapped_preserved _ _ _ _ Pop M) Ce Place (same_memory_operands u st _ _ _ eq_refl Lu) Body) as (Cz & Paid);
change(runnable_bit st ev rec) with (runnable_bit u ev rec) in Paid end.
destruct(failure_same z fin ev rec tail End Cz) as (Cf & Final).
split;[exact Cf|lia].
Qed.
End QcuY.

Module Q3h.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import QaCm QLf Qec Qbf QcY QaT Qi2 QbF QMH Qpx QjJ QoN QJ.
Import QcuY Qci6 Qadm QuR Qu1.
Definition active_operands {F} (s:state 64 F):=forall ev rec tail,current_chain s ev rec tail ->operand_layout s ev rec tail.
Definition push_leaf (tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=
match nullary_name leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition reflected_push_opcode (b:word 8):=match dispatch_route (w2w b) dispatcher with Some(_,Some leaf)=>push_leaf guest_table leaf|_=>None end.
Lemma push_leaf_lookup tab leaf w:push_leaf tab leaf=Some w ->
exists f p,leaf=nullary_leaf f /\lookup_code tab f (@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(nullary_name leaf) as [[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f) as [[args [p sh]]|] eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with |-context[bool_decide ?T]=>assert(B:bool_decide T=true) by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem push_returned_event {F} (s t:state 64 F) b w j n:
mapped s ->frame_chain_layout s ->active_operands s ->reflected_push_opcode b=Some w ->gas_potential s n ->
event_step(dec_clock s)t(opcode_returned b j) ->exists m,gas_potential t m /\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot (pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
unfold reflected_push_opcode in Q;destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Op:has_word entry(strlit "op")(w2w b)) by reflexivity.
destruct(dispatch_route_sound _ _ _ R entry Op) as [_ [route _]];rewrite route,Leaf in Run.
destruct(nullary_leaf_returns _ _ entry z rv (proj1 M) L Run) as (v & u & Body & Mem & G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(same_memory_chain s st _ _ _ eq_refl Ch) as (Cs & Before);
destruct(pop_push_returns p w Paid st u ev rec tail v M Cs (Layout _ _ _ Ch) (same_memory_operands s st _ _ _ eq_refl (Operands _ _ _ Ch)) Body) as (Cu & Debit) end.
assert(Eq:memory_globals z=memory_globals u) by(unfold memory_globals;rewrite Mem,G;reflexivity).
destruct(same_memory_chain u t _ _ _ (eq_trans (f_equal (@memory_globals F) End) Eq) Cu) as ((Et & Ct & Next) & After).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.

Import QFv Qbcz QaV7 QbS QEa.
Lemma push_dispatch_failure {F} (s t:state 64 F) ev rec tail b w err:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->has_word s(strlit "op")(w2w b) ->
reflected_push_opcode b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr") err),t) ->
failure_bound s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold reflected_push_opcode in Q.
destruct(dispatch_route(w2w b)dispatcher) as [[steps [leaf|]]|] eqn:R in Q;try discriminate Q.
destruct(push_leaf_lookup _ _ _ Q) as (f & p & Leaf & L & Paid).
destruct(dispatch_route_sound _ _ _ R s Op) as (_ & Route & _);rewrite Route,Leaf in Run.
rewrite <-(proj1 M) in L;destruct(nullary_leaf_throws _ _ _ _ _ _ L Run) as (u & Body & Same).
set(en:=set_locals FEMPTY(dec_clock s)) in Body.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & W).
destruct(pop_push_fails p w Paid Pos en u ev rec tail err M Ce Place (same_memory_operands s en _ _ _ eq_refl Operands) Body) as (Cu & Debit).
destruct(failure_same u t ev rec tail Same Cu) as (Ct & End).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;split;[exact Ct|lia].
Qed.
Theorem caught_push_debit {F} (s t:state 64 F) b w n:
mapped s ->empty_word s ->frame_chain_layout s ->active_operands s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->runnable_bit s ev rec=1) ->
reflected_push_opcode b=Some w ->0<w2n w ->gas_potential s n ->failed_frame_call (dec_clock s)t b ->
exists m,gas_potential t m /\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot (pc & u & z & exn & Run & Handler & End).
destruct(potential_head s n Pot) as (ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:current_chain s ev rec tail) by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
destruct(same_memory_chain s en _ _ _ eq_refl Ch) as (Ce & Initial).
destruct(push_dispatch_failure en z ev rec tail b w exn M Ce Layout (same_memory_operands s en _ _ _ eq_refl (Operands _ _ _ Ch)) eq_refl Q Pos Run) as (Cz & Debit).
change(runnable_bit en ev rec) with (runnable_bit s ev rec) in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st) in Handler end.
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Run (M:mapped en)).
assert(Emz:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") (Em:empty_word en) Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn) by(unfold caught;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(caught_handler_body caught u exn (proj1 Mz) Err Handler) as (err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught)) in Body.
destruct(same_memory_chain z inner _ _ _ eq_refl Cz) as (Ci & Eq).
destruct(handler_preserves_placed_chain inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body) as (Cf & Pay).
change(runnable_bit inner ev rec) with (runnable_bit z ev rec) in Pay.
destruct(same_memory_chain fin t _ _ _ (f_equal (@memory_globals F)(eq_trans End Out)) Cf) as ((Et & Ct & Next) & Final).
exists(chain_weight t ((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Q3h.

Module QPW.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa.
Import QaoV.
Import QaBO QaA2 Q1A QaBP.
Import QCa QeK QPx QaAB Qary Qta QayK QoH Qce QhS Qc7.
Import QaCm QLf Qec Qbf QcY QaT Qi2 QbF QMH Qpx QjJ QoN QJ.
Import QaV7 Qb12 QEa QbS Qee Qbcz.
Import QaF Qfm QFv QRR QAq Qbz Qasq Qn7.
Import SourceSemantics.
Import QPP Q3h.
Definition push_positive b:=match reflected_push_opcode b with Some w=>0 <? w2n w|None=>false end.
Definition push_event e:=match e with opcode_failed b _ _|opcode_returned b _=>push_positive b|_=>false end.
End QPW.

Module QbCI.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import QhH.
Import Qu1.
Import QDC Qc2 Qae Qk3.
Import Qj6 QEi Qnd Qsc Qadm QuR.
Lemma above_heap_operands {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)=chain_weight s ((ev,rec)::tail) /\operand_layout t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(parent_cells_above ev rec tail (w2n rec) Place (N.le_refl _)) as Cells.
destruct Ch as (Ev & Cur & Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(transport_spill_chain s t ev rec _ _ Chain (fun f I=>proj2(Cells f I)) W).
- split;[exact(total_footprint s t _ _ Cells W)|apply(operand_layout_transport s t _ _ _ G);[|exact Layout]].
pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Low & _);intros i In;unfold gas_cell;apply W;destruct In as [<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
Qed.
Theorem immediate_suffix_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(immediate_buffer_allocated s t hp n ret M Hp Cap N Run) as (x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(immediate_buffer_return x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) R) as (u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _) as [E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a) by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(above_heap_operands s u ev rec tail Globals Keep Ch Place Layout) as (Cu & Eq & Lu).
destruct(checked_push_suffix_sound immediate_push_end u z ev rec tail _ ltac:(vm_compute;reflexivity) Mu Cu Place Lu Push I) as (Cz & Bound).
destruct(same_memory_chain z t _ _ _ (eq_trans End Last) Cz) as (Ct & Final);split;[exact Ct|lia].
Qed.
End QbCI.

Module Qci7.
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
Import QlI QaM Qc6.
Import QkE QaI QaC QhC QoY Qfn Qh0 Qaq Qa8.
Import QvM Qe5 Qxv.
Import MessageFields QgW QZ QaB.
Import alignment.
Import QGt Qi9.
Import Qag Qhe QQ Qkk.
Import QbM Qhb QSN.
Import Qex QeN Qac QpW Qdl QbD.
Import Qauf QO0 QPa Qee.
Import QaoV.
Import QaBO QaA2 Q1A QaBP QjJ.
Import QCa QeK QPx Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import Qfo QcS Qhl QaZ Qa9 QaC QaAB.
Import QaVh QgW QaB.
Import QJS QBI.
Import QH2 Qcu.
Import Qa6C Qg1 QaV7.
Import QhH.
Import Qu1.
Import QDC Qc2 Qae Qk3.
Import Qj6 QEi Qnd Qsc Qadm QuR.
Import QbCI.
Theorem immediate_push_returned {F} (s t:state 64 F) ev rec tail hp n ret:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n rec ->
has_word s(strlit "nbytes")n ->w2n n<=32 ->evaluate(function_body guestFn_op_push,s)=(Some(panSem.Return ret),t) ->
current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)+w2n(immediate_price n)<=chain_weight s ((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(immediate_charge_selected s n N) in Run.
destruct(literal_call_then_return _ _ _ _ _ _ s t ret (proj1 M) (literal_charge_lookup(immediate_price n)) Run) as (v & paid & Pay & Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st) in Pay end.
destruct(same_memory_chain s entry _ _ _ eq_refl Ch) as (Ce & W).
destruct(charge_placed_chain entry paid ev rec tail _ v M Ce Place eq_refl Pay) as (Cp & Debit).
pose proof(charge_preserves_operands entry paid _ _ _ _ (proj1 Ce)(same_memory_operands s entry _ _ _ eq_refl Lay) Pay) as Lp.
destruct(charge_gas_frame entry paid ev v (proj1 Ce) Pay) as (G & _).
set(x:=set_locals(locals s)paid) in Tail.
destruct(same_memory_chain paid x _ _ _ eq_refl Cp) as (Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(immediate_suffix_returned x t ev rec tail hp n ret (mapped_preserved _ _ _ _ Pay M) Cx Place
(same_memory_operands paid x _ _ _ eq_refl Lp) Hx Cap Low N Size Tail) as (Ct & Bound);split;[exact Ct|lia].
Qed.
End Qci7.
