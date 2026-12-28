From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0014 ProofBatch0012 ProofBatch0037 ProofBatch0011 ProofBatch0039 ProofBatch0038 ProofBatch0003 ProofBatch0005 ProofBatch0001 ProofBatch0026 ProofBatch0013 ProofBatch0007 ProofBatch0028 ProofBatch0034 ProofBatch0023 ProofBatch0044 ProofBatch0018 ProofBatch0040 ProofBatch0024 ProofBatch0022 ProofBatch0015 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0033 ProofBatch0035 ProofBatch0029 ProofBatch0019 ProofBatch0025 ProofBatch0041 ProofBatch0008 ProofBatch0031 ProofBatch0043 ProofBatch0042 ProofBatch0010 ProofBatch0017 ProofBatch0032 ProofBatch0020 ProofBatch0021 ProofBatch0027.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.

Module QcMA.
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
Import Qbee Qbed Qad QbW QaVj QdT QaP Qab.
Import Qcvd Qzg QaNY Qcve QabW Qcp QaI QaC QaW.
Definition outer_request_binding:=match find_binding(strlit "rq")input_fields with Some q=>q|_=>panLang.Skip end.
Definition outer_request_args:list(exp 64):=[Op Add[loc "np";loc "o_rq"];Op Sub[loc "nlen";loc "o_rq"]].
Lemma outer_request_lookup(raw len:word 64)pc ls rt:lookup_code guest_table(strlit "decode_requests")[ValWord raw;ValWord len]=Some(pc,(ls,rt)) ->
pc=request_data /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(request_data,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem outer_request_fields {F}(start s t:state 64 F) si rq scratch raw len n ret
(table:(word 64->word_lab 64)-> word 64->Prop):
(forall m m' ptr,table m ptr ->(forall off,off+8<=80 ->m'(ptr+n2w off)%w=m(ptr+n2w off)%w) ->table m' ptr) ->
(forall (entry z:state 64 F) v,mapped entry ->heap_ptr_at entry rq ->FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word entry(strlit "p")raw ->has_word entry(strlit "len")len ->evaluate(request_data,entry)=(Some(panSem.Return v),z) ->
v=ValWord rq /\table(memory z)rq) ->
mapped start ->reached QG.entry_call start outer_request_binding s ->has_word s(strlit "si")si ->heap_ptr_at s rq ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n rq ->w2n rq<=w2n heap_limit ->
memory s(si+n2w 16)%w=panSem.Word(n2w n) ->extra.OPT_MMAP(eval s)outer_request_args=Some[ValWord raw;ValWord len] ->
evaluate(outer_request_binding,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n rq+80)(globals t) /\memory t(si+n2w 16)%w=panSem.Word(n2w n) /\memory t(si+n2w 32)%w=panSem.Word rq /\table(memory t)rq.
Proof.
intros Transport Decode M Site Si H Sc Low Room Hi Vh A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
change(extra.OPT_MMAP(eval s)outer_request_args=Some vs) in Args;rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(outer_request_lookup _ _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(Decode entry z val Ms H Sc eq_refl eq_refl Call) as(-> & Table).
destruct(request_return_floor entry z rq _ Ms H Hi Call) as(hp & Hz & Span & Bound).
assert(Addr:w2n(si+n2w 16)%w=w2n si+16) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
pose proof(request_decoder_frame entry z scratch rq (si+n2w 16)%w _ Ms H Sc ltac:(lia) ltac:(lia) Hi Call) as Word.
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) request_data eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Run).
lazymatch type of Put with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Sib:has_word b(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
destruct(stored_word b u _ (loc "rq") _ rq (increment_eval _ _ _ (n2w 32) Sib) (bind_same _ _ _) Put) as(_ & Ptr & Other).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached QG.entry_call start input_witness_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(witness_preserves_input_fields start u last si rq hp scratch ret M R ltac:(unfold has_word;rewrite Loc;exact Sib)
ltac:(unfold heap_ptr_at;rewrite Gl;exact Hz) ltac:(rewrite Gl;exact Sz) Low Room Span Bound Run) as((fin & Fg & Fin) & Fields & Rows).
assert(Slot:w2n(si+n2w 32)%w=w2n si+32) by(apply frame_slot_offset;pose proof(w2n_lt rq);lia).
split;[exists fin;split;[exact Fg|lia]|].
split;[change(memory last(si+n2w 16)%w=panSem.Word(n2w n));rewrite Fields by lia;rewrite Other by(intro Eq;apply(f_equal w2n) in Eq;lia);exact(eq_trans Word Vh)|].
split;[change(memory last(si+n2w 32)%w=panSem.Word rq);rewrite Fields by lia;exact Ptr|].
change(table(memory last)rq);apply(Transport _ _ rq Table);intros off B;rewrite Rows by exact B;apply Other.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcMA.

Module QdaT.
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
Import Qbee Qbed Qad QbW QaVj QdT QaP Qab.
Import Qcvd Qzg QaNY Qcve QabW Qcp QaI QaC QaW.
Import QcMA QaBR QPy Qag.
Import lemmas.
Lemma version_count_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 32);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 32)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem installed_version_count {F}(start s t:state 64 F) si vh rq ret:
mapped start ->reached QG.entry_call start input_fields s ->has_word s(strlit "si")si ->
has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->w2n vh<=w2n rq ->w2n rq<=2^32 ->w2n si+96<dimword 64 ->
evaluate(input_fields,s)=(Some(panSem.Return ret),t) ->
exists n u last,n=(w2n rq-w2n vh)/32 /\n<=2^32/32 /\reached QG.entry_call start outer_request_binding u /\
evaluate(outer_request_binding,u)=(Some(panSem.Return ret),last) /\globals last=globals t /\memory last=memory t /\
memory u(si+n2w 16)%w=panSem.Word(n2w n) /\globals u=globals s /\
forall k,k<>strlit "nvh" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M Site Si Vh Rq Ord Cap Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Rq,Vh in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(version_count_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
pose proof(fixed_count_data entry z val (n2w 32) (proj1 Ms) eq_refl ltac:(discriminate) Call) as Clean.
pose proof(fixed_list_count_answer entry z (rq-vh)%w 32 val (proj1 Ms) eq_refl eq_refl ltac:(lia) Call) as Answer.
rewrite word_sub_w2n in Answer by(apply WORD_LS;exact Ord);subst val.
set(n:=(w2n rq-w2n vh)/32) in *.
destruct(return_after_store _ _ _ _ _ _ Body) as(b & P8 & T8);destruct(return_after_store _ _ _ _ _ _ T8) as(c & P16 & T16);
destruct(return_after_store _ _ _ _ _ _ T16) as(u & P24 & Run).
lazymatch type of P8 with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(store_keeps_bindings _ _ _ _ P8) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ P16) as(Lc & Gc);destruct(store_keeps_bindings _ _ _ _ P24) as(Lu & Gu).
assert(Sib:has_word b(strlit "si")si) by(unfold has_word;rewrite Lb;apply bind_other;[discriminate|exact Si]).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc;exact Sib).
assert(Nb:has_word b(strlit "nvh")(n2w n)) by(unfold has_word;rewrite Lb;apply bind_same).
destruct(stored_word b c _ (loc "nvh") _ _ (increment_eval _ _ _ (n2w 16) Sib) Nb P16) as(_ & W & _).
lazymatch type of T16 with evaluate(?p,c)=_=>assert(Rc:reached QG.entry_call start p c) by(eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ P8)]|exact(seq_right_run _ _ _ _ P16)]) end.
assert(Ru:reached QG.entry_call start outer_request_binding u) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ P24)]).
assert(Saved:memory u(si+n2w 16)%w=memory c(si+n2w 16)%w).
{ eapply(store_above c u _ _ _ (w2n si+24) (path_mapped _ _ _ _ M Rc)(increment_eval _ _ _ (n2w 24) Sic));[rewrite frame_slot_offset by lia;lia|exact P24|rewrite frame_slot_offset by lia;lia]. }
exists n,u,last;split;[reflexivity|];split;[unfold n;apply N.Div0.div_le_mono;lia|];split;[exact Ru|];split;[exact Run|].
split;[reflexivity|];split;[reflexivity|];split;[rewrite Saved;exact W|];split;[rewrite Gu,Gc,Gb;exact(f_equal snd Clean)|].
intros k Ne;rewrite Lu,Lc,Lb;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QdaT.

Module QdaU.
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
Theorem decoder_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M H Sc Room Fit P L Cap E;destruct(returning_sequence request_initial_guard request_body s t ret eq_refl E) as(b & Gate & Rest).
destruct(passed_ssz_guard_state s b _ _ (proj1 M) Gate) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
assert(No:@return_spec F (fun _=>False) request_loop) by(apply while_return_spec;intros x y v Run0;exact(ordinary_or_raise_sound (scratch_row request_row_args) eq_refl _ _ _ Run0)).
destruct(seq_return_after request_loop (Seq request_offsets_call allocate_requests) en last ret No Run) as(u & Scan & Rest2).
destruct(scratch_scan_frame request_row_args 5 scratch hp 0 en u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) Room Scan) as(_ & Gu).
pose proof(mapped_preserved _ _ _ _ Scan (M:mapped en)) as Mu.
assert(Pe:has_word en(strlit "p")base) by(apply bind_other;[discriminate|exact P]).
assert(Le:has_word en(strlit "len")len) by(apply bind_other;[discriminate|exact L]).
pose proof(nested_stride_sound(strlit "p")request_loop 0 eq_refl en base Pe) as Pu;
pose proof(nested_stride_sound(strlit "len")request_loop 0 eq_refl en len Le) as Lu;rewrite Scan,(proj1 WORD_ADD_0) in Pu,Lu.
destruct(returning_sequence request_offsets_call allocate_requests u last ret eq_refl Rest2) as(z & Check & Alloc).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) request_offsets_call eq_refl u z _ (proj1 Mu) Check) as Read.
assert(Hz:heap_ptr_at z hp) by(unfold heap_ptr_at;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite Gu;exact Sc).
pose proof(request_check_validates u z scratch len (proj1 Mu) Su Lu Check) as Valid.
pose proof(proj1(discard_done _ _ _ _ Check)) as Lz.
exact(allocated_request_counts z last scratch hp base len ret (mapped_preserved _ _ _ _ Check Mu) Hz Fit
ltac:(rewrite(f_equal snd Read:globals z=globals u);exact Su) ltac:(unfold has_word;rewrite Lz;exact Pu)
ltac:(unfold has_word;rewrite Lz;exact Lu) Cap ltac:(rewrite(f_equal fst Read:memory z=memory u);exact Valid) Alloc).
Qed.
End QdaU.

Module Qbvw.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Theorem reached_payload_offsets {F}(start s t:state 64 F) root scratch len (v:string->word 64) out:
mapped s ->reached root start payload_offset_stage s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "len")len ->(forall k,In k payload_offset_names ->has_word s(strlit k)(v k)) ->w2n scratch+32<dimword 64 ->
evaluate(payload_offset_stage,s)=(Some(panSem.Return out),t) ->
exists u,reached root start payload_checked_tail u /\mapped u /\locals u=locals s /\globals u=globals s /\
w2n(v "o_extra")<=w2n(v "o_txs") /\w2n(v "o_txs")<=w2n(v "o_wd") /\w2n(v "o_wd")<=w2n(v "o_bal") /\w2n(v "o_bal")<=w2n len /\
evaluate(payload_checked_tail,u)=(Some(panSem.Return out),t).
Proof.
intros M Site Sc L Vars Fit E;rewrite installed_offset_writes in E,Site.
destruct(store_payload_offsets_sound payload_offset_names 0 _ s t scratch v out Sc Vars ltac:(change(w2n scratch+0+8*4<dimword 64);lia) E)
as(b & Lb & Gb & (E0 & E1 & E2 & E3 & _) & _ & Path & Run).
destruct(returning_sequence payload_offsets_call payload_checked_tail _ _ _ eq_refl Run) as(u & Call & Tail).
pose proof(evaluate_code_invariant _ _ _ _ E) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code b=guest_table) by(rewrite <-C2,C1;exact(proj1 M)).
pose proof(payload_check_validates b u scratch len _ _ _ _ C ltac:(rewrite Gb;exact Sc) ltac:(unfold has_word;rewrite Lb;exact L) E0 E1 E2 E3 Call) as(A & B & D & Z).
assert(R:reached root start payload_checked_tail u) by(eapply reached_child;[exact(Path root start Site)|exact(seq_right_run _ _ _ _ Call)]).
assert(G:globals u=globals b).
{ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) payload_offsets_call ltac:(vm_compute;reflexivity) b u None C Call) as Data;exact(f_equal snd Data). }
assert(Loc:locals u=locals b) by(destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
assert(Mu:mapped u) by(pose proof(mapped_preserved _ _ _ _ E M) as Mt;unfold mapped in *;destruct(evaluate_invariants _ _ _ _ Tail) as(Dom & _);rewrite <-(evaluate_code_invariant _ _ _ _ Tail),<-Dom;exact Mt).
exists u;repeat first[assumption|split|congruence].
Qed.
End Qbvw.

Module QcMB.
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
Definition payload_bal_suffix:=match after_fixed_count with Seq _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma installed_balance_suffix:payload_suffix_frame 64 payload_bal_suffix.
Proof. repeat first[apply payload_suffix_store;[lia|apply payload_scalar_op|]|apply payload_suffix_return]. Qed.
Theorem payload_count_stores {F}(s t:state 64 F) pl wd len bal out:has_word s(strlit "pl")pl ->
has_word s(strlit "nwd")wd ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->w2n pl+136<dimword 64 ->
evaluate(after_fixed_count,s)=(Some(panSem.Return out),t) ->
memory t(pl+n2w 56)%w=panSem.Word wd /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w.
Proof.
intros P W L B Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & P48 & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(v & P56 & Bal).
destruct(return_after_store _ _ _ _ _ _ Bal) as(y & P64 & Final).
destruct(return_after_store _ _ _ _ _ _ Final) as(z & P72 & Header).
pose proof(proj1(store_keeps_bindings _ _ _ _ P48)) as U;pose proof(proj1(store_keeps_bindings _ _ _ _ P56)) as V;
pose proof(proj1(store_keeps_bindings _ _ _ _ P64)) as Y;pose proof(proj1(store_keeps_bindings _ _ _ _ P72)) as Z.
assert(Slots:forall st:state 64 F,locals st=locals s ->forall k w,has_word s k w ->has_word st k w) by(intros st K k w;unfold has_word;rewrite K;auto).
destruct(stored_word u v _ (loc "nwd") _ wd (increment_eval _ _ _ _ (Slots u U _ _ P))(Slots u U _ _ W) P56) as(_ & A & _).
assert(D:eval y(Op Sub[loc "len";loc "o_bal"])=Some(ValWord(len-bal)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Y,V,U,L,B;reflexivity).
destruct(stored_word y z _ _ _ _ (increment_eval _ _ _ _ (Slots y ltac:(congruence) _ _ P)) D P72) as(_ & C & _).
pose proof(proj2(proj2(installed_balance_suffix F v t pl wd out (Slots v ltac:(congruence) _ _ P)(Slots v ltac:(congruence) _ _ W) Fit Bal))) as Keep56.
pose proof(proj2(proj2(installed_header_suffix F z t pl wd out (Slots z ltac:(congruence) _ _ P)(Slots z ltac:(congruence) _ _ W) Fit Header))) as Keep72.
split;[rewrite Keep56|rewrite Keep72];auto;left;rewrite frame_slot_offset by lia;lia.
Qed.
End QcMB.

Module QbVQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QZ Qat QcD QaB QaL QgX QaI Qcy QaC Qba QaM Qhj Qaj Q64 QaVi.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa5b QaBR QPy Qa3N QaYL.
Import QcMB QQ Qag Q5p.
Import lemmas.
Lemma payload_withdrawal_lookup(bytes:word 64) pc ls rt:lookup_code guest_table(strlit "ssz_fixed_list_count")
[ValWord bytes;ValWord(n2w 44);ValWord(n2w 9223372036854775807)]=Some(pc,(ls,rt)) ->
pc=function_body guestFn_ssz_fixed_list_count /\ ls=(FEMPTY |+ (strlit "len",ValWord bytes) |+ (strlit "sz",ValWord(n2w 44)) |+ (strlit "lim",ValWord(n2w 9223372036854775807))).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem payload_withdrawal_result {F}(s t:state 64 F) pl len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->w2n pl+136<dimword 64 ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\
memory t(pl+n2w 56)%w=panSem.Word(n2w(w2n(bal-wd)%w/44)) /\memory t(pl+n2w 72)%w=panSem.Word(len-bal)%w /\
forall a,w2n a<w2n pl+48 \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Proof.
intros Code P L B W Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite B,W in Args;injection Args as <-.
rewrite Code in Look;destruct(payload_withdrawal_lookup _ _ _ _ Look) as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) Code eq_refl ltac:(discriminate) Call) as Clean;
pose proof(fixed_list_count_answer st z (bal-wd)%w 44 val Code eq_refl eq_refl ltac:(lia) Call) as -> end.
set(cnt:=n2w(w2n(bal-wd)%w/44):word 64).
set(b:=set_var(strlit "nwd")(ValWord cnt)(set_locals(locals s)z)).
change(evaluate(after_fixed_count,b)=(Some(panSem.Return out),last)) in Run.
assert(K:forall k w,k<>strlit "nwd" ->has_word s k w ->has_word b k w) by(intros k w Ne Hw;unfold b;apply bind_other;[congruence|exact Hw]).
assert(Nw:has_word b(strlit "nwd")cnt) by apply bind_same.
destruct(installed_withdrawal_suffix F b last pl cnt out (K (strlit "pl") _ ltac:(discriminate) P) Nw Fit Run) as(Out & Gl & Keep).
destruct(payload_count_stores b last pl cnt len bal out (K (strlit "pl") _ ltac:(discriminate) P) Nw (K (strlit "len") _ ltac:(discriminate) L) (K (strlit "o_bal") _ ltac:(discriminate) B) Fit Run) as(A & C).
split;[exact Out|];split;[exact(eq_trans Gl(f_equal snd Clean))|];split;[exact A|];split;[exact C|].
intros a S;exact(eq_trans(Keep a S)(f_equal(fun obs=>fst obs a)Clean)).
Qed.
End QbVQ.

Module QcMC.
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
Import QbVQ Qara Qe0.
Import lemmas.
Theorem returned_payload_hash_inputs {F}(s t:state 64 F) pl hp scratch arr n len bal wd out:
code s=guest_table ->has_word s(strlit "pl")pl ->has_word s(strlit "len")len ->has_word s(strlit "o_bal")bal ->has_word s(strlit "o_wd")wd ->
w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
payload_count_at(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->tx_lengths(memory s)arr n ->
evaluate(payload_nwd_call,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\globals t=globals s /\payload_hash_inputs(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room (extra & Bound & Word) Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(payload_withdrawal_result s t pl len bal wd out Code P L B W Fit E) as(Out & G & WCount & BCount & Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) by(intros off H;apply Keep;left;rewrite frame_slot_offset by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with (m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
intros j J;destruct(Sizes j J) as(bytes & Limit & Cell);exists bytes;split;[exact Limit|rewrite Keep;[exact Cell|right]].
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End QcMC.

Module Qbvx.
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
Import QbVQ Qara Qe0.
Import lemmas.
Import QcMC QaV8 QJ Qaa Qad QbW QdT QaVj QaP Qae QQ Q8X.
Lemma split_payload_floor {F} low:@credit_effect(allocated_through low) F payload_split_binding.
Proof. apply(credit_check_sound _ (unrelated_heap_floor low) _ (decoder_heap_sound low));vm_compute;reflexivity. Qed.
Theorem split_payload_hash_inputs {F}(start s t:state 64 F) pl hp scratch base lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start payload_split_binding s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->
has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->
has_word s(strlit "o_bal")bal ->has_word s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
payload_count_at(memory s)pl 24 ->evaluate(payload_split_binding,s)=(Some(panSem.Return out),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap (extra & Bound & Extra) E.
pose proof(split_payload_floor (w2n hp) s t _ M ltac:(exists hp;split;[exact H|lia]) E I) as(fin & Hp & Final).
destruct(payload_split_result s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia) E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
assert(Pl:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr) by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(payload_transaction_fields b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia) Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->has_word s k w ->has_word u k w) by(intros k w Ne;unfold has_word;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite frame_slot_offset by lia;lia]| |];
intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End) as C1;pose proof(evaluate_code_invariant _ _ _ _ Run) as C2.
assert(C:code u=guest_table) by(rewrite <-C1,C2;exact(proj1 Mb)).
pose proof(Inherit (strlit "pl") pl ltac:(discriminate) P) as Pu.
pose proof(Inherit (strlit "len") len ltac:(discriminate) L) as Lu.
pose proof(Inherit (strlit "o_bal") bal ltac:(discriminate) B) as Bu.
pose proof(Inherit (strlit "o_wd") wd ltac:(discriminate) W) as Wu.
pose proof(proj1(proj2(payload_withdrawal_result u last pl len bal wd out C Pu Lu Bu Wu Fit End))) as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin)) in Hp.
rewrite <-Gl,G,Gu,Top in Hp;injection Hp as <-.
destruct(returned_payload_hash_inputs u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)
ltac:(exists extra;auto) Ptr Count ltac:(lia) Sep (proj1 Space) Lens End) as(Out & _ & Hash).
exists top;split;[unfold heap_ptr_at;rewrite <-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite <-Mem;exact Hash].
Qed.
End Qbvx.

Module Qbvy.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Import Qbvw Qbvx Qad Qae Qara QON Qi3 QaV8 QG.
Import lemmas.
Definition decoder_hash_result {F}(t:state 64 F) pl scratch out:=exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\
out=ValWord pl /\payload_hash_inputs(memory t)pl fin scratch.
Definition checked_extra_guard:=match payload_checked_tail with Seq g _=>g|_=>panLang.Skip end.
Theorem checked_payload_tail_result {F}(start s t:state 64 F) hp hash pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start payload_checked_tail s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->
has_word s(strlit "o_extra")extra ->has_word s(strlit "o_txs")lo ->has_word s(strlit "o_wd")wd ->has_word s(strlit "o_bal")bal ->
has_word s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(payload_checked_tail,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(returning_sequence checked_extra_guard _ _ _ _ eq_refl E) as(u & Check & Stores).
destruct(passed_ssz_guard_state s u _ (n2w 51)(proj1 M) Check) as(_ & ->).
destruct(return_after_store _ _ _ _ _ _ Stores) as(b & Ptr & Next).
destruct(return_after_store _ _ _ _ _ _ Next) as(z & Count & Run).
destruct(store_keeps_bindings _ _ _ _ Ptr) as(Lb & Gb);destruct(store_keeps_bindings _ _ _ _ Count) as(Lz & Gz).
assert(T:forall k w,has_word s k w ->has_word z k w) by(intros k w;unfold has_word;rewrite Lz,Lb;auto).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w)) by(cbn [eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(stored_word b z _ _ _ _ (increment_eval b _ _ (n2w 24) Pb) V Count) as(_ & Written & _).
assert(R:reached QG.entry_call start payload_split_binding z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(split_payload_hash_inputs start z t pl hp hash base lo wd bal len out Ms (mapped_preserved _ _ _ _ Count(mapped_preserved _ _ _ _ Ptr M)) R
ltac:(unfold heap_ptr_at;rewrite Gz,Gb;exact H) Hi Low Room (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L) C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
End Qbvy.

Module QbGC.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Import Qbvw Qbvx Qad Qae Qara QON Qi3 QaV8 QG.
Import lemmas.
Import Qbvy.
Definition payload_word {F}(s:state 64 F)(k:string):word 64:=match FLOOKUP(locals s)(strlit k) with
|Some(Val(panSem.Word w))=>w|_=>n2w 0 end.
Definition offset_locals_ready {F}(s:state 64 F)(keys:list string):=forall k,In k keys ->exists w,has_word s(strlit k)w.
Lemma ready_offset {F}(s:state 64 F) keys:offset_locals_ready s keys ->forall k,In k keys ->has_word s(strlit k)(payload_word s k).
Proof. intros Env k H;destruct(Env k H) as(w & W);unfold payload_word;rewrite W;exact W. Qed.
Definition payload_stage_result keys(p:prog 64):=forall F(start s t:state 64 F) hp hash scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->has_word s(strlit "pl")pl ->has_word s(strlit "p")base ->has_word s(strlit "len")len ->
w2n len<=2^32 ->offset_locals_ready s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->decoder_hash_result t pl hash out.
Lemma offset_stage_result:payload_stage_result payload_offset_names payload_offset_stage.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(ready_offset s payload_offset_names Vars) as Ready.
destruct(reached_payload_offsets start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
refine(checked_payload_tail_result start u t hp hash pl base (v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold heap_ptr_at;rewrite Gl;exact H) Hi Low Room (T _ _ P)(T _ _ Base) _ _ _ _ (T _ _ L) A B (conj C D) Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma declare_offset_result keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
payload_stage_result(key::keys)p ->payload_stage_result keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & V & Tail & ->);destruct(op_returns_word _ _ _ _ V) as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s) in *.
assert(R:reached QG.entry_call start p b) by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:offset_locals_ready b(key::keys)).
{ intros nm [<-|K];[exists w;apply bind_same|];destruct(decide(key=nm)) as[->|Ne];[exists w;apply bind_same|].
destruct(Vars nm K) as(old & W);exists old;apply bind_other;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit
(bind_other _ _ _ _ _ Npl P)(bind_other _ _ _ _ _ Np Base)(bind_other _ _ _ _ _ Nlen L) Cap New Tail).
Qed.
Definition payload_offset_decls:=match after_raw_install with Seq _ q=>q|_=>panLang.Skip end.
Theorem bound_offset_decls:payload_stage_result [] payload_offset_decls.
Proof.
do 4 (apply declare_offset_result;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(offset_stage_result F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn [payload_offset_names List.In] in *;tauto.
Qed.
End QbGC.

Module QbPW.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Import Qbvw Qbvx Qad Qae Qara QON Qi3 QaV8 QG.
Import lemmas.
Import Qbvy.
Import QbGC QeC.
Lemma payload_setup_store a e p:payload_stage_result [] p ->payload_stage_result [](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run);destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl).
assert(R:reached QG.entry_call start p u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,has_word s k w ->has_word u k w) by(intros k w;unfold has_word;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms (mapped_preserved _ _ _ _ Put M) R ltac:(unfold heap_ptr_at;rewrite Gl;exact H)
Hi Low Room ltac:(rewrite Gl;exact Sc) Fit (T _ _ P)(T _ _ Base)(T _ _ L) Cap ltac:(intros k Bad;contradiction) Run).
Qed.
Definition payload_body:=function_body guestFn_decode_payload.
Definition payload_entry_guard:=match payload_body with Seq g _=>g|_=>panLang.Skip end.
Definition payload_alloc_stage:=match payload_body with Seq _ q=>q|_=>panLang.Skip end.
Definition payload_record_setup:=match payload_alloc_stage with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma installed_record_setup:payload_stage_result [] payload_record_setup.
Proof. apply payload_setup_store,payload_setup_store,bound_offset_decls. Qed.
Theorem installed_payload_hash_layout {F}(start s t:state 64 F) hp hash scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start payload_body s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->
evaluate(payload_body,s)=(Some(panSem.Return out),t) ->decoder_hash_result t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(returning_sequence payload_entry_guard payload_alloc_stage _ _ _ eq_refl E) as(u & Guard & Alloc).
destruct(passed_ssz_guard_state s u _ (n2w 50)(proj1 M) Guard) as(_ & ->).
assert(R:reached QG.entry_call start payload_alloc_stage s) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Alloc) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s (strlit "alloc")[panLang.Const(n2w 136)] pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(returned_bind_has_clock _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 136) val (proj1 M) eq_refl Call) as(ptr & Hp & Room & Limit & -> & _ & Gl) end.
change(heap_ptr_at s ptr) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=heap_next hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start payload_record_setup b) by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top)) by exact Gl.
apply(installed_record_setup F start b last top hash scratch hp base len out Ms (mapped_preserved _ _ _ _ Call M) Rb);
[unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End QbPW.

Module QbPX.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Import Qbvw Qbvx Qad Qae Qara QON Qi3 QaV8 QG.
Import lemmas.
Import Qbvy.
Import QbGC QeC.
Import QbPW Qe0.
Lemma transport_payload_hash_inputs mem mem' pl hp hp' scratch scratch':
payload_hash_inputs mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch ->
(forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->
payload_hash_inputs mem' pl hp' scratch'.
Proof.
intros (Low & Room & X & W & B & arr & n & A & Nw & Small & Sep & Span & Sizes) H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->payload_count_at mem pl off ->payload_count_at mem' pl off).
{ intros off Bound (x & Xb & Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
intros j J;destruct(Sizes j J) as(bytes & Cap & Cell);exists bytes;split;[exact Cap|rewrite Frame;[exact Cell| |]];
unfold tx_length_cell;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Definition before_payload(pl:word 64):word 64:=n2w(w2n pl-32).
Lemma before_payload_end pl:32<=w2n pl ->w2n(before_payload pl)+32=w2n pl.
Proof. intros Low;unfold before_payload;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt pl);lia);lia. Qed.
End QbPX.

Module QbVR.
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
Import Qbka QaA Qbl Qf8 Qag QQ.
Import Qbvw Qbvx Qad Qae Qara QON Qi3 QaV8 QG.
Import lemmas.
Import Qbvy.
Import QbGC QeC.
Import QbPW QbPX QabW Qzg QbCF Qab QaW Qah ProtectedGlobal.
Lemma input_payload_lookup (raw n:word 64) pc ls rt:lookup_code guest_table(strlit "decode_payload")[ValWord raw;ValWord n]=Some(pc,(ls,rt)) ->
pc=payload_body /\ls=(FEMPTY |+ (strlit "p",ValWord raw) |+ (strlit "len",ValWord n)).
Proof.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(payload_body,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros [= <- <- <-];auto|discriminate]. Qed.
Theorem input_decodes_hashable_payload {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached QG.entry_call start input_fields u /\evaluate(input_fields,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\heap_ptr_at u hp /\w2n hp<=w2n heap_limit /\has_word u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\payload_hash_inputs(memory u)pl hp(before_payload pl) /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms) in Look;destruct(input_payload_lookup _ _ _ _ _ Look) as[-> ->].
assert(Before:w2n(before_payload pl)+32=w2n pl) by(apply before_payload_end;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(installed_payload_hash_layout start entry z pl (before_payload pl) scratch raw n val M Ms Visit H Hi ltac:(lia) Sc
ltac:(pose proof(w2n_lt pl);lia) eq_refl eq_refl Cap Call) as(hp & Hz & Bound & -> & Layout).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b) in * end.
assert(Sib:has_word inst(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
pose proof(increment_eval inst(strlit "si")si(n2w 0) Sib) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word inst u _ (loc "pl") si pl Dest (bind_same _ _ _) Put) as(_ & W & Rest).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) payload_body eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold heap_ptr_at;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold has_word;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(transport_payload_hash_inputs (memory z) _ pl hp hp (before_payload pl) (before_payload pl) Layout ltac:(lia) ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n) in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End QbVR.

Module QdaV.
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
Import QN QT QU QZ QcD QaL Qcy Qba QaM Qaj QJ QQ Qbl Qf8 QP8 QPi QOf QQ8 QPn QdV QcM QbQ QaZ Qgr Qg8 Qa0 Qa5 QON QG.
Import QaU Qad Qae Qe0 Qara QbPX QbVR QabW QbCF Qbee Qbed QaP QbW QaVj QdT Qab.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem returned_outer_payload_layout {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n n<=2^32 ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\memory t si=panSem.Word pl /\payload_hash_inputs(memory t)pl fin (before_payload pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(input_decodes_hashable_payload start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At) as Mu.
assert(Floor:allocated_through(w2n hp)(globals last)).
{ exact(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (decoder_heap_sound (w2n hp)) input_fields ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia]) Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout)) as PlRoom.
exists fin;split;[unfold heap_ptr_at;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(input_fields_return_value start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(transport_payload_hash_inputs (memory u) _ pl hp fin (before_payload pl)(before_payload pl) Layout ltac:(lia) ltac:(lia)).
intros a Above Fit;rewrite before_payload_end in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
End QdaV.

Module QaDG.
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
Lemma payload_input_heap_weaken mem pl lo hi scratch:w2n lo<=w2n hi ->payload_hash_inputs mem pl lo scratch ->payload_hash_inputs mem pl hi scratch.
Proof.
intros Le (Sc & Gap & A & B & C & txs & n & P & Nw & Cap & Low & Room & Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
Lemma installed_payload_field_call {F}(s t:state 64 F) hp si pl ch scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
payload_hash_inputs(memory s)pl hp scratch ->evaluate(payload_field_hash,s)=(None,t) ->prior_hash_cell s t hp scratch ch.
Proof.
intros M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "ch")=Some(ValWord ch)) in Ch;rewrite Ch in Args;destruct(eval s(input_field 0)) as[v|] eqn:Read;[|discriminate Args].
rewrite(returned_field_value s si 0 v pl Si Ptr Read) in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_payload_hash_frame en z hp pl ch scratch rv M H Hi _ _ Sc Safe Inputs Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition payload_request_inputs(mem:word 64->word_lab 64)(si ch scratch:word 64):=
w2n scratch+32<=w2n si /\w2n si+40<=w2n ch /\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl /\
mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32 /\mem(si+n2w 32)%w=panSem.Word rq /\
w2n scratch+32<=w2n rq /\w2n rq+80<=w2n ch /\bounded_request_table mem rq /\payload_hash_inputs mem pl ch scratch.
Theorem installed_payload_request_frame {F}(s t:state 64 F) ch si out scratch ret:
mapped s ->heap_ptr_at s ch ->w2n ch<=w2n heap_limit ->has_word s(strlit "si")si ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
payload_request_inputs(memory s)si ch scratch ->evaluate(full_request_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t ch scratch out.
Proof.
intros M H Hi Si O Sc Room (Ss & Gs & pl & rq & n & Ptr & Cnt & Cap & Rq & Sr & Gr & Table & Inputs) E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq payload_field_hash after_payload_hash).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(reached_payload_mark full_request_hash s s t (strlit "mark") alloc ch ret M H (reached_root _ _) E)
as(b & z & Site & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b ch) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(reached_payload_allocation full_request_hash s b z (strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]) seqbody 128 ch ret Mb Hb Hi ltac:(vm_compute;reflexivity)
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity) Site Alloc)
as(c & fin & At & Mc & Lc & Mem & Next & Gap & High & Body & End2).
set(next:=heap_next ch(n2w 128)) in *;assert(Fit:w2n ch+128<=dimword 64) by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:has_word c(strlit "si")si) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:has_word c(strlit "ch")ch) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence payload_field_hash _ _ _ _ eq_refl Body) as(u & Hash & Tail).
assert(Here:reached full_request_hash s after_payload_hash u) by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys full_request_hash s _ _ (proj1 M) eq_refl At)) as K.
pose proof(installed_payload_field_call c u next si pl ch scratch Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)
ltac:(lia) ltac:(rewrite Mc0;apply(payload_input_heap_weaken _ _ ch);[lia|exact Inputs]) Hash) as W.
assert(Save:forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a)
by(intros a Old Sep;rewrite(W a ltac:(lia) Sep ltac:(left;exact Old)),Mc0;reflexivity).
assert(Field:forall off,off+8<=40 ->memory u(si+n2w off)%w=memory s(si+n2w off)%w).
{ intros off B;assert(A:w2n(si+n2w off)%w=w2n si+off) by(apply frame_slot_offset;lia);apply Save;[lia|right;lia]. }
pose proof(proj1(discard_done _ _ _ _ Hash)) as L.
assert(Tu:bounded_request_table(memory u)rq) by(apply(digest_keeps_request_table c u next scratch ch rq);[rewrite Mc0;exact Table|exact Sr|lia|left;exact Gr|exact W]).
pose proof(payload_request_suffix_frame s u fin ch si rq out scratch n ret M H Hi Sc Here ltac:(unfold has_word;rewrite L;exact Sic)
ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact Oc) Ss Sr Gs Gr Fit Room ltac:(rewrite(Field 16 ltac:(lia));exact Cnt)
Cap ltac:(rewrite(Field 32 ltac:(lia));exact Rq) Tu Tail) as Rest.
intros a Old Sep D;rewrite End,End2,(Rest a Old Sep D);exact(Save a Old Sep).
Qed.
End QaDG.

Module QaWc.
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
Import Qbee Qbed Qad QbW QaVj QdT QaP Qab.
Import Qcvd Qzg QaNY Qcve QabW Qcp QaI QaC QaW.
Import QcMA QdaT QdaU QaWa Qa3M QbPX QdaV QbVR QaDG Qara.
Import lemmas.
Theorem bound_request_input {F}(start s t:state 64 F) si pl scratch hash np lo vh rq len ret:
mapped start ->reached QG.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->
has_word s(strlit "np")np ->has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->
has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->
evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)payload_args=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn [payload_args extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32) by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(returned_outer_payload_layout start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(fin & Hfin & High & Out & Obj & Layout).
destruct(input_decodes_hashable_payload start s t si pl scratch (np+lo)%w (vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)
as(u & last & hp & At & Run & Mt & Gt & Hu & Hcap & Siu & Su & Ptr & Initial & Vars).
assert(K:forall k w,k<>strlit "pl" ->has_word s k w ->has_word u k w) by(intros k w Diff;unfold has_word;rewrite Vars by exact Diff;auto).
destruct(installed_version_count start u last si vh rq ret M At Siu (K (strlit "o_vh") _ ltac:(discriminate) Vh)
(K (strlit "o_rq") _ ltac:(discriminate) Rq) B ltac:(lia) ltac:(pose proof(w2n_lt pl);lia) Run)
as(n & c & z & Size & Max & Stage & Tail & Gz & Mz & Stored & Gc & Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->has_word s k w ->has_word c k w)
by(intros k w N P Word;unfold has_word;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)outer_request_args=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn [outer_request_args extra.OPT_MMAP loc eval];rewrite(Values (strlit "np") _ ltac:(discriminate) ltac:(discriminate) Np),
(Values (strlit "o_rq") _ ltac:(discriminate) ltac:(discriminate) Rq),(Values (strlit "nlen") _ ltac:(discriminate) ltac:(discriminate) Len);
change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial)) as PlRoom.
destruct(outer_request_fields start c z si hp scratch (np+rq)%w (len-rq)%w n ret bounded_request_table
ltac:(intros m m' ptr T Keep;apply(bounded_table_transport _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)
ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(decoder_request_counts en end0 scratch hp (np+rq)%w (len-rq)%w rv Map Hp Sc0 ltac:(lia) Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia) Call))
M Stage (Values (strlit "si") _ ltac:(discriminate) ltac:(discriminate) Si) ltac:(unfold heap_ptr_at;rewrite Gc;exact Hu)
ltac:(rewrite Gc;exact Su) Gap ltac:(lia) Hcap Stored ArgRq Tail) as((top & Top & TopFit) & Nvh & Rp & Table).
unfold heap_ptr_at in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as <-.
exists top;split;[unfold heap_ptr_at;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(transport_payload_hash_inputs _ _ pl top top (before_payload pl) hash Layout ltac:(lia) _ ltac:(intros;reflexivity));pose proof(before_payload_end pl ltac:(lia));lia.
Qed.
End QaWc.

Module QaYN.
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
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Theorem stateless_input_hash_layout {F}(start s t:state 64 F) scratch hash si p len (limit:word 64) ret:
mapped start ->reached QG.entry_call start stateless_decoder_body s ->heap_ptr_at s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n heap_limit ->
has_word s(strlit "p")p ->has_word s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(outer_decoder_context start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(outer_allocation_context start u t scratch (p+n2w 2)%w (len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G1;exact H) P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(allocated_request_header start a t2 scratch (p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold heap_ptr_at;rewrite G2,G1;exact H) Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(payload_offset_context start b t3 si ((p+n2w 2)+n2w 16)%w (wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(checked_request_binding start o t4 scratch lo vh rq (wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia) Lo Vh Rq NLo E4) as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,has_word o k w ->has_word c k w) by(intros k w;unfold has_word;rewrite L5;auto).
set(pl:=heap_next si(n2w 96)) in *.
destruct(bound_request_input start c t4 si pl scratch hash ((p+n2w 2)+n2w 16)%w lo vh rq (wit-n2w 16)%w ret M R5
(K _ _ Sio) ltac:(unfold heap_ptr_at;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity) ltac:(rewrite G5;exact So) Gap Low Room Top
(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo) A B C ltac:(lia) E5) as(fin & Hp & CapF & Out & Hash).
pose proof(eq_trans D2(eq_trans D3 D4)) as Final;exists fin;split;[unfold heap_ptr_at;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
End QaYN.

Module QaBp.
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
Import Qat Q6r Q7D Qab QaA Qf8 Qzg Qae QaI Qad.
Import Qci QY Q8C Q5q Q6p Qaf QZ QeN Q1R QPy.
Import QbQ QON.
Import QaJU QaWb QaUt QaGi QaK4 QaWc QaDG.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaYN Qae9 QadE Qly Q9A Qaed Qzg QoH.
Lemma returning_tail_data {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem host_blob_hash_layout input (start s t:state 64 HostMemory) base scratch hash ret:
mapped start ->reached QG.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists fin,heap_ptr_at t fin /\w2n fin<=w2n heap_limit /\ret=ValWord si /\payload_request_inputs(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QoH.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_data _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(stateless_input_hash_layout start en end_ scratch hash si base (n2w(LENGTH input)) si ret M EndR Hnew
(eq_trans Snew Sc) ltac:(lia) ltac:(lia) Limit eq_refl eq_refl ltac:(unfold guest_input_length in Space;lia) ltac:(change(w2n heap_limit) with 2952790016 in Limit;lia) Run)
as(fin & HpFin & Bound & Out & Layout) end.
exists fin;split;[change(heap_ptr_at last fin);unfold heap_ptr_at;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(payload_request_inputs(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
End QaBp.

Module Q9T.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q6s.
Import QaBp Qag.
Import QaNa Qes.
Definition leaf_split_end:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))=>p|_=>panLang.Skip end.
End Q9T.

Module Q4H.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import QaW Q9R Qap QmT.
Import alignment.
Import Qab Q6N.
Import Q9T QcN.
Definition leaf_split_bind:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Q4H.

Module Qaas.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Q95.
Lemma branch_payload_separates limit kinds live n:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->kinds n=branch_block ->
disjoint_cells(cells(trie_graph_assertion kinds live))(fun a=>a=(n+n2w 160)%w \/a=(n+n2w 168)%w).
Proof.
intros Lim(Fit & Sep) In K a (b & Is & Edge) W.
pose proof(Fit n In) as Ncap;rewrite K in Ncap;cbn [trie_block_bytes] in Ncap.
destruct(decide(b=n)) as[->|Ne].
- rewrite K in Edge;destruct Edge as[->|(i & Lt & ->)];destruct W as[Eq|Eq];apply(f_equal w2n) in Eq;unfold QpX.slot_address in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- pose proof(structural_word_in_block (kinds b)b a ltac:(specialize(Fit b Is);lia) Edge) as Range.
destruct(Sep b n Is In Ne) as[Before|After];try rewrite K in After;cbn [trie_block_bytes] in *;
destruct W as[->| ->];rewrite frame_slot_offset in Range by lia;lia.
Qed.
Lemma terminal_value_frame {F}(s u t:state 64 F) limit kinds live node key vk lk ptr len:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->kinds node=branch_block ->
holds(trie_graph_assertion kinds live)(memory s) ->has_word s key node ->has_word s vk ptr ->has_word s lk len ->
evaluate(panLang.Store(increment key(n2w 160))(Var Local vk),s)=(None,u) ->
evaluate(panLang.Store(increment key(n2w 168))(Var Local lk),u)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\globals t=globals s /\locals t=locals s /\
forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a.
Proof.
intros Limit Blocks In K Graph N V L A B.
destruct(header_store s u key node 160 (Var Local vk) ptr N V A) as(Lu & Gu & M1).
assert(Nu:has_word u key node) by(unfold has_word;rewrite Lu;exact N).
assert(Len:has_word u lk len) by(unfold has_word;rewrite Lu;exact L).
destruct(header_store u t key node 168 (Var Local lk) len Nu Len B) as(Lt & Gt & M2).
assert(Frame:forall a,a<>(node+n2w 160)%w ->a<>(node+n2w 168)%w ->memory t a=memory s a).
{ intros a X Y;rewrite M2,M1;repeat destruct(decide _);congruence. }
split;[|exact(conj(eq_trans Gt Gu)(conj(eq_trans Lt Lu)Frame))].
eapply(heap_frame (trie_graph_assertion kinds live) _ (memory s)(memory t));[|exact(branch_payload_separates limit kinds live node Limit Blocks In K)|exact Graph].
intros a Ne;apply Frame;tauto.
Qed.
End Qaas.

Module Qb14.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qjk QgS QjP QaJT QaCT QdQ QU Qfz Qajj QOZ QQ QJ QaF.
Open Scope N_scope.
Import Qiw QaC QaI QaZ Qae6 QacK Qau QaM Qe2.
Import asm.
Import QaBN Qai9.
Local Opaque evaluate.
Import QaGR QaTp Qai9 QaM QpX Qtq QkY.
Lemma setup_selected_slot {F} branch delta (s t:state 64 F) node slot:
has_word s(strlit "node")node ->eval s(child_address branch)=Some(ValWord slot) ->
evaluate(child_setup(child_address branch)delta,s)=(None,t) ->
has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")(theWord(memory s slot)).
Proof.
intros Node Addr E;destruct(sequence_normal _ _ _ _ E) as (u & Save & Body).
destruct(sequence_normal _ _ _ _ Body) as (v & Fetch & Tail).
destruct(sequence_normal _ _ _ _ Tail) as (z & Slot & Advance).
destruct(sequence_normal _ _ _ _ Advance) as (y & Level & Go).
destruct(assigned_value _ _ _ _ Go) as (gv & _ & ->);destruct(assigned_value _ _ _ _ Level) as (lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot) as (sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch) as (cv & Read & ->).
destruct(read_child_pointer _ _ _ Read) as (p & w & At & M & ->).
rewrite child_address_frame,At in Address;injection Address as <-.
rewrite(assign_from_word _ _ _ _ _ Node Save) in *.
assert(P:p=slot).
{ assert(H:eval(set_var(strlit "r")(ValWord node)s)(child_address branch)=eval s(child_address branch)).
{ destruct branch;cbn [child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
rewrite H,Addr in At;injection At as <-;reflexivity. }
subst p;change(memory s slot=panSem.Word w) in M;rewrite M.
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
Lemma descent_slot_eval {F}(s:state 64 F) node i:
has_word s(strlit "node")node ->has_word s(strlit "idx")(n2w i) ->
eval s(child_address true)=Some(ValWord(slot_address node i)).
Proof.
intros N J;cbn [child_address eval extra.OPT_MMAP];rewrite N,J.
change(Some(ValWord(node+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address node i))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
End Qb14.

Module Qbem.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Q4H QDx Qmd QvL.
Import Qb14 QaGR QaBN Quw QR0 Qtq QkY.
Definition branch_index_arm:=match insert_branch with If _ _ p=>p|_=>panLang.Skip end.
Lemma loaded_address_byte {F}(s:state 64 F) (e:exp 64) addr:eval s e=Some(ValWord addr) ->
eval s(LoadByte e)=eval s(LoadByte(panLang.Const addr)).
Proof. intro H;cbn [eval];rewrite H;reflexivity. Qed.
Theorem indexed_branch_selection {F}(s t:state 64 F) kinds live node key len level floor:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->kinds node=branch_block ->
has_word s(strlit "node")node ->has_word s(strlit "key")key ->has_word s(strlit "level")level ->
nibble_slice s key len floor ->w2n level<w2n len ->evaluate(branch_index_arm,s)=(None,t) ->
exists i,i<16 /\let slot:=QpX.slot_address node i in let child:=theWord(memory s slot) in
has_word t(strlit "r")node /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\
live_child live child /\memory t=memory s.
Proof.
intros Graph In Kind N K L (_ & Bytes) Lt E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & Read & _ & Setup & ->).
pose proof(Bytes (w2n level)Lt) as Byte;rewrite n2w_w2n in Byte.
destruct(small_nibble_index s (key+level)%w Byte) as(i & Small & Value).
assert(V:eval s(LoadByte(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")]))=Some(ValWord(n2w i))).
{ rewrite(loaded_address_byte s _ (key+level)%w);[exact Value|].
cbn [eval extra.OPT_MMAP];rewrite K,L.
change(Some(ValWord(key+(level+n2w 0))%w)=Some(ValWord(key+level)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite V in Read;injection Read as <-.
set(en:=set_var(strlit "idx")(ValWord(n2w i))s) in *.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Idx:has_word en(strlit "idx")(n2w i)) by reflexivity.
change(evaluate(branch_descends,en)=(None,z)) in Setup;rewrite(proj2 checked_child_setups) in Setup.
destruct(setup_selected_slot true _ en z node _ Nd (descent_slot_eval en node i Nd Idx) Setup) as(S & Child).
destruct(child_setup_link true _ en z node Nd Setup) as(Mem & R & _).
destruct(Graph node In) as(_ & Edges);rewrite Kind in Edges.
exists i;split;[exact Small|];cbn zeta;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact S]|split;[apply leave_word;[discriminate|exact Child]|exact(conj(Edges i Small)Mem)]]].
Qed.
End Qbem.

Module Qb15.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import Qaas QaBN.
Definition insert_terminal:=match insert_branch with If _ p _=>p|_=>panLang.Skip end.
End Qb15.

Module Qbm0.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import Qaas QaBN.
Import Qbem Qmd Quw Qag Qce.
Import Qb14 QaTp Qai9.
Import Qb15 Qhm QbQ.


Lemma branch_setup_running {F}(s t:state 64 F):evaluate(branch_index_arm,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Run & ->).
apply leave_word;[discriminate|].
do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ Run) as(u & _ & Tail);clear Run;rename Tail into Run).
destruct(assignment_state _ _ _ _ Run) as(w & [= <-] & ->);reflexivity.
Qed.
End Qbm0.

Module Qa84.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Q4H QDx Qmd QvL.
Import Qbm0 QbGB Quw.
Definition insertion_key_operands {F}(s:state 64 F):=exists key len level floor ptr size,
has_word s(strlit "key")key /\has_word s(strlit "level")level /\has_word s(strlit "klen")len /\
has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size /\nibble_slice s key len floor /\w2n level<=w2n len.
End Qa84.

Module Qb9D.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import Qat QaB.
Import QaRq QoD.
Import Qaas QaBN.
Import Qb14 QaTp Qai9.
Import Qmc.
Import Qbem Qb15 Qmd Quw Qag Qce.
Import Qa1p QanO.
Lemma live_cache_disjoint limit kinds live node a:
limit<=dimword 64 ->trie_blocks limit live kinds ->live node ->
structural_cell kinds live a ->~cache_cell node a.
Proof.
intros Limit Blocks N (n & In & Edge) Cache.
pose proof(proj1 Blocks n In) as Fit;pose proof(proj1 Blocks node N) as NodeFit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(A:w2n node+8<=w2n a /\w2n a<=w2n node+24).
{ destruct Cache as[->|[->| ->]];rewrite frame_slot_offset by lia;lia. }
destruct(decide(n=node)) as[->|Ne].
- destruct Edge as[->|E];[lia|]. destruct(kinds node);cbn [trie_block_bytes] in *;try contradiction.
+ subst a;rewrite frame_slot_offset in A by lia;lia.
+ destruct E as(i & Lt & ->);unfold QpX.slot_address in A;rewrite frame_slot_offset in A by lia;lia.
- pose proof(structural_word_in_block (kinds n) n a ltac:(lia) Edge) as Extent;destruct(proj2 Blocks n node In N Ne);lia.
Qed.
End Qb9D.

Module QaUx.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH.
Import QaW QmW.
Import QIX Qeu.
Import QacK Qae6 Qe2 Qjk Qjc Qgz QjL.
Import QNR.
Import Q4H QDx QvL.
Import Qbm0 QbGB.
Import Qa84 Qa1p Qb9D.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import Qaas QaBN.
Import Qbem Qmd Quw Qag Qce.
Import Qb14 QaTp Qai9.
Import Qb15 Qhm QbQ.
Import asm.
Import QaZZ Qjk QjP QaL QaB QJ Qiw QOM QdQ QU QjL QgS QN.
Import QT QaU Qau QaM Qcy Q0x Qcp Qdf Qat QsG.
Import list.
Import Q6o Qaj QacK.
Import Qae6 QaZ Qe2 QZ.
Import QaBN QaI QhD QbA.
Import Qba QaJT Qmd.
Import Qbvh.
Import Qbvi Qhm Q4p.
Definition extension_mismatch:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ _ q)))=>q|_=>panLang.Skip end.
Definition outside_extension_locals k:=k<>strlit "seg" /\k<>strlit "sl" /\k<>strlit "pl".
Lemma prefix_result_one (vs:list(v 64)) pc ls rt: lookup_code guest_table (strlit "common_prefix_length") vs=Some(pc,(ls,rt)) ->rt=One.
Proof. unfold lookup_code;rewrite prefix_decl;destruct(_ && _)%bool;[intros[= <- <- <-];reflexivity|discriminate]. Qed.
Theorem reached_extension_arms {F}(start s t:state 64 F) node key level len:
mapped start ->reached QG.entry_call start insert_extension s ->has_word s(strlit "node")node ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")len ->
w2n level<=w2n len ->evaluate(insert_extension,s)=(None,t) ->
exists en fin seg sl pl,
let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached QG.entry_call start arm en /\evaluate(arm,en)=(None,fin) /\
(forall key len floor,nibble_slice s key len floor ->nibble_slice en key len floor) /\memory en=memory s /\globals en=globals s /\memory t=memory fin /\globals t=globals fin /\
(forall k w,outside_extension_locals k ->has_word s k w ->has_word en k w) /\
(forall k w,outside_extension_locals k ->has_word fin k w ->has_word t k w) /\
has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl /\
memory s(node+n2w 32)%w=Word seg /\memory s(node+n2w 40)%w=Word sl /\
w2n pl<=w2n sl /\w2n pl<=w2n len-w2n level.
Proof.
intros M At Node Key Level Len Room E;pose proof(path_code _ _ (proj1 M) _ _ At) as Code.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(x & u & Read & At1 & B & ->).
destruct(memory s(node+n2w 32)%w) as[seg] eqn:Seg;pose proof(node_field_value s node 32 seg x Node Seg Read) as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At1 B) as(y & v & Read2 & At2 & Call & ->).
destruct(memory s(node+n2w 40)%w) as[sl] eqn:Size;pose proof(node_field_value a node 40 sl y Na Size Read2) as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a) in *.
pose proof(normal_bind_clock _ _ _ _ _ b v Call) as Clock.
destruct(normal_bind _ _ _ _ _ _ _ Call) as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
assert(Site:QJ.entry_call b(strlit "common_prefix_length")insertion_prefix_args pc ls rt) by(exists vs;auto).
assert(S:has_word b(strlit "seg")seg /\has_word b(strlit "sl")sl /\has_word b(strlit "key")key /\has_word b(strlit "level")level /\has_word b(strlit "klen")len).
{ unfold b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct S as(S & L & K & Lv & Kl).
destruct(insertion_matched_prefix b z pc ls rt val seg sl key level len Code S L K Lv Kl Site Run) as(pl & -> & P & Q).
rewrite word_sub_w2n in Q by(apply WORD_LS;exact Room).
assert(Cb:code b=guest_table) by exact Code.
change(lookup_code (code b)(strlit "common_prefix_length")vs=Some(pc,(ls,rt))) in Look.
assert(Rt:rt=One) by(apply(prefix_result_one vs pc ls rt);rewrite <-Cb;exact Look).
subst rt;set(en:=set_var(strlit "pl")(ValWord pl)(set_locals(locals b)z)) in *.
assert(Fields:has_word en(strlit "seg")seg /\has_word en(strlit "sl")sl /\has_word en(strlit "pl")pl).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Fields as(Se & Sl & Pl).
pose proof(compare_locals en _ _ pl sl Pl Sl) as Guard.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(AtIf:reached QG.entry_call start p en)
by(eapply reached_child;[exact At2|eapply continuation_run;[exact Site|exact Run|reflexivity|reflexivity]]) end.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ en _ Guard)) as Ch.
pose proof Look as Guest;change(code b) with(code s) in Guest;rewrite Code in Guest.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls One Guest (set_locals ls(dec_clock b)) z _ Code Run) as Obs.
exists en,fin,seg,sl,pl;cbn zeta.
assert(Selected:let arm:=if bool_decide(pl=sl) then extension_matched else extension_mismatch in
reached QG.entry_call start arm en /\evaluate(arm,en)=(None,fin)).
{ destruct(bool_decide(pl=sl));[rewrite(take_true _ _ _ _ Guard) in Tail|rewrite(take_false _ _ _ _ Guard) in Tail];split;assumption. }
destruct Selected as(T & U);split;[exact T|split;[exact U|]].
split.
{ intros ptr size floor H;change(nibble_slice z ptr size floor);eapply(cleared_key_slice (set_locals ls(dec_clock b)) z pc _ ptr size floor Run);[intro addr;left;rewrite(f_equal fst Obs:memory z=memory s);reflexivity|exact H]. }
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|split;[reflexivity|split;[reflexivity|]]]].
split.
- intros k w (D1 & D2 & D3) Old;unfold en,b,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[intros k w (D1 & D2 & D3) H;repeat(apply leave_word;[congruence|]);exact H|].
repeat split;assumption.
Qed.
End QaUx.

Module QaZ7.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Definition extension_wrap:=match extension_mismatch with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
End QaZ7.

Module QaYO.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH.
Import QaW QmW.
Import QIX Qeu.
Import QacK Qae6 Qe2 Qjk Qjc Qgz QjL.
Import QNR.
Import Q4H QDx QvL.
Import Qbm0 QbGB.
Import Qa1p Qb9D.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import Qaas QaBN.
Import Qbem Qmd Quw Qag Qce.
Import Qb14 QaTp Qai9.
Import Qb15 Qhm QbQ.
Import Qa84 QaUx Qbvi.






Lemma matched_sets_go {F}(s t:state 64 F):evaluate(extension_matched,s)=(None,t) ->has_word t(strlit "go")(n2w 1).
Proof.
intro E;do 4 (let u:=fresh "mid" in destruct(seq_done _ _ _ _ E) as(u & _ & Tail);clear E;rename Tail into E).
destruct(assignment_state _ _ _ _ E) as(w & [= <-] & ->);reflexivity.
Qed.
End QaYO.

Module Qa3P.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Definition split_extension_body:=function_body guestFn__split_extension.
End Qa3P.

Module Qa7P.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Definition split_suffix_body:=match split_extension_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
End Qa7P.

Module Qa7Q.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Definition suffix_byte (p:mlstring):exp 64:=LoadByte(Op asm.Add[Var Local p;Var Local(strlit "pl")]).
Definition split_edge (idx:exp 64) k:prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]])(Var Local k).




Definition split_new_side:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq _ p))=>p|_=>panLang.Skip end.
Definition split_old_wrap:=match split_suffix_body with Dec _ _ _ (Seq _ (Seq(If _ p _) _))=>p|_=>panLang.Skip end.
Definition split_leaf_bind:=match split_new_side with Dec _ _ _ (Seq(If _ _ (Dec _ _ _ (Seq _ p))) _)=>p|_=>panLang.Skip end.
End Qa7Q.

Module Qbvz.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Definition split_write_mark (k:mlstring)(p:prog 64):=match p with
|panLang.Store(Op asm.Add[Var Local br;panLang.Const _;Panop Mul [_;panLang.Const _]])(Var Local rhs)=>bool_decide(br=strlit "br")&&bool_decide(rhs=k)|_=>false end.


Definition incoming_store_path:=[declaration_tail;seq_second;binding_tail].
End Qbvz.

Module QuU.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q.
Lemma binding_exit_view {F} k sh f args q root (start s t:state 64 F):
reached root start (DecCall k sh f args q) s ->evaluate(DecCall k sh f args q,s)=(None,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Tail;injection E as -> <-.
assert(Entry:QJ.entry_call s f args b ls rt) by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
End QuU.

Module Qbsa.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import QuU Qa7Q QVh QaA QuK Qes.
Lemma selected_normal_arm {F}(start s t:state 64 F) g p q:
reached QG.entry_call start(If g p q)s ->evaluate(If g p q,s)=(None,t) ->
(reached QG.entry_call start p s /\evaluate(p,s)=(None,t)) \/(reached QG.entry_call start q s /\evaluate(q,s)=(None,t)).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s g) as[[[w]| |]|] eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ At(branch_run g p q s w G)) as Side.
destruct(negb _) in Side,E;[left|right];auto.
Qed.
End Qbsa.

Module Qby1.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P Qzg QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Definition read_mark:=path_mark incoming_store_path (split_write_mark(strlit "lf")).
End Qby1.

Module Q6b.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.


Lemma fresh_frames_backing_slice {F}(s t:state 64 F) p ret base size key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
nibble_slice s key len(w2n base) ->nibble_slice t key len(w2n base).
Proof.
intros Run (_ & _ & _ & _ & Outside) Slice.
apply(frame_key_slice s t p (Some(panSem.Return ret)) key len(w2n base) (fun a=>w2n base<=w2n a) Run Slice).
- intros a Miss;apply Outside;left;lia.
- intros a Read Above;pose proof(nibble_cells_below key len(w2n base)a(proj1 Slice)(w2n_lt base)Read);lia.
Qed.
End Q6b.

Module Qby2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import QbVP Q6b Quw.
Lemma leaf_tail_path {F} (s t:state 64 F) base nib nlen ptr len ret:
has_word s(strlit "nd")base ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(node_tail guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(base+n2w 32)%w=panSem.Word nib /\memory t(base+n2w 40)%w=panSem.Word nlen.
Proof.
intros Base Nib Nlen Ptr Len Run.
assert(V:forall off f,In(off,f)leaf_fields ->exists v,field_value s f=Some(Val v)).
{ intros off f H;repeat destruct H as [H|H];try contradiction;injection H as E1 E2;subst off f;cbn [field_value];eauto; eexists;eassumption || reflexivity. }
pose proof(constructor_word_sound (strlit "nd") leaf_fields s t base ret Base V Run) as W.
unfold has_word in *.
split;
match goal with |-memory t ?a=_=>specialize(W a);cbn [leaf_fields constructor_word field_value] in W;rewrite Nib,Nlen,Ptr,Len in W;
repeat match type of W with context[if decide ?P then _ else _]=>destruct(decide P) as [Eq|Neq];[try solve[apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq];clear Eq|try solve[exfalso;apply Neq;reflexivity];clear Neq] end;now injection W end.
Qed.
End Qby2.

Module QPI.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Definition path_block k:=k=leaf_block \/k=extension_block.









Import Q3t.
End QPI.

Module QIU.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Definition live_node_cell (live:word 64->Prop) kinds(a:word 64):=exists n,live n /\w2n n<=w2n a<w2n n+trie_block_bytes(kinds n).
Definition separated_graph_paths {F}(s:state 64 F) floor live kinds:=forall n,live n ->path_block(kinds n) ->
exists key len,memory s(n+n2w 32)%w=Word key /\memory s(n+n2w 40)%w=Word len /\
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).


Lemma separate_paths_frame {F}(s t:state 64 F) floor live kinds p res writes:
evaluate(p,s)=(res,t) ->writes_within writes(memory s)(memory t) ->
(forall a,writes a ->live_node_cell live kinds a) ->
(forall n,live n ->path_block(kinds n) -> ~writes(n+n2w 32)%w /\ ~writes(n+n2w 40)%w) ->
separated_graph_paths s floor live kinds ->separated_graph_paths t floor live kinds.
Proof.
intros Run W Cells Header Sep n In Kind;destruct(Sep n In Kind) as(key & len & Ptr & Size & Old & Disj).
destruct(Header n In Kind) as(A & B);exists key,len;rewrite(W _ A),(W _ B).
split;[exact Ptr|split;[exact Size|split;[|exact Disj]]].
destruct Old as[Zero|Slice];[left;exact Zero|right].
apply(frame_key_slice s t p res key len floor writes Run Slice W);intros a Byte Touch;exact(Disj a Byte(Cells a Touch)).
Qed.
Lemma node_offset_frame live kinds limit src (off:N):
limit<=dimword 64 ->trie_blocks limit live kinds ->live src ->off+8<=trie_block_bytes(kinds src) ->
(path_block(kinds src) ->off<>32 /\off<>40) ->
live_node_cell live kinds (src+n2w off)%w /\ forall n,live n ->path_block(kinds n) ->
(n+n2w 32)%w<>(src+n2w off)%w /\ (n+n2w 40)%w<>(src+n2w off)%w.
Proof.
intros Lim(Fit & Sep) In Size Other;pose proof(Fit src In) as Bound.
assert(S:w2n(src+n2w off)%w=w2n src+off) by(apply frame_slot_offset;lia).
split;[exists src;rewrite S;split;[exact In|lia]|].
intros n N Kind;pose proof(Fit n N) as H.
assert(Room:48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
destruct(decide(src=n)) as[->|Ne].
- destruct(Other Kind) as(D1 & D2);split;intro Eq;apply(f_equal w2n) in Eq;rewrite S,frame_slot_offset in Eq by lia;lia.
- destruct(Sep src n In N Ne);split;intro Eq;apply(f_equal w2n) in Eq;rewrite S,frame_slot_offset in Eq by lia;lia.
Qed.
End QIU.

Module Q74.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Import QIU.
Lemma prefix_disjoint_fresh live kinds base kind key (len:word 64):
(len=n2w 0 \/ w2n key+w2n len<=w2n base) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell (fun n=>live n \/n=base)(extended_kind kinds base kind)).
Proof.
intros Size Old a Read (n & Member & Range);unfold extended_kind in Range.
destruct(decide(n=base)) as[->|Ne].
- destruct Size as[->|Fit];[destruct Read as(i & Impossible & _);change(i<0) in Impossible;lia|].
pose proof(nibble_cells_below _ _ _ _ Fit (w2n_lt base) Read);lia.
- apply(Old a Read);exists n;split;[destruct Member;tauto|exact Range].
Qed.
Definition path_storage {F}(s:state 64 F) node limit live kinds:=exists key len,
memory s(node+n2w 32)%w=Word key /\memory s(node+n2w 40)%w=Word len /\(len=n2w 0 \/nibble_slice s key len limit) /\
disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).
Theorem fresh_separated_graph_paths {F}(s t:state 64 F) p ret base size kind kinds live:
trie_blocks(w2n base)live kinds ->separated_graph_paths s(w2n base)live kinds ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
(path_block kind ->path_storage t base(w2n base)live kinds) ->
separated_graph_paths t(w2n(heap_next base(n2w size)))(fun n=>live n \/n=base)(extended_kind kinds base kind).
Proof.
intros Blocks Old Run Fresh New n Member Kind.
assert(Grow:w2n base<=w2n(heap_next base(n2w size))) by(pose proof(proj1(proj2 Fresh));lia).
unfold extended_kind in Kind;assert(At:path_storage t n(w2n base)live kinds).
{ destruct(decide(n=base)) as[->|Ne];[exact(New Kind)|].
destruct Member as[In|Eq];[|contradiction].
destruct(Old n In Kind) as(key & len & Ptr & Len & Slice & Disj).
pose proof Fresh as(_ & _ & _ & _ & Away);pose proof(proj1 Blocks n In) as H.
assert(Room:w2n n+48<=w2n base) by(destruct Kind as[E|E];rewrite E in H;cbn in H;lia).
assert(Fm:forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Lt;apply Away;left;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia. }
exists key,len;rewrite !Fm by lia;split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply fresh_frames_backing_slice;eassumption]. }
destruct At as(key & len & Ptr & L & Slice & Disj).
exists key,len;split;[exact Ptr|split;[exact L|split]].
- destruct Slice as[Zero|(Fit & B)];[left;exact Zero|right;split;[lia|exact B]].
- apply(prefix_disjoint_fresh live kinds base kind key len);[destruct Slice as[Zero|(Fit & _)];auto|exact Disj].
Qed.
End Q74.

Module Qcjn.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Import QhM Qes QaA QIU QaM QpX.
Definition node_post {F}(s:state 64 F) limit live kinds:=
holds(trie_graph_assertion kinds live)(memory s) /\separated_graph_paths s limit live kinds.
End Qcjn.

Module Q3i.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Import QIU.
Import Q74.
Definition graph_key_buffer {F}(s:state 64 F) limit live kinds key len:=
(len=n2w 0 \/nibble_slice s key len limit) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds).
Lemma allocated_graph_key {F}(s:state 64 F) old limit live kinds key len:
old<=w2n key ->aligned 3 key ->limit<dimword 64 ->trie_blocks old live kinds ->
nibble_slice s key len limit ->graph_key_buffer s limit live kinds key len.
Proof.
intros Low Align Cap Blocks Slice;split;[right;exact Slice|].
intros a(j & I & ->)(n & In & Lo & Hi).
pose proof(proj1 Blocks n In) as Bound;destruct Slice as(Fit & _).
unfold byte_align in Hi;rewrite w2n_align in Hi;change(w2n(key+n2w j)%w/8*8<w2n n+trie_block_bytes(kinds n)) in Hi.
rewrite frame_slot_offset in Hi by lia.
assert(D:w2n key mod 8=0).
{ apply aligned_iff in Align;exact Align. }
pose proof(N.div_mod (w2n key) 8 ltac:(lia));lia.
Qed.
Lemma borrowed_graph_key_suffix {F}(s:state 64 F) limit live kinds key len off:
limit<dimword 64 ->graph_key_buffer s limit live kinds key len ->off<=w2n len ->
graph_key_buffer s limit live kinds(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros Cap (Slice & Away) B.
assert(Sz:w2n len-off<dimword 64) by(pose proof(w2n_lt len);lia).
split.
- destruct Slice as[->|Data];[left;reflexivity|right;exact(nibble_slice_suffix s key len limit off Cap Data B)].
- intros a(j & I & ->) Node;rewrite w2n_n2w,N.mod_small in I by exact Sz.
eapply Away;[|exact Node];exists(off+j);split;[lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
Lemma stored_graph_key {F}(s:state 64 F) limit live kinds n key len:
separated_graph_paths s limit live kinds ->live n ->path_block(kinds n) ->
memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->
graph_key_buffer s limit live kinds key len.
Proof. intros Paths In Kind Ptr L;destruct(Paths n In Kind) as(k & l & K & Len & Slice & Away);rewrite Ptr in K;rewrite L in Len;injection K as <-;injection Len as <-;exact(conj Slice Away). Qed.
End Q3i.

Module Q7G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import QbVP Q6b Quw.
Import Qby2.
Theorem published_leaf_key_fields {F}(s t:state 64 F) hp nib nlen ptr len ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t(hp+n2w 32)%w=Word nib /\memory t(hp+n2w 40)%w=Word nlen.
Proof.
intros Map H Lim Nib Nlen Ptr Len Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & v & z & u & [= <-] & Look & Alloc & Tail & ->).
unfold lookup_code in Look;rewrite Map,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
apply(heap_alloc_return _ _ (n2w 64) _) in Alloc;[|exact Map|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 64:word64)))(strlit "n")=Some(ValWord(n2w 64:word64)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Alloc as (base & Old & _ & _ & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base)) in Old;rewrite H in Old;injection Old as <-.
lazymatch type of Tail with evaluate(_,?x)=_=>set(entry:=x) in Tail end.
assert(K:has_word entry(strlit "nd")hp /\has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")nlen /\has_word entry(strlit "vptr")ptr /\has_word entry(strlit "vlen")len).
{ unfold entry,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(Nd & Ni & Nl & Pt & Vl).
destruct(leaf_tail_path entry u hp nib nlen ptr len ret Nd Ni Nl Pt Vl Tail) as(Path & Size).
exact(conj Path Size).
Qed.
End Q7G.

Module QHM.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qaja QPI QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import Q3t Q74 QIU Qcjn Q3i Q7G.
Import QNR QFf QkY.
Definition path_cells_above {F}(s:state 64 F) lo live kinds:=forall n,live n ->path_block(kinds n) ->
forall key len,memory s(n+n2w 32)%w=Word key ->memory s(n+n2w 40)%w=Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a.
Definition indexed_path_graph {F}(s:state 64 F)h:=exists hp out dst root sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Lemma empty_index_path_graph {F}(s:state 64 F) h:empty_index_handle s h ->indexed_path_graph s h.
Proof.
intros(hp & out & dst & Ptr & Hash & Key & Room & Low & IndexLow & Handle).
exists hp,out,dst,(n2w 0),(n2w 0),(fun _:word 64=>False),(fun _:word 64=>leaf_block);split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n Bad;contradiction|split;[exact Handle|split;[split;intros;contradiction|split;[intros n Bad;contradiction|split;[left;reflexivity|split;intros n Empty;contradiction]]]]].
Qed.
Lemma indexed_path_graph_valid {F}(s:state 64 F) h:indexed_path_graph s h ->indexed_graph s h.
Proof. intros(hp & out & dst & root & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & H & B & G & Child & _).
exists hp,out,dst,root,sec,live,kinds;repeat first[assumption|split].
Qed.
Theorem frame_high_paths {F}(s t:state 64 F) lo limit kinds live p res:
limit<=dimword 64 ->trie_blocks limit live kinds ->(forall n,live n ->lo<=w2n n) ->
separated_graph_paths s limit live kinds ->path_cells_above s lo live kinds ->
evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->memory t a=memory s a) ->
separated_graph_paths t limit live kinds /\path_cells_above t lo live kinds.
Proof.
intros Lim Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->path_block(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as L.
assert(48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite frame_slot_offset by lia;lia. }
split.
- intros n In Kind;destruct(Paths n In Kind) as(k & l & K & L & Data & Disj).
exists k,l;rewrite !Header by (assumption || lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
apply(frame_key_slice s t p res k l limit (fun a=>w2n a<lo) Run Slice).
+ intros a Outside;apply Away;lia.
+ intros a A Low;pose proof(Keys n In Kind k l K L a A);lia.
- intros n In Kind k l K L;rewrite Header in K,L by(assumption || lia);exact(Keys n In Kind k l K L).
Qed.
End QHM.

Module Qbsb.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qaja QPI QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import Q3t Q74 QIU Qcjn Q3i Q7G.
Import QNR QFf QkY.
Import QHM.
Lemma nibble_word_extent key (len hp:word 64) a:
aligned 3 hp ->w2n key+w2n len<=w2n hp ->nibble_cells key(w2n len)a ->w2n a+8<=w2n hp.
Proof.
intros Al Fit Cell;pose proof(nibble_cells_below key len(w2n hp)a Fit(w2n_lt hp)Cell) as Less.
apply aligned_iff in Al;change(w2n hp mod 8=0) in Al.
destruct Cell as(i & B & ->);unfold byte_align in *;rewrite w2n_align in *.
change(w2n(key+n2w i)%w/8*8<w2n hp) in Less;change(w2n(key+n2w i)%w/8*8+8<=w2n hp);lia.
Qed.
Theorem frame_existing_path_region {F}(s t:state 64 F) lo (hp:word 64) next kinds live p res:
aligned 3 hp ->w2n hp<=next ->trie_blocks(w2n hp)live kinds ->(forall n,live n ->lo<=w2n n) ->
separated_graph_paths s(w2n hp)live kinds ->path_cells_above s lo live kinds ->
evaluate(p,s)=(res,t) ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
separated_graph_paths t next live kinds /\path_cells_above t lo live kinds.
Proof.
intros Al Grow Blocks Above Paths Keys Run Away.
assert(Header:forall n,live n ->path_block(kinds n) ->forall off,off<=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off B;pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as L.
assert(48<=trie_block_bytes(kinds n)) by(destruct Kind as[E|E];rewrite E;cbn;lia).
apply Away;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros n In Kind;destruct(Paths n In Kind) as(k & l & K & L & Data & Disj).
exists k,l;rewrite !Header by(assumption || lia);split;[exact K|split;[exact L|split;[|exact Disj]]].
destruct Data as[Zero|Slice];[left;exact Zero|right].
assert(New:nibble_slice t k l(w2n hp)).
{ apply(frame_key_slice s t p res k l (w2n hp)(fun a=>w2n a<lo \/w2n hp<w2n a+8) Run Slice).
- intros a Miss;apply Away;lia.
- intros a A Bad;pose proof(Keys n In Kind k l K L a A);pose proof(nibble_word_extent k l hp a Al(proj1 Slice)A);lia. }
destruct New as(Fit & Bytes);split;[lia|exact Bytes].
- intros n In Kind k l K L;rewrite Header in K,L by(assumption || lia);exact(Keys n In Kind k l K L).
Qed.
End Qbsb.

Module Q0Z.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QNR Qa83 Qtq QanO.
Import Qa7O.
Import QHM Qbsb Q3i.
Import alignment.
Import QPI QIU QRl Qym.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition encoded_index_paths {F}(s:state 64 F) h:=exists hp out dst root sec live kinds key len,
indexed_path_witness s h hp out dst root sec live kinds /\FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\
w2n h+16<=w2n key /\aligned 3 key /\trie_blocks(w2n key)live kinds /\graph_key_buffer s(w2n hp)live kinds key len.
Lemma encoded_index_paths_valid {F}(s:state 64 F) h:encoded_index_paths s h ->indexed_path_graph s h.
Proof. intros(hp & out & dst & root & sec & live & kinds & key & len & Graph & _).
exists hp,out,dst,root,sec,live,kinds;exact Graph. Qed.
Theorem indexed_path_key_binding {F}(start st before:state 64 F) handle:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->
has_word st(strlit "m")handle ->indexed_path_graph st handle ->
child_run setter_body st setter_root_site before ->
has_word before(strlit "m")handle /\encoded_index_paths before handle.
Proof.
intros M B Site Hm (hp & out & dst & root & sec & live & kinds & Hp & Out & Index & Room & Low & Idx & Above & Handle & Blocks & Graph & Valid & Paths & Keys) Edge.
assert(Nodes:forall n,live n ->key_workspace_end out<=w2n n) by(intros n In;specialize(Above n In);lia).
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_scratch_workspace start st setter_body M B eq_refl Site) as(Layout & o & _ & Output & x & X & Span).
rewrite Out in Output;injection Output as <-;rewrite Hp in X;injection X as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)
as(pc & ls & rt & val & z & (vs & Args & Look & Tick) & Exec & ->).
cbn [OPT_MMAP eval] in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key")) as[k|];[|discriminate Args].
injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(function_body guestFn_mpt_nibble_key,Comb [One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(En:has_word entry(strlit "klen")n) by(unfold entry,has_word;cbn [set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(OutBound:w2n out+32<=dimword 64) by(pose proof(w2n_lt hp);lia).
pose proof(key_conversion_frame entry z hp n val sponge_state_address sponge_pad_address sponge_frontier out) as Transfer.
destruct(setter_handle_footprint handle root sec hp out Room Low) as(Fh & Ph).
destruct(indexed_graph_key_footprint hp kinds live out Blocks Nodes) as(Ft & Pt).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Ft Pt Graph Exec) as TreeZ.
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec) as(hashed & More & (Ret & Next & NextCap & Slice) & _).
pose proof(full_globals_sound (strlit "mpt_key_scratch") _ (preserves_key_sound _ 16) _ (proj1 key_preserves_workspaces) entry z _ C Exec) as KeyG.
pose proof(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound _ 16) _ (proj2 key_preserves_workspaces) entry z _ C Exec) as HashG.
destruct(setter_site_heap start st setter_body M B eq_refl Site) as(actual & HH & _ & _ & Al);rewrite Hp in HH;injection HH as <-.
assert(Window:forall a,w2n handle+16<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x ->;lia. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
destruct(frame_existing_path_region entry z(w2n handle+16)hp (w2n(heap_next hp(n2w(2*key_words hashed n)))) kinds live _ _ Al ltac:(lia)
Blocks Above Paths Keys Exec Window) as(New & High).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists (heap_next hp(n2w(2*key_words hashed n))),out,dst,root,sec,live,kinds,hp,(n2w(2*key_words hashed n)).
split;[change(indexed_path_witness z handle (heap_next hp(n2w(2*key_words hashed n))) out dst root sec live kinds);unfold indexed_path_witness|].
2:{ split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite Ret;reflexivity|split;[exact Room|split;[exact Al|split;[exact Blocks|]]]].
apply(allocated_graph_key _ (w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice]. }
split;[exact Next|split;[rewrite HashG;exact Out|split;[rewrite KeyG;exact Index|]]].
split;[lia|split;[exact Low|split;[exact Idx|split;[exact Above|split;[exact HandZ|split;[destruct Blocks as(Fits & Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|exact(conj TreeZ(conj Valid(conj New High)))]]]]]].
Qed.
End Q0Z.

Module QTZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 Qagx Qaqc Qaoi.
Import QaXj.

Import QFf.
Import Q8g Q2y QaU QaA QaL QKr Qaz9 Qau Qao.
Import Qa83.
Import QNR Qa7O QXL QanO Qtq.
Import QHM Q0Z QPI QIU.
Definition path_returned_root {F}(s:state 64 F) h root:=exists hp out dst sec live kinds,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition path_replacement {F}(s:state 64 F) h:=exists r,has_word s(strlit "m")h /\has_word s(strlit "root")r /\path_returned_root s h r.
Lemma path_store_result {F}(s t:state 64 F) h ret:path_replacement s h ->evaluate(setter_update_tail,s)=(Some(panSem.Return ret),t) ->indexed_path_graph t h.
Proof.
intros(r & H & R & hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Valid & Paths & Keys) E.
destruct(setter_store_trace s t h r ret H R E) as(G & _ & Cells).
assert(Away:forall a,w2n h+16<=w2n a ->memory t a=memory s a).
{ intros a Lo;rewrite Cells;destruct(decide _) as[->|Ne];[lia|reflexivity]. }
destruct(frame_high_paths s t(w2n h+16)(w2n hp) kinds live setter_update_tail (Some(panSem.Return ret)) ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys E Away) as(New & High).
exists hp,out,dst,r,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[split;rewrite Cells;destruct(decide _) as[Eq|Ne];try congruence;exfalso;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia|].
split;[exact Blocks|split;[|exact(conj Valid(conj New High))]].
eapply(holds_local(trie_graph_assertion kinds live));[|exact Graph].
intros a(n & In & Edge);rewrite Cells;destruct(decide _) as[->|];[|reflexivity].
pose proof(proj1 Blocks n In) as Fit;pose proof(Above n In) as A.
destruct(structural_word_in_block (kinds n)n h ltac:(pose proof(w2n_lt hp);lia) Edge);exfalso;lia.
Qed.
End QTZ.

Module Qby3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.
Import Qbh3 Qmc QzY Qag Qhm QnO QJ QaZ Qjc Qgz Qci Qaj QcM QAm.
Import QCO QbmZ QbQ Qhi Qix Qg8 QbA Qzi QzG Qbkg Qdg.
Import QC3 QaU Qes.
Import Qau QaI Qao.
Lemma assigned_rethrow_exit {F} dst f args eid key fn cleanup(s t:state 64 F) r:
evaluate(panLang.Call(Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key fn cleanup))))f args,s)=(r,t) ->
normal_or_return r ->exists vs p ls rt val u,OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) /\r=None /\t=set_var dst val(set_locals(locals s)u).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(OPT_MMAP _ _) as[vs|] eqn:A;
[destruct(lookup_code _ _ _) as[[p [ls rt]]|] eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_)) as[[z|]u] eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
- destruct(negb _);[intros[= <- <-];contradiction|];destruct(is_valid_value _ _ _ _);[intros[= <- <-] _;eauto 12|intros[= <- <-];contradiction].
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try(intros[= <- <-];contradiction).
destruct(_ && _)%bool;[intros H G;exfalso;eapply releasing_handler_exit;eassumption|intros[= <- <-];contradiction].
Qed.
Lemma released_other_globals {F}(s t:state 64 F) args:
code s=guest_table ->evaluate(panLang.Call(Some(None,None))(strlit "scratch_release")args,s)=(None,t) ->
locals t=locals s /\memory t=memory s /\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E I) as(vs & p & ls & rt & v & u & Args & L & Run & _ & ->).
rewrite C in L;assert(L0:=L);unfold lookup_code in L;rewrite release_lookup in L;destruct(_ && _)%bool eqn:Sh in L;[|discriminate L].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types;inversion Types;subst.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;subst end.
match goal with H:snd _=shape_of ?x |- _=>destruct(shaped_one x(eq_sym H)) as[sp ->] end.
destruct(release_result _ _ _ s u _ _ L0 Run) as(Gl & Mem);split;[reflexivity|split;[exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qby3.

Module Qby4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.
Import Qbh3 QaI Qmc QzY Qag Qhm QnO QJ QaZ Qjc Qgz Qci Qaj QcM QAm.
Import QCO QbmZ QbQ Qhi Qix Qg8 QbA Qzi QzG Qbkg Qdg.
Import QC3 QaU Qes.
Theorem null_delete_descent_values {F}(s mid:state 64 F):has_word s(strlit "node")(n2w 0) ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->memory mid=memory s /\globals mid=globals s /\has_word mid(strlit "res")(n2w 0) /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros Null Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")(n2w 0)) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact Null).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval entry descent_guard) as[[[w]| |]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:Side;[|injection Run as <-;repeat split;reflexivity];destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[r|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct r;try contradiction;discriminate Run.
- rewrite(null_delete_row _ _ Node Row) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
lazymatch type of Run with context[eval ?st descent_guard]=>assert(Off:eval st descent_guard=Some(ValWord(n2w 0))) by reflexivity;rewrite Off in Run end.
injection Run as <-;repeat split;reflexivity.
Qed.
Theorem empty_delete_body {F}(s t:state 64 F) ret:
has_word s(strlit "node")(n2w 0) ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t=memory s /\globals t=globals s.
Proof.
intros Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(null_delete_descent_values s u Nd D) as(Mem & G & Res & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))(n2w 0) ret Res E) as(-> & ->);auto.
Qed.
End Qby4.

Module QbvA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.
Import Qbh3 Qmc QzY Qag Qhm QnO QJ QaZ Qjc Qgz Qci Qaj QcM QAm.
Import QCO QbmZ QbQ Qhi Qix Qg8 QbA Qzi QzG Qbkg Qdg.
Import QC3 QaU Qes.
Import Qau QaI Qao.
Import Qby3 Qby4 Qat QaA.
Theorem empty_delete_wrapper {F}(s t:state 64 F) ret:code s=guest_table ->has_word s(strlit "node")(n2w 0) ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t=memory s /\forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")(n2w 0)) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_body entry finish rv N Inner) as(-> & Mem & Gl).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")(n2w 0)) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))(n2w 0)ret Res Return) as(-> & ->).
split;[reflexivity|split;[change(memory u=memory s);rewrite Memory;exact Mem|]].
intros k Ne;change(FLOOKUP(globals u)k=FLOOKUP(globals s)k);rewrite(Globals k Ne);change(FLOOKUP(globals finish)k=FLOOKUP(globals s)k);rewrite Gl;reflexivity.
Qed.
End QbvA.

Module Qben.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QXL.
Import QbvA QajF.
Import QNR.
Import QTZ Qbsb QHM.
Lemma path_result_at_writeback {F}(s:state 64 F) h r:
has_word s(strlit "m")h ->has_word s(strlit "root")r ->path_returned_root s h r ->path_replacement s h.
Proof. intros H R Own;exists r;auto. Qed.
Lemma path_delete_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->indexed_path_graph s h ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(empty_delete_wrapper entry z v (path_code _ _ (proj1 M) _ _ Visit) N Run) as(-> & Mem & G).
destruct Own as(hp & out & dst & old & sec & live & kinds & Ptr & Hash & Key & Room & Low & Index & Above & Handle & Blocks & Graph & Valid & Paths & Keys).
destruct(frame_high_paths entry z(w2n h+16)(w2n hp) kinds live _ _ ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys Run ltac:(intros a _;rewrite Mem;reflexivity)) as(New & High).
eapply(path_result_at_writeback _ h (n2w 0));[| |change(path_returned_root z h(n2w 0))];[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H|unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
exists hp,out,dst,sec,live,kinds;rewrite Mem,(G (strlit "heap_ptr") ltac:(discriminate)),(G (strlit "mpt_hash_scratch") ltac:(discriminate)),(G (strlit "mpt_key_scratch") ltac:(discriminate)).
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Index|split;[exact Above|split;[exact(proj2 Handle)|split;[exact Blocks|split;[exact Graph|split;[left;reflexivity|exact(conj New High)]]]]]]]]]]].
Qed.
End Qben.

Module Q2J.
Import alignment.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QafH Qaja QPN QwX.
Import Qac4 Qagx Qaqc Qaoi.
Import QaXj.

Import QFf.
Import Q8g Q2y QaU QaA QaL QKr Qaz9 Qau Qao.
Import Qa83.
Import QNR Qa7O QXL QanO Qtq.
Import QHM QIU.
Import Q74 Q3i Q0Z QPI QRl.
Definition indexed_buffer {F}(s:state 64 F) h key len:=exists hp out dst root sec live kinds,
indexed_path_witness s h hp out dst root sec live kinds /\graph_key_buffer s(w2n hp)live kinds key len /\
forall a,nibble_cells key(w2n len)a ->w2n h+16<=w2n a.
Lemma encoded_index_buffer {F}(s:state 64 F) h:encoded_index_paths s h ->
exists key len,FLOOKUP(locals s)(strlit "nk")=Some(RStruct[ValWord key;ValWord len]) /\indexed_buffer s h key len.
Proof.
intros(hp & out & dst & root & sec & live & kinds & key & len & Layout & Pair & Low & Al & Blocks & Data).
exists key,len;split;[exact Pair|exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact Data|]]].
intros a(j & In & ->);destruct Data as([Zero|(Fit & _)] & _).
- subst len;change(j<0) in In;lia.
- unfold byte_align;rewrite w2n_align;change(w2n h+16<=w2n(key+n2w j)%w/8*8).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia). apply aligned_iff in Al;change(w2n key mod 8=0) in Al;lia.
Qed.
Lemma indexed_buffer_suffix {F}(s:state 64 F) h key len off:indexed_buffer s h key len ->off<=w2n len ->
indexed_buffer s h(key+n2w off)%w(n2w(w2n len-off):word64).
Proof.
intros(hp & out & dst & root & sec & live & kinds & Layout & Data & Low) B.
exists hp,out,dst,root,sec,live,kinds;split;[exact Layout|split;[exact(borrowed_graph_key_suffix s(w2n hp) live kinds key len off(w2n_lt hp)Data B)|]].
intros a(j & I & ->);apply Low;exists(off+j);split;[rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia);lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
Theorem fresh_upper_path_cells {F}(s t:state 64 F) (h base:word 64) size kind live kinds ret:
trie_blocks(w2n base)live kinds ->path_cells_above s(w2n h+16)live kinds ->
fresh_node s t base size ret ->
(path_block kind -> forall k l,memory t(base+n2w 32)%w=Word k ->memory t(base+n2w 40)%w=Word l ->
forall a,nibble_cells k(w2n l)a ->w2n h+16<=w2n a) ->
path_cells_above t(w2n h+16)(fun n=>live n \/n=base)(extended_kind kinds base kind).
Proof.
intros Blocks Above (_ & _ & _ & _ & Away) New n In Kind k l K L;unfold extended_kind in Kind;destruct(decide(n=base)) as[->|Ne];[exact(New Kind k l K L)|].
destruct In as[In|Bad];[|contradiction]. pose proof(proj1 Blocks n In) as Fit.
assert(Room:w2n n+48<=w2n base) by(destruct Kind as[E|E];rewrite E in Fit;cbn in Fit;lia).
assert(Lo:forall off,off<=40 ->outside_allocation base size(n+n2w off)%w) by(intros off B;left;rewrite frame_slot_offset by(pose proof(w2n_lt base);lia);lia).
rewrite Away in K,L by(apply Lo;lia);exact(Above n In Kind k l K L).
Qed.
End Q2J.

Module Q9i.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P QpX Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import Q3t Q74 QIU Qcjn Q3i Q7G.
Lemma publish_path_storage {F}(s t:state 64 F) p ret base size live kinds key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t base size ret ->
graph_key_buffer s(w2n base)live kinds key len ->
memory t(base+n2w 32)%w=Word key ->memory t(base+n2w 40)%w=Word len ->
path_storage t base(w2n base)live kinds.
Proof.
intros Run Fresh (Slice & Disj) P L;exists key,len;split;[exact P|split;[exact L|split;[|exact Disj]]].
destruct Slice as[Zero|Data];[left;exact Zero|right;eapply fresh_frames_backing_slice;eassumption].
Qed.


Theorem leaf_preserves_separated_paths {F}(start s t:state 64 F) base kinds live nib len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
trie_blocks(w2n base)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->separated_graph_paths s(w2n base)live kinds ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
graph_key_buffer s(w2n base)live kinds nib len ->evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let hi:=w2n(heap_next base(n2w 64)) in let more:=fun x=>live x \/x=base in let ks:=extended_kind kinds base leaf_block in
trie_blocks hi more ks /\holds(trie_graph_assertion ks more)(memory t) /\separated_graph_paths t hi more ks.
Proof.
intros M B At Hp Blocks Graph Old Ni Len Pt Vl Slice Run;cbn zeta.
destruct(fresh_leaf_graph start s t base kinds live nib len ptr size ret M B At Hp Blocks Graph Ni Len Pt Vl Run) as(New & Edges).
split;[exact New|split;[exact Edges|]].
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_leaf) M B eq_refl At) as(base' & Hp' & _ & Cap & _).
rewrite Hp in Hp';injection Hp' as <-;pose proof(path_code _ _ (proj1 M) _ _ At) as Code.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t base ret Code Hp Cap Sc Run) as Fresh.
eapply(fresh_separated_graph_paths s t _ ret base 64 leaf_block kinds live Blocks Old Run Fresh).
intros _;destruct(published_leaf_key_fields s t base nib len ptr size ret Code Hp Cap Ni Len Pt Vl Run) as(P & L).
exact(publish_path_storage s t _ ret base 64 live kinds nib len Run Fresh Slice P L).
Qed.
End Q9i.

Module Qb9E.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Theorem path_leaf_result {F}(start s t:state 64 F) h nib nlen ptr len ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
indexed_buffer s h nib nlen ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Own Ni Nl V L E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp & Ptr & _ & Lim & _).
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t hp ret (path_code _ _ (proj1 M) _ _ At) Ptr Lim Sc E) as Fresh.
destruct Own as(hp0 & out & dst & old & sec & live & kinds & Layout & Data & LowBytes).
destruct Layout as(Hp & Hash & Key & Room & Low & IndexLow & Above & Handle & Blocks & Graph & Valid & Paths & Keys).
rewrite Ptr in Hp;injection Hp as <-.
destruct(leaf_preserves_separated_paths start s t hp kinds live nib nlen ptr len ret M B At Ptr Blocks Graph Paths Ni Nl V L Data E) as(More & New & Sep).
destruct(published_leaf_key_fields s t hp nib nlen ptr len ret (path_code _ _ (proj1 M) _ _ At) Ptr Lim Ni Nl V L E) as(NF & LF).
assert(High:path_cells_above t(w2n h+16)(fun n=>live n \/n=hp)(extended_kind kinds hp leaf_block)).
{ apply(fresh_upper_path_cells s t h hp 64 leaf_block live kinds ret Blocks Keys Fresh).
intros _ k l K Len;rewrite NF in K;rewrite LF in Len;injection K as <-;injection Len as <-;exact LowBytes. }
destruct Fresh as(Ret & Size & Limit & G & Outside).
exists hp;split;[exact Ret|].
exists(heap_next hp(n2w 64)),out,dst,sec,(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block);rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[exact Key|split;[lia|split;[exact Low|split;[exact IndexLow|]]]]]].
split;[intros n [In| ->];[exact(Above n In)|exact Room]|].
split;[rewrite Outside;[exact(proj2 Handle)|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact More|split;[exact New|split;[right;right;reflexivity|exact(conj Sep High)]]].
Qed.
End Qb9E.

Module Qa85.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.
Import Q2J QTZ Qb9E Quw.
Import asm.
Definition row_buffer {F}(s:state 64 F) h:=exists key len level,has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\w2n level<=w2n len /\indexed_buffer s h key len.
Definition null_leaf_args:list(exp 64):=[Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")];Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")];Var Local(strlit "vptr");Var Local(strlit "vlen")].
Theorem assigning_path_leaf {F}(start s t:state 64 F) h dst:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args)s ->
row_buffer s h ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")null_leaf_args,s)=(None,t) ->
exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros M B Site (key & len & level & K & L & Lv & Bound & Buffer) E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Leaf & ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
unfold null_leaf_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[ptr|],(FLOOKUP(locals s)(strlit "vlen")) as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ Site),D in Look.
destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H
| H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
repeat match goal with S:One=shape_of ?val |- _=>let w:=fresh "word" in destruct(shaped_one val(eq_sym S)) as(w & ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(Sc:forall k,List.In k(List.map strlit ["nib";"nlen";"vptr";"vlen"]) ->exists w,has_word entry k w).
{ intros k [<-|[<-|[<-|[<-|[]]]]];unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:has_word entry(strlit "nib")(key+level)%w /\has_word entry(strlit "nlen")(len-level)%w)
by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr") ltac:(cbn;tauto)) as(p & Pt);destruct(Sc(strlit "vlen") ltac:(cbn;tauto)) as(l & Vl).
pose proof(indexed_buffer_suffix s h key len(w2n level)Buffer Bound) as Suffix;rewrite n2w_w2n in Suffix.
rewrite <-(word_sub_w2n len level) in Suffix by(apply WORD_LS;exact Bound);rewrite n2w_w2n in Suffix.
destruct(path_leaf_result start entry z h (key+level)%w (len-level)%w p l v M B At Suffix (proj1 Ni) (proj2 Ni) Pt Vl Leaf) as(r & -> & Ready).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Ready].
Qed.
End Qa85.

Module Qa5f.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Qa85 Q2J QHM QTZ.
Lemma row_buffer_assign {F}(s:state 64 F) h name v:
name<>strlit "key" ->name<>strlit "klen" ->name<>strlit "level" ->row_buffer s h ->row_buffer(set_var name v s)h.
Proof.
intros A B C(k & l & lv & K & L & V & Le & Key);exists k,l,lv;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence;auto 6.
Qed.
Lemma returned_path_frame {F}(s t:state 64 F) h r p res:
path_returned_root s h r ->evaluate(p,s)=(res,t) ->memory t=memory s ->globals t=globals s ->path_returned_root t h r.
Proof.
intros(hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & H & Blocks & Graph & Ch & Paths & Keys) Run Mem G.
destruct(frame_high_paths s t(w2n h+16)(w2n hp)kinds live p res ltac:(pose proof(w2n_lt hp);lia) Blocks Above Paths Keys Run ltac:(intros;rewrite Mem;reflexivity)) as(New & High).
exists hp,out,dst,sec,live,kinds;rewrite G,Mem;exact(conj Ptr(conj Hash(conj Key(conj Room(conj Low(conj Idx(conj Above(conj H(conj Blocks(conj Graph(conj Ch(conj New High)))))))))))).
Qed.
Definition path_null_row_result {F}(t:state 64 F) h:=exists r,has_word t(strlit "result")r /\path_returned_root t h r /\inactive(strlit "go")t.
Lemma path_null_relink {F}(s t:state 64 F) h r:code s=guest_table ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "r")r ->
path_returned_root s h r ->inactive(strlit "go")s ->evaluate(insert_tail,s)=(None,t) ->path_null_row_result t h.
Proof.
intros C Slot R Ready Z E;rewrite insertion_tail_shape in E;destruct(seq_done _ _ _ _ E) as(u & Write & Rotate).
unfold write_parent_link in Write;pose proof(branch_guard s _ (n2w 0)(n2w 0) Slot) as G.
rewrite(take_true _ _ _ _ G) in Write;rewrite(assign_from_word _ _ _ _ _ R Write) in Rotate.
lazymatch type of Rotate with evaluate(_,?entry)=_=>set(en:=entry) in * end.
pose proof(read_only_sound no_reads (@no_reads_sound F) rotate_cursor eq_refl en t None C Rotate) as Obs.
exists r;split;[unfold has_word;rewrite(framed_sound (strlit "result") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(returned_path_frame en t h r rotate_cursor None Ready Rotate (f_equal fst Obs) (f_equal snd Obs))|].
unfold inactive,has_word;rewrite(framed_sound (strlit "go") rotate_cursor eq_refl _ _ _ Rotate I);unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z.
Qed.
Definition path_null_row_step {F}(start:state 64 F) h p:=forall s t,reached QG.entry_call start p s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->row_buffer s h ->
evaluate(p,s)=(None,t) ->path_null_row_result t h.
Lemma path_null_row_decl {F}(start:state 64 F) h k sh e p:
k<>strlit "node" ->k<>strlit "slot" ->k<>strlit "go" ->k<>strlit "result" ->k<>strlit "key" ->k<>strlit "klen" ->k<>strlit "level" ->
path_null_row_step start h p ->path_null_row_step start h(Dec k sh e p).
Proof.
intros N S G R K L V Next s t At Node Slot Own E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & z & _ & Site & Run & ->).
destruct(Next _ _ Site ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)
ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence) (row_buffer_assign _ _ _ v K L V Own) Run) as(r & Res & Ready & Off).
exists r;split;[now apply leave_word|split;[exact Ready|apply leave_word;assumption]].
Qed.
Theorem path_null_indexed_row {F}(start:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->path_null_row_step start h insert_row.
Proof.
intros M B;unfold insert_row,outer_step;cbn [first_loop function_body guestFn__mpt_insert_node body].
do 4 (apply path_null_row_decl;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|]).
intros s t Site Node Slot Own E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);
destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")(n2w 0)) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
pose proof(branch_guard en _ (n2w 0)(n2w 0) Nd) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ ChoSite(branch_run _ _ _ en _ Test)) as Leaf.
assert(Ref:row_buffer en h) by(eapply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
destruct(assigning_path_leaf start en last h (strlit "r") M B Leaf Ref Choice) as(r & R & Ready).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
apply(path_null_relink last t h r);[rewrite Code;exact(path_code _ _ (proj1 M) _ _ Leaf)| |exact R|exact Ready| |exact Tail].
- unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "slot") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Slot.
- unfold inactive,has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "go") p eq_refl _ _ _ Choice I) end;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa5f.

Module QbVS.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QaPE QcM QuK QaU Qes.
Import QNR.
Import Qa85 Qa5f QTZ.
Lemma one_path_insertion_row {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
row_buffer s h ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Own E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(path_null_indexed_row start h M B (dec_clock s) u Site Nd Slot Own Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem path_empty_insertion {F}(start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")(n2w 0) ->row_buffer s h ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Nd Own Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Buf:row_buffer entry h) by(unfold entry;apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|];apply row_buffer_assign;[discriminate|discriminate|discriminate|exact Own]).
destruct(one_path_insertion_row start entry u h M B Site N ltac:(reflexivity) ltac:(reflexivity) Buf Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End QbVS.

Module QbPY.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QXL.
Import QajF QNR.
Import Qben QTZ Q2J Q0Z Qa85 QbVS.
Lemma path_insert_empty_update {F}(start s t:state 64 F) h:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->encoded_index_paths s h ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & Buffer).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")(n2w 0)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Key:row_buffer entry h).
{ exists key,len,(n2w 0);unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[apply N.le_0_l|exact Buffer]]]]. }
destruct(path_empty_insertion start entry z h v M B Visit N Key Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QbPY.

Module QaN3.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QXL.
Import QajF.

Import QNR.
Import QTZ Q0Z Qben QbPY.


Lemma empty_path_arm {F}(start s t:state 64 F) h:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start setter_update_arm s ->has_word s(strlit "m")h ->has_word s(strlit "root")(n2w 0) ->
encoded_index_paths s h ->evaluate(setter_update_arm,s)=(None,t) ->path_replacement t h.
Proof.
intros M B Site Handle Root Forest E.
let g:=eval hnf in setter_update_arm in lazymatch g with If ?guard _ _=>change(evaluate(If guard setter_delete insert_set_call,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?g]=>set(guard:=g) in * end.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate E.
assert(Parent:reached QG.entry_call start(If guard setter_delete insert_set_call)s) by(exact Site).
pose proof(reached_child _ _ _ _ _ _ Parent(branch_run guard setter_delete insert_set_call s w G)) as At.
destruct(negb _) eqn:Side.
- exact(path_delete_empty_update start s t h M B At Handle Root (encoded_index_paths_valid s h Forest) E).
- exact(path_insert_empty_update start s t h M B At Handle Root Forest E).
Qed.
End QaN3.

Module QbGD.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qat.
Import QaRq QoD.
Import QvL Qyl.
Import QDx Qmc QaB QbQ Qag.
Definition delete_leaf_arm:=match kind_dispatch with If _ p _=>p|_=>panLang.Skip end.
Lemma normal_optional {F} g p(s t:state 64 F):evaluate(If g p panLang.Skip,s)=(None,t) ->evaluate(p,s)=(None,t) \/t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g) as[[[w]| |]|];try discriminate;destruct(negb _);[auto|rewrite(evaluate_eqn panLang.Skip);intros[= <-];auto].
Qed.
Lemma leaf_delete_value {F}(s t:state 64 F) node:
code s=guest_table ->has_word s(strlit "node")node ->evaluate(delete_leaf_arm,s)=(None,t) ->
has_word t(strlit "res")node \/has_word t(strlit "res")(n2w 0).
Proof.
intros C N E;destruct(seq_done _ _ _ _ E) as(mid & A & B).
rewrite(assign_from_word _ _ _ _ _ N A) in B.
apply normal_optional in B as[Cmp| ->];[|left;reflexivity].
destruct(normal_bind _ _ _ _ _ _ _ Cmp) as(vs & pc & ls & rt & v & z & u & Args & Look & Compare & Choice & ->).
apply normal_optional in Choice as[Zero| ->].
- destruct(assignment_state _ _ _ _ Zero) as(w & [= <-] & ->);right;apply leave_word;[discriminate|reflexivity].
- left;apply leave_word;[discriminate|];unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QbGD.

Module QbGE.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qat Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QaC.
Theorem store_graph_child {F}(s t:state 64 F) limit kinds live parent cell child a rhs:
trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->w2n parent<w2n cell ->w2n cell<w2n parent+trie_block_bytes(kinds parent) ->
live_child live child ->eval s a=Some(ValWord cell) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros(Fit & Apart) Graph Parent Lo Hi Child A R E.
destruct(stored_word s t a rhs cell child A R E) as(_ & New & Other).
assert(Keep:forall x,live_child live(theWord(memory s x)) ->live_child live(theWord(memory t x))).
{ intros x Old;destruct(decide(x=cell)) as[->|Ne];[rewrite New;exact Child|rewrite Other by exact Ne;exact Old]. }
intros n In;destruct(Graph n In) as(Tag & Edges);split.
- rewrite Other;[exact Tag|];intro Eq;subst cell;destruct(decide(parent=n)) as[->|Ne];[lia|].
destruct(Apart parent n Parent In Ne) as[Before|After];[lia|].
destruct(kinds n);cbn [trie_block_bytes] in After;lia.
- destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Keep,Edges|intros i Lt;unfold slot_at;apply Keep;exact(Edges i Lt)].
Qed.
Theorem store_branch_child_graph {F}(s t:state 64 F) limit kinds live parent i child a rhs:
limit<=dimword 64 ->trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->kinds parent=branch_block ->i<16 ->live_child live child ->
eval s a=Some(ValWord (QpX.slot_address parent i)) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K I16 C A R E;pose proof(proj1 Blocks parent P) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
eapply(store_graph_child s t limit kinds live parent (QpX.slot_address parent i) child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];
unfold QpX.slot_address;rewrite frame_slot_offset by lia;try rewrite K;cbn [trie_block_bytes];lia.
Qed.
Theorem store_extension_child_graph {F}(s t:state 64 F) limit kinds live parent child a rhs:
limit<=dimword 64 ->trie_blocks limit live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
live parent ->kinds parent=extension_block ->live_child live child ->
eval s a=Some(ValWord (parent+n2w 48)%w) ->eval s rhs=Some(ValWord child) ->
evaluate(panLang.Store a rhs,s)=(None,t) ->holds(trie_graph_assertion kinds live)(memory t).
Proof.
intros Limit Blocks Graph P K C A R E;pose proof(proj1 Blocks parent P) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
eapply(store_graph_child s t limit kinds live parent (parent+n2w 48)%w child a rhs Blocks Graph P);[| |exact C|exact A|exact R|exact E];
rewrite frame_slot_offset by lia;try rewrite K;cbn [trie_block_bytes];lia.
Qed.
End QbGE.

Module Q9D.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Import QhM Qes QaA QIU QaM QpX.
Import QHM QaC QbGE.
Lemma stored_height_frame {F}(s t:state 64 F) low live kinds writes:
writes_within writes(memory s)(memory t) ->
(forall n,live n ->path_block(kinds n) -> ~writes(n+n2w 32)%w /\ ~writes(n+n2w 40)%w) ->
path_cells_above s low live kinds ->path_cells_above t low live kinds.
Proof. intros W Header Above n In Kind k l K L;destruct(Header n In Kind) as(A & B).
rewrite(W _ A) in K;rewrite(W _ B) in L;exact(Above n In Kind k l K L). Qed.
End Q9D.

Module QFR.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Definition split_path_pool {F}(s:state 64 F)(h hp:word 64) live kinds:=exists out dst sec,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\
(forall n,live n ->w2n h+16<=w2n n) /\memory s(h+n2w 8)%w=Word sec /\trie_blocks(w2n hp)live kinds /\
holds(trie_graph_assertion kinds live)(memory s) /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Definition split_buffer {F}(s:state 64 F)(h hp:word 64) live kinds key len:=
graph_key_buffer s(w2n hp)live kinds key len /\forall a,nibble_cells key(w2n len)a ->w2n h+16<=w2n a.
Lemma pool_returned_root {F}(s:state 64 F) h root:
path_returned_root s h root <-> exists hp live kinds,split_path_pool s h hp live kinds /\live_child live root.
Proof.
split.
- intros(hp & out & dst & sec & live & kinds & P & O & D & R & L & I & A & S & B & G & Ch & K & H).
exists hp,live,kinds;split;[exists out,dst,sec;repeat first[assumption|split]|exact Ch].
- intros(hp & live & kinds & (out & dst & sec & P & O & D & R & L & I & A & S & B & G & K & H) & Ch).
exists hp,out,dst,sec,live,kinds;repeat first[assumption|split].
Qed.
Lemma fresh_split_buffer {F}(s t:state 64 F) p ret h hp size live kinds kind key len:
evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t hp size ret ->split_buffer s h hp live kinds key len ->
split_buffer t h(heap_next hp(n2w size))(fun x=>live x \/x=hp)(extended_kind kinds hp kind)key len.
Proof.
intros Run Fresh ((Data & Away) & Low);split;[split;[|apply prefix_disjoint_fresh;[destruct Data as[->|(Fit & _)];auto|exact Away]]|exact Low].
destruct Data as[Zero|Slice];[left;exact Zero|right].
destruct(fresh_frames_backing_slice s t p ret hp size key len Run Fresh Slice) as(Fit & Bytes).
split;[pose proof(proj1(proj2 Fresh));lia|exact Bytes].
Qed.
Lemma fresh_split_pool {F}(s t:state 64 F) p ret h hp kind live kinds:
let size:=trie_block_bytes kind in let next:=heap_next hp(n2w size) in let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp kind in
split_path_pool s h hp live kinds ->evaluate(p,s)=(Some(panSem.Return ret),t) ->fresh_node s t hp size ret ->
trie_blocks(w2n next)more ks ->holds(trie_graph_assertion ks more)(memory t) ->
(path_block kind ->path_storage t hp(w2n hp)live kinds) ->
(path_block kind ->forall k l,memory t(hp+n2w 32)%w=Word k ->memory t(hp+n2w 40)%w=Word l ->forall a,nibble_cells k(w2n l)a ->w2n h+16<=w2n a) ->
split_path_pool t h next more ks.
Proof.
cbn zeta;intros(out & dst & sec & P & O & D & R & L & I & A & Sec & Blocks & Graph & Paths & Keys) Run Fresh New Edges NewData NewHeight.
pose proof(fresh_separated_graph_paths s t p ret hp _ kind kinds live Blocks Paths Run Fresh NewData) as All.
pose proof(fresh_upper_path_cells s t h hp _ kind live kinds ret Blocks Keys Fresh NewHeight) as High.
destruct Fresh as(_ & Size & _ & G & Outside);exists out,dst,sec;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact O|split;[exact D|split;[lia|split;[exact L|split;[exact I|]]]]]].
split;[intros n [In| ->];[exact(A n In)|exact R]|].
split;[rewrite Outside;[exact Sec|left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]|exact(conj New(conj Edges(conj All High)))].
Qed.
End QFR.

Module QaTs.
Import alignment.
Import QZ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import QNR.

Import QaUx.
Import QaZ7 QaYO Quw Qaj.
Import asm.
Import Qa3P QsQ QKA Qdk Qv0 QR0.
Import Qa7P Qcy.
Import Qa7Q Qa0 Qbq QVh.
Import Qbvz.
Import Qbem.
Import Qib Qbsa.
Import Qby1 Qzg.
Import QRl QaG QaRl.
Import Q6b Qby2.
Import Qtq Q6s.
Import QPI QanO.
Import QhM Qes QaA QIU QaM QpX.
Import QHM QaC QbGE.
Import Q9D.
Definition node_changed (n:word 64)(offsets:list N)(a:word 64):=exists off,List.In off offsets /\a=(n+n2w off)%w.
Theorem frame_live_node_writes {F}(s t:state 64 F) limit low kinds live n offsets p res:
limit<=dimword 64 ->trie_blocks limit live kinds ->live n ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds n) /\(path_block(kinds n) ->off<>32 /\off<>40)) ->
separated_graph_paths s limit live kinds ->path_cells_above s low live kinds ->
evaluate(p,s)=(res,t) ->writes_within(node_changed n offsets)(memory s)(memory t) ->
separated_graph_paths t limit live kinds /\path_cells_above t low live kinds.
Proof.
intros Lim Blocks In Offset Paths High Run W.
assert(Cells:forall a,node_changed n offsets a ->live_node_cell live kinds a).
{ intros a(off & Ch & ->);destruct(Offset off Ch) as(Size & Safe);exact(proj1(node_offset_frame live kinds limit n off Lim Blocks In Size Safe)). }
assert(Header:forall x,live x ->path_block(kinds x) -> ~node_changed n offsets(x+n2w 32)%w /\ ~node_changed n offsets(x+n2w 40)%w).
{ intros x L K;split;intros(off & I & Eq);destruct(Offset off I) as(Size & Safe);
destruct(proj2(node_offset_frame live kinds limit n off Lim Blocks In Size Safe)x L K);contradiction. }
exact(conj(separate_paths_frame s t limit live kinds p res _ Run W Cells Header Paths)(stored_height_frame s t low live kinds _ W Header High)).
Qed.
End QaTs.

Module QaYP.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import QvL Qyl.
Import QTZ QaTs QPI QaG.
Theorem invalidate_path_result {F}(s t:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->path_returned_root t h node /\memory t node=memory s node /\locals t=locals s.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & [Z|In] & Paths & High) Nz N E;[contradiction|].
destruct(invalidate_call_words s t node C N E) as(G & Store).
destruct(invalidate_footprint s t node C N E) as(Loc & Away).
pose proof(proj1 Blocks node In) as Fit;pose proof(w2n_lt hp) as Limit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq) as V;rewrite frame_slot_offset in V by lia;
destruct(decide(n=node)) as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ assert(Child:forall a,live_child live(theWord(memory s a)) ->live_child live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln) as(T & Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off [8;16;24] ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:writes_within(node_changed node [8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node [8;16;24] invalidate_site None ltac:(lia) Blocks In Offs Paths High E W) as(New & After).
split;[|exact(conj(Tag node In)Loc)].
exists hp,out,dst,sec,live,kinds;rewrite G;split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Away;[exact Secure| | |];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Above node In);lia.
Qed.
End QaYP.

Module QbGF.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Q4H QDx Qmd QvL.
Import QbGD Qhi QaM.
Import QFR Qa5f QaYP QTZ.
Lemma stored_delete_arm {F}(s t:state 64 F) h node:
code s=guest_table ->has_word s(strlit "node")node ->path_returned_root s h node ->evaluate(delete_leaf_arm,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r.
Proof.
intros C N Own E;pose proof(read_only_sound erase_read_env (@erase_reads_sound F) delete_leaf_arm eq_refl s t None C E) as Obs.
pose proof(returned_path_frame s t h node delete_leaf_arm None Own E (f_equal fst Obs)(f_equal snd Obs)) as Ready.
destruct(leaf_delete_value s t node C N E) as[R|R].
- exists node;auto.
- exists(n2w 0);split;[exact R|apply pool_returned_root in Ready as(hp & live & ks & Pool & _);apply pool_returned_root;exists hp,live,ks;split;[exact Pool|left;reflexivity]].
Qed.
Theorem stored_leaf_delete_row {F}(s t:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
has_word s(strlit "node")node ->has_word s(strlit "top")(n2w 0) ->evaluate(erase_step,s)=(None,t) ->
exists r,has_word t(strlit "res")r /\path_returned_root t h r /\has_word t(strlit "go")(n2w 0) /\has_word t(strlit "top")(n2w 0).
Proof.
intros C Own Nz Tag N Top E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Choice).
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Ne:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
pose proof(branch_guard entry _ node (n2w 0) Ne) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in Choice.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) Choice) as(val & z & Read & _ & Run & ->).
assert(Cell:memory entry(node+n2w 0)%w=Word(n2w 1)) by(rewrite(proj1 WORD_ADD_0);change(memory s node=Word(n2w 1));rewrite <-Tag;destruct(memory s node);reflexivity).
pose proof(node_field_value entry node 0 (n2w 1) val Ne Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
destruct(seq_done _ _ _ _ Rest) as(u & W & Arm).
assert(Nn:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ne).
destruct(invalidate_path_result en u h node C Own Nz Nn W) as(Post & Mem & Loc).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Nn).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Arm.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct(stored_delete_arm u z h node Cu Nu Post Arm) as(r & R & Ready).
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Ready|split]].
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "go") delete_leaf_arm eq_refl _ _ _ Arm I),Loc;reflexivity.
- apply leave_word;[discriminate|]. unfold has_word;rewrite(framed_sound (strlit "top") delete_leaf_arm eq_refl _ _ _ Arm I),Loc.
unfold en,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top.
Qed.
End QbGF.

Module Qaat.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Theorem split_allocated_branch {F}(start s t:state 64 F) h hp live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_branch)s ->
split_path_pool s h hp live kinds ->evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp branch_block in let next:=heap_next hp(n2w 176) in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len.
Proof.
intros M B Site Pool Run;cbn zeta.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl Site) as(base & Ptr & _ & Cap & Al);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(branch_fresh s t hp ret(path_code _ _ (proj1 M) _ _ Site) Hp Cap Al Run) as Fresh.
destruct(branch_constructor_graph start s t hp kinds live ret M B Site Hp Blocks Graph Run) as(New & Post).
split;[exact(proj1 Fresh)|split;[|intros; eapply fresh_split_buffer;eassumption]].
apply(fresh_split_pool s t _ ret h hp branch_block live kinds Pool Run Fresh New Post);intros[Bad|Bad];discriminate.
Qed.
Theorem split_allocated_leaf {F}(start s t:state 64 F) h hp live kinds key len ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_leaf)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds key len ->
has_word s(strlit "nib")key ->has_word s(strlit "nlen")len ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
let more:=fun x=>live x \/x=hp in let ks:=extended_kind kinds hp leaf_block in let next:=heap_next hp(n2w 64) in
ret=ValWord hp /\split_path_pool t h next more ks /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Pt Sz Run;cbn zeta.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl Site) as(base & Ptr & _ & Cap & Al);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(leaf_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(fresh_leaf_graph start s t hp kinds live key len ptr size ret M B Site Hp Blocks Graph Ni Ln Pt Sz Run) as(New & Post).
destruct(published_leaf_key_fields s t hp key len ptr size ret C Hp Cap Ni Ln Pt Sz Run) as(K & L).
split;[exact(proj1 Fresh)|split;[|intros; eapply fresh_split_buffer;eassumption]].
apply(fresh_split_pool s t _ ret h hp leaf_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 64 live kinds key len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
End Qaat.

Module QaaJ.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import QaTs QaC QpX QbGE.
Theorem pool_node_change {F}(s t:state 64 F) h hp live kinds node offsets p:
split_path_pool s h hp live kinds ->live node ->
(forall off,List.In off offsets ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)) ->
evaluate(p,s)=(None,t) ->globals t=globals s ->holds(trie_graph_assertion kinds live)(memory t) ->
writes_within(node_changed node offsets)(memory s)(memory t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros(out & dst & sec & P & O & D & Room & Low & Idx & Above & Sec & Blocks & Graph & Paths & Keys) In Off Run G Post W.
pose proof(w2n_lt hp) as Lim.
assert(InNode:forall a,node_changed node offsets a ->live_node_cell live kinds a).
{ intros a(i & I & ->);destruct(Off i I) as(Size & Safe);exact(proj1(node_offset_frame live kinds (w2n hp) node i ltac:(lia) Blocks In Size Safe)). }
split.
- destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live node offsets p None ltac:(lia) Blocks In Off Paths Keys Run W) as(New & High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch) as(x & Ix & Le & _);specialize(Above x Ix);rewrite frame_slot_offset in Le by lia;lia].
- intros k l ((Slice & Disj) & Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(frame_key_slice s t p None k l(w2n hp)(node_changed node offsets) Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
Theorem pool_branch_attachment {F}(s t:state 64 F) h hp live kinds br i child a rhs:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->i<16 ->live_child live child ->
eval s a=Some(ValWord(QpX.slot_address br i)) ->eval s rhs=Some(ValWord child) ->evaluate(panLang.Store a rhs,s)=(None,t) ->
split_path_pool t h hp live kinds /\forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros Pool In K I C A R E;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(store_keeps_bindings _ _ _ _ E) as(_ & G);pose proof(w2n_lt hp) as Cap.
pose proof(store_branch_child_graph s t(w2n hp) kinds live br i child a rhs ltac:(lia) Blocks Graph In K I C A R E) as Post.
apply(pool_node_change s t h hp live kinds br [32+i*8] (panLang.Store a rhs) Pool In);[|exact E|exact G|exact Post|].
- intros off [<-|[]];rewrite K;split;[change(32+i*8+8<=176);lia|intros[B|B];discriminate].
- destruct(stored_word s t a rhs _ _ A R E) as(_ & _ & Away);intros addr Outside;apply Away;intro Eq;apply Outside;exists(32+i*8);split;[left;reflexivity|exact Eq].
Qed.
End QaaJ.

Module Qacd.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Definition split_attachment_post {F}(s t:state 64 F) h hp live kinds br:=exists next more ks,
split_path_pool t h next more ks /\more br /\ks br=branch_block /\locals t=locals s /\
(forall n,live n ->more n /\ks n=kinds n) /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h next more ks k l.
Theorem split_terminal_post {F}(s t:state 64 F) h hp live kinds br v vl ptr size:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->has_word s v ptr ->has_word s vl size ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros Pool In Kind Br V L Run;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(seq_done _ _ _ _ Run) as(u & A & B).
destruct(terminal_value_frame s u t(w2n hp) kinds live br (strlit "br")v vl ptr size ltac:(pose proof(w2n_lt hp);lia) Blocks In Kind Graph Br V L A B) as(Post & G & Loc & Away).
assert(W:QaG.writes_within(QaTs.node_changed br [160;168])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 160|exists 168];split;try exact Eq;cbn;tauto. }
assert(Off:forall off,List.In off [160;168] ->off+8<=trie_block_bytes(kinds br) /\(path_block(kinds br)->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite Kind;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
destruct(pool_node_change s t h hp live kinds br [160;168] _ Pool In Off Run G Post W) as(End & Keep).
exists hp,live,kinds;split;[exact End|split;[exact In|split;[exact Kind|split;[exact Loc|split;[auto|exact Keep]]]]].
Qed.
Lemma split_buffer_tail {F}(s:state 64 F) h hp live kinds key len:len<>n2w 0 ->
split_buffer s h hp live kinds key len ->
split_buffer s h hp live kinds(key+n2w 1)%w(len-n2w 1)%w.
Proof.
intros Nz(Data & Low).
assert(L:1<=w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|Ne];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
assert(E:w2n(len-n2w 1)%w=w2n len-1) by(rewrite word_sub_w2n by(apply WORD_LS;exact L);reflexivity).
split;[pose proof(borrowed_graph_key_suffix s(w2n hp)live kinds key len 1(w2n_lt hp)Data L) as T;rewrite <-E,n2w_w2n in T;exact T|].
intros a(i & I & ->);apply Low;exists(1+i);split;[rewrite E in I;lia|f_equal;rewrite <-word_add_n2w;word_ring].
Qed.
End Qacd.

Module Qadn.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Theorem split_attached_paths {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_attach lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->len<>n2w 0 ->split_buffer s h hp live kinds key len ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Nz Buf Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & ret & z & u & Args & Look & Enter & Alloc & _ & Site & Write & ->).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(A:has_word en(strlit "nib")(key+n2w 1)%w /\has_word en(strlit "nlen")(len-n2w 1)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;f_equal;try word_ring. }
destruct A as(Ni & Ln & Pt & Sz).
destruct(split_allocated_leaf start en z h hp live kinds _ _ ptr size ret M B Enter Pool (split_buffer_tail s h hp live kinds key len Nz Buf) Ni Ln Pt Sz Alloc) as(-> & New & Keep).
lazymatch type of Write with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Keys:has_word after lf hp /\has_word after(strlit "br")br /\has_word after k key).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as(Leaf & N & Key).
destruct(Keep key len Buf) as ((Alt & _) & _);destruct Alt as [Bad|(Fit & Bytes)];[contradiction|].
assert(Pos:0<w2n len) by(destruct(N.eq_dec(w2n len)0) as[Z|];[exfalso;apply Nz;rewrite <-(n2w_w2n len),Z;reflexivity|lia]).
specialize(Bytes 0 Pos);rewrite(proj1 WORD_ADD_0) in Bytes.
destruct(small_nibble_index after key Bytes) as(i & I & Byte).
pose proof(split_slot_address after _ _ br key i N Key Byte) as Addr.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (FitOld & _) & _).
assert(Old:forall n,live n ->extended_kind kinds hp leaf_block n=kinds n).
{ intros n H;unfold extended_kind;destruct(decide _) as[->|];[|reflexivity];specialize(FitOld _ H);destruct(kinds hp);cbn in FitOld;lia. }
destruct(pool_branch_attachment after u h (heap_next hp(n2w 64))(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) br i hp _ (Var Local lf) New (or_introl In) (eq_trans (Old br In) Kind) I (or_intror(or_intror eq_refl)) Addr Leaf Write) as(Post & Frame).
exists (heap_next hp(n2w 64)),(fun x=>live x \/x=hp),(extended_kind kinds hp leaf_block).
split;[exact Post|split;[left;exact In|split;[rewrite Old by exact In;exact Kind|split]]].
- destruct(store_keeps_bindings _ _ _ _ Write) as(Loc & _);unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold after;cbn [set_var set_locals locals];apply restore_single.
- split;[intros n H;split;[left|apply Old];exact H|intros k' l' Buffer;exact(Frame k' l'(Keep k' l' Buffer))].
Qed.
Theorem split_step_paths {F}(start s t:state 64 F) h hp live kinds br lf k l v vl key len ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
has_word s k key ->has_word s l len ->has_word s v ptr ->has_word s vl size ->
lf<>strlit "br" ->lf<>k ->split_buffer s h hp live kinds key len ->
evaluate(split_step lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B At Pool In Kind Br K L V VL FB FK Buf Run.
pose proof(branch_guard s l len (n2w 0) L) as G;unfold split_step in At,Run.
destruct(bool_decide(len=n2w 0)) eqn:Z.
- rewrite(take_true _ _ _ _ G) in Run;exact(split_terminal_post s t h hp live kinds br v vl ptr size Pool In Kind Br V VL Run).
- rewrite(take_false _ _ _ _ G) in Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G)) as Side.
eapply(split_attached_paths start s t h hp live kinds br lf k l v vl key len ptr size);try eassumption.
intro E;assert(T:bool_decide(len=n2w 0)=true) by(apply bool_decide_spec;exact E);congruence.
Qed.
End Qadn.

Module Qafa.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Definition split_local_input {F}(s:state 64 F) h hp live kinds k l v vl:=exists key len ptr size,
has_word s k key /\has_word s l len /\has_word s v ptr /\has_word s vl size /\split_buffer s h hp live kinds key len.
Lemma split_named_step {F}(start s t:state 64 F) h hp live kinds br lf k l v vl:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(split_step lf k l v vl)s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->has_word s(strlit "br")br ->
lf<>strlit "br" ->lf<>k ->split_local_input s h hp live kinds k l v vl ->
evaluate(split_step lf k l v vl,s)=(None,t) ->split_attachment_post s t h hp live kinds br.
Proof.
intros M B Site P In Kind Br FB FK (key & len & ptr & size & K & L & V & VL & Buf) Run.
exact(split_step_paths start s t h hp live kinds br lf k l v vl key len ptr size M B Site P In Kind Br K L V VL FB FK Buf Run).
Qed.
Lemma transport_split_input {F}(s t:state 64 F) h hp live kinds next more ks k l v vl:
split_local_input s h hp live kinds k l v vl ->
(forall name w,List.In name [k;l;v;vl] ->has_word s name w ->has_word t name w) ->
(forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len) ->
split_local_input t h next more ks k l v vl.
Proof.
intros(key & len & ptr & size & K & L & V & VL & Buf) Loc Keep;exists key,len,ptr,size.
split;[apply Loc;[cbn;auto|exact K]|split;[apply Loc;[cbn;auto|exact L]|split;[apply Loc;[cbn;auto|exact V]|split;[apply Loc;[cbn;auto|exact VL]|apply Keep,Buf]]]].
Qed.
Theorem two_leaf_stored_paths {F}(start s t:state 64 F) h hp live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start split_body s ->
split_path_pool s h hp live kinds ->
split_local_input s h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1") ->
split_local_input s h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2") ->
evaluate(split_body,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\exists next more ks,split_path_pool t h next more ks /\more hp /\ks hp=branch_block /\
(forall n,live n ->more n /\ks n=kinds n) /\forall key len,split_buffer s h hp live kinds key len ->split_buffer t h next more ks key len.
Proof.
intros M B At Pool First Second Run.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Alloc & _ & Site & Tail & ->).
assert(D:FLOOKUP guest_table(strlit "node_new_branch")=Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "node_new_branch")vs=Some(pc,(ls,rt))) in Look.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(split_allocated_branch start en z h hp live kinds val M B Enter Pool Alloc) as(-> & New & Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Loc:forall name w,name<>strlit "br" ->has_word s name w ->has_word entry name w).
{ intros name w Ne W;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Br:has_word entry(strlit "br")hp) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(one:=split_step (strlit "lf1")(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
set(two:=split_step (strlit "lf2")(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
change(evaluate(Seq one(Seq two(panLang.Return(Var Local(strlit "br")))),entry)=(Some(panSem.Return ret),u)) in Tail.
change(reached QG.entry_call start(Seq one(Seq two(panLang.Return(Var Local(strlit "br"))))) entry) in Site.
destruct(returning_sequence one _ entry u ret eq_refl Tail) as(x & A & T1).
destruct(returning_sequence two _ x u ret eq_refl T1) as(y & B2 & End).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _)) as At1.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A)) as Rest.
pose proof(reached_child _ _ _ _ _ _ Rest(seq_left_run _ _ _)) as At2.
set(h0:=heap_next hp(n2w 176));set(live0:=fun n=>live n \/n=hp);set(ks0:=extended_kind kinds hp branch_block).
assert(R:live0 hp) by(right;reflexivity).
assert(T:ks0 hp=branch_block) by(unfold ks0,extended_kind;destruct(decide _);congruence).
assert(F1:split_local_input entry h h0 live0 ks0(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ eapply transport_split_input;[exact First| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
assert(F2:split_local_input entry h h0 live0 ks0(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact Second| |exact Keep];intros name w [<-|[<-|[<-|[<-|[]]]]];apply Loc;discriminate. }
destruct(split_named_step start entry x h h0 live0 ks0 hp _ _ _ _ _ M B At1 New R T Br ltac:(discriminate) ltac:(discriminate) F1 A) as(h1 & live1 & ks1 & P1 & R1 & T1' & L1 & Old1 & Keep1).
assert(Bx:has_word x(strlit "br")hp) by(unfold has_word;rewrite L1;exact Br).
assert(X2:split_local_input x h h1 live1 ks1(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ eapply transport_split_input;[exact F2| |exact Keep1];intros name w _ W;unfold has_word;rewrite L1;exact W. }
destruct(split_named_step start x y h h1 live1 ks1 hp _ _ _ _ _ M B At2 P1 R1 T1' Bx ltac:(discriminate) ltac:(discriminate) X2 B2) as(h2 & live2 & ks2 & P2 & R2 & T2 & L2 & Old2 & Keep2).
assert(By:has_word y(strlit "br")hp) by(unfold has_word;rewrite L2;exact Bx).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite By in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate].
split;[reflexivity|exists h2,live2,ks2;split;[exact P2|split;[exact R2|split;[exact T2|split]]]].
- intros n H;destruct(Old1 n(or_introl H)) as(I & K);destruct(Old2 n I) as(J & L);split;[exact J|rewrite L,K].
unfold ks0,extended_kind;destruct(decide _) as[->|];[|reflexivity].
destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & (Fit & _) & _);specialize(Fit _ H);destruct(kinds hp);cbn in Fit;lia.
- intros key len Buf;exact(Keep2 key len (Keep1 key len (Keep key len Buf))).
Qed.
End Qafa.

Module Qafp.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Q9T QaRl QaBp QaNa Qes.
Theorem split_extension_paths {F}(start s t:state 64 F) h hp live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn_node_new_ext)s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->live_child live child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\path_returned_root t h hp.
Proof.
intros M B Site Pool (Data & Low) Ni Ln Ch Valid Run.
pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(node_alloc_site_heap start s(function_body guestFn_node_new_ext) M B eq_refl Site) as(base & Ptr & _ & Cap & _);rewrite Hp in Ptr;injection Ptr as <-.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(extension_fresh s t hp ret C Hp Cap Sc Run) as Fresh.
destruct(extension_constructor_graph start s t hp kinds live nib len child ret M B Site Hp Blocks Graph Ni Ln Ch Valid Run) as(New & Post).
destruct(new_extension_fields s t nib len child ret C Ni Ln Ch Run) as(n & Val & _ & K & L & _);rewrite(proj1 Fresh) in Val;injection Val as <-.
split;[exact(proj1 Fresh)|apply pool_returned_root;exists(heap_next hp(n2w 56)),(fun x=>live x \/x=hp),(extended_kind kinds hp extension_block);split;[|right;right;reflexivity]].
apply(QFR.fresh_split_pool s t _ ret h hp extension_block live kinds Pool Run Fresh New Post).
- intros _;exact(publish_path_storage s t _ ret hp 56 live kinds nib len Run Fresh Data K L).
- intros _ k l P V;rewrite K in P;rewrite L in V;injection P as <-;injection V as <-;exact Low.
Qed.
Theorem tail_split_extension_paths {F}(start s t:state 64 F) h hp live kinds x y z nib len child ret:
let args:=[x;y;z] in let call:=panLang.Call None(strlit "node_new_ext")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib len ->live_child live child ->eval s x=Some(ValWord nib) ->eval s y=Some(ValWord len) ->eval s z=Some(ValWord child) ->
evaluate(call,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros args call M B At Pool Buf Valid X Y Z E.
destruct(returning_tail_data s t _ args ret E) as(vs & pc & ls & rt & u & A & L & Run & MG).
assert(Tick:clock s<>0).
{ intro Zero;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L,Zero in E;discriminate. }
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;tauto]. }
assert(End:forall h' r,path_returned_root u h' r ->path_returned_root t h' r).
{ intros h' r H;unfold call in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A,L in E.
destruct(clock s=?0) eqn:Z0;[discriminate|];rewrite fix_clock_evaluate,Run in E;destruct(negb _) in E;[discriminate|];injection E as <-;exact H. }
unfold args in A;cbn [extra.OPT_MMAP] in A;rewrite X,Y,Z in A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(N:has_word entry(strlit "nib")nib /\has_word entry(strlit "nlen")len /\has_word entry(strlit "child")child).
{ unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct N as(N & Len & Ch).
destruct(split_extension_paths start entry u h hp live kinds nib len child ret M B Site Pool Buf N Len Ch Valid Run) as(V & Post).
exists hp;split;[exact V|apply End,Post].
Qed.
Theorem leaf_split_end_paths {F}(start s t:state 64 F) h hp live kinds nib pl child ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_end s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds nib pl ->live_child live child ->has_word s(strlit "ek")nib ->has_word s(strlit "pl")pl ->has_word s(strlit "br")child ->
evaluate(leaf_split_end,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in leaf_split_end in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>
set(guard:=g);set(call:=c);set(last:=k) end.
change(evaluate(Seq(If guard call panLang.Skip) last,s)=(Some(panSem.Return ret),t)) in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r).
{ intro R;destruct(encoding_return s t (Var Local(strlit "br")) child ret Z R) as(-> & ->);exists child;split;[reflexivity|apply pool_returned_root;exists hp,live,kinds;auto]. }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn [evaluate_body] in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Choice;cbn [evaluate_body] in Choice.
destruct(eval s guard) as[[[w]| |]|] eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run (If guard call panLang.Skip)last s)) as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G)) as Side.
destruct(negb _) eqn:Sel in Choice,Side.
- destruct(tail_or_next s t guard (strlit "node_new_ext") _ last ret E) as[Tail|R];[|now apply Direct].
eapply(tail_split_extension_paths start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf Valid X Y Z Tail).
- rewrite(evaluate_eqn panLang.Skip) in Choice;exact(Direct Choice).
Qed.
End Qafp.

Module Qac5.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Qafp Q4H Q9T Qci.
Lemma split_buffer_prefix {F}(s:state 64 F) h hp live kinds key len part:
split_buffer s h hp live kinds key len ->w2n part<=w2n len ->split_buffer s h hp live kinds key part.
Proof.
intros ((Slice & Away) & Low) Bound.
assert(Sub:forall a,nibble_cells key(w2n part)a ->nibble_cells key(w2n len)a) by(intros a(i & I & ->);exists i;split;[lia|reflexivity]).
split;[split;[|intros a H;apply Away,Sub,H]|intros a H;apply Low,Sub,H].
destruct Slice as[Z|(Fit & Bytes)].
- left;rewrite Z in Bound;change(w2n part<=0) in Bound;rewrite <-(n2w_w2n part);f_equal;lia.
- right;split;[lia|intros i I;apply Bytes;lia].
Qed.
Lemma split_buffer_suffix {F}(s:state 64 F) h hp live kinds key len off:
split_buffer s h hp live kinds key len ->w2n off<=w2n len ->split_buffer s h hp live kinds(key+off)%w(len-off)%w.
Proof.
intros (Data & Low) Bound.
assert(E:w2n(len-off)%w=w2n len-w2n off) by(apply word_sub_w2n,WORD_LS,Bound).
split;[pose proof(borrowed_graph_key_suffix s(w2n hp)live kinds key len(w2n off)(w2n_lt hp)Data Bound) as T;rewrite <-E,!n2w_w2n in T;exact T|].
intros a(i & I & ->);apply Low;exists(w2n off+i);split;[rewrite E in I;lia|f_equal;rewrite <-word_add_n2w,n2w_w2n;word_ring].
Qed.
Theorem leaf_split_binding_paths {F}(start s t:state 64 F) h hp live kinds ek el rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_bind s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->
evaluate(leaf_split_bind,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in leaf_split_bind in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args) end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es leaf_split_end,s)=(Some(panSem.Return ret),t)) in E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
let a:=eval hnf in es in lazymatch a with [?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>
change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs) in Args;
cbn [extra.OPT_MMAP] in Args;destruct(eval s v) as[vp|] eqn:P;[|repeat destruct(eval s _) in Args;discriminate Args];
destruct(eval s vl) as[vn|] eqn:Sz;[|repeat destruct(eval s _) in Args;discriminate Args] end.
destruct(scalar_load_word _ _ _ P) as(oldp & ->);destruct(scalar_load_word _ _ _ Sz) as(oldsz & ->).
cbn [eval extra.OPT_MMAP] in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs) in Args;rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(F1:split_local_input en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:split_local_input en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(split_buffer_suffix s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(two_leaf_stored_paths start en z h hp live kinds val M B Enter Pool F1 F2 Run) as(-> & next & more & ks & Post & Live & _ & _ & Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
assert(Loc:has_word after(strlit "ek")ek /\has_word after(strlit "pl")pl /\has_word after(strlit "br")hp).
{ unfold after,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X & Y & Z).
exact(leaf_split_end_paths start after u h next more ks ek pl hp ret M B Site Post (Keep ek pl(split_buffer_prefix s h hp live kinds ek el pl Old B1)) (or_intror Live) X Y Z End).
Qed.
End Qac5.

Module Qace.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import QaW Q9R Qap QmT.
Import alignment.
Import Qab Q6N.
Import Q9T QcN.
Import Q4H Qmc.
Definition leaf_split_prefix:=match function_body guestFn__insert_into_leaf with
Dec _ _ _ (Dec _ _ _ (Seq _ p))=>p|_=>panLang.Skip end.
End Qace.

Module QadV.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q4H Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib Qag.
Lemma split_read_frame {F}(s t:state 64 F) h hp live kinds:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(split_path_pool s h hp live kinds ->split_path_pool t h hp live kinds) /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros Mem G Dom End;split.
- unfold split_path_pool,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,G,Dom,End;auto.
- unfold split_buffer,graph_key_buffer,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Mem,Dom,End;auto.
Qed.
Theorem leaf_path_prefix {F}(start s t:state 64 F) h hp live kinds ek el rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start leaf_split_prefix s ->
split_path_pool s h hp live kinds ->split_buffer s h hp live kinds ek el ->split_buffer s h hp live kinds rk rl ->
has_word s(strlit "ek")ek ->has_word s(strlit "el")el ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(leaf_split_prefix,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E) as(vs & pc & ls & rt & val & z & u & Args & Look & Enter & Run & _ & Site & End & ->).
pose proof(path_code _ _ (proj1 M) _ _ At) as C;rewrite C in Look.
pose proof(erase_reads_sound(strlit "common_prefix_length")eq_refl vs pc ls rt Look (set_locals ls(dec_clock s))z _ C Run) as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Q4p.prefix_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Al:has_word en(strlit "al")el /\has_word en(strlit "bl")rl) by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(common_prefix_length_bound en z el rl val C (proj1 Al)(proj2 Al) Run) as(pl & -> & B1 & B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st) in * end.
pose proof(evaluate_invariants _ _ _ _ Run) as(D & _ & BE & _).
destruct(split_read_frame s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs) D BE) as(P & K).
apply(leaf_split_binding_paths start after u h hp live kinds ek el rk rl pl ptr size ret M B Site (P Pool)(K _ _ Old)(K _ _ Incoming));try assumption.
all:unfold after,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End QadV.

Module Qb9F.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 QbY QaV Qcl QaO Qyr Qan.
Import Qmw QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import QmW QBt QBC QB6 QnA Qay Qe2 QAL QnE QbW QpY.
Import QCb Qzl QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.
Import Qbh3 QaI Qag QbA Qjc Qgz Qci.
Import QCO QbmZ QbQ Qg8 Qzi QzG Qbkg Qdg.
Import QC3 QaU Qes.


Import QaW.
Import QIX.
Import Qai9 QacK Qae6 Qjk QjL Qce.
Import QXL.
Import QbvA QajF.
Import QNR.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qau Qao.
Import Qby3 Qby4 Qat QaA.
Import QbGF QTZ QFR Q0Z Qben QadV QHM Q2J Qib QR0 Qv0 QIU.
Lemma stored_leaf_descent_end {F}(s mid:state 64 F) h node:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(While descent_guard erase_step,delete_start s)=(None,mid) ->
exists r,has_word mid(strlit "res")r /\path_returned_root mid h r /\eval mid stack_guard=Some(ValWord(n2w 0)).
Proof.
intros C Own Nz Tag N Run;set(entry:=delete_start s) in *.
assert(Top:has_word entry top_key(n2w 0)) by reflexivity.
assert(Node:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,delete_start,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
assert(Go:eval entry descent_guard=Some(ValWord(n2w 1))) by reflexivity;rewrite Go in Run;cbn [bool_decide] in Run.
destruct(clock entry=?0);[discriminate Run|].
destruct(evaluate(erase_step,dec_clock entry)) as[[v|]u] eqn:Row.
- pose proof(byte_flow_sound erase_step eq_refl _ _ _ Row) as Ord;destruct v;try contradiction;discriminate Run.
- destruct(stored_leaf_delete_row (dec_clock entry) u h node C Own Nz Tag Node Top Row) as(r & R & Ready & Off & Stack).
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite Stop in Run;injection Run as <-;exists r;split;[exact R|split;[exact Ready|cbn [stack_guard run_guard eval];rewrite Stack;reflexivity]].
Qed.
Theorem stored_leaf_delete_body {F}(s t:state 64 F) h node ret:
code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros C Own Nz Tag Nd E;do 3 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Next & ->);injection Read as <-;clear E;rename Next into E).
lazymatch type of E with _=(_,?fin)=>change(evaluate(Seq(While descent_guard erase_step)(Seq(While stack_guard erase_unwind)(panLang.Return(Var Local(strlit "res")))),delete_start s)=(Some(panSem.Return ret),fin)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While descent_guard erase_step,delete_start s)) as[[o|]u] eqn:D.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ D)).
- destruct(stored_leaf_descent_end s u h node C Own Nz Tag Nd D) as(r & Res & Ready & Off).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(While ?g ?p,u)]=>rewrite(evaluate_eqn(While g p)) in E end;cbn [evaluate_body] in E;rewrite Off in E.
lazymatch type of E with _=(_,?fin)=>change(evaluate(panLang.Return(Var Local(strlit "res")),u)=(Some(panSem.Return ret),fin)) in E end.
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res E) as(-> & ->);exists r;auto.
Qed.

Theorem stored_leaf_delete_wrapper {F}(s t:state 64 F) h node ret:code s=guest_table ->path_returned_root s h node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros C Own Nz Tag Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(stored_leaf_delete_body entry finish h node rv C Own Nz Tag N Inner) as(r & -> & Ready).
lazymatch type of End with evaluate(Seq ?a ?b,?en)=(Some(panSem.Return ret),?last)=>set(done_:=en) in *;destruct(returning_sequence a b done_ last ret eq_refl End) as(u & Release & Return) end.
assert(Cf:code done_=guest_table) by(change(code finish=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Inner);exact C).
destruct(released_other_globals done_ u _ Cf Release) as(Loc & Memory & Globals).
assert(Res:has_word u(strlit "res")r) by(unfold has_word;rewrite Loc;unfold done_;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return u _ (Var Local(strlit "res"))r ret Res Return) as(-> & ->).
exists r;split;[reflexivity|change(path_returned_root u h r)].
pose proof(evaluate_invariants _ _ _ _ Release) as(Dom & _ & Endian & _).
unfold path_returned_root,separated_graph_paths,path_cells_above,nibble_slice,nibble_prefix,small_byte_at,loaded_byte;rewrite Dom,Endian,Memory,(Globals (strlit "heap_ptr") ltac:(discriminate)),(Globals (strlit "mpt_hash_scratch") ltac:(discriminate)),(Globals (strlit "mpt_key_scratch") ltac:(discriminate));exact Ready.
Qed.
Theorem path_delete_leaf_update {F}(start s t:state 64 F) h node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(setter_delete,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Forest Cell Nz Tag E;assert(Own:path_returned_root s h node).
{ destruct(encoded_index_buffer s h Forest) as(k & len & _ & hp & out & dst & root & sec & live & kinds & (Ptr & Hash & Idx & Room & Low & KLow & Above & (R & Secure) & Blocks & Graph & Valid & Paths & High) & _);rewrite Cell in R;injection R as <-;exists hp,out,dst,sec,live,kinds;repeat first[assumption|split]. }
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(stored_leaf_delete_wrapper entry z h node v (path_code _ _ (proj1 M) _ _ Visit) Own Nz Tag N Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qb9F.

Module QcMD.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Q4H QvL.
Import QDx Qmd Qhm.
Definition checked_node_choice (yes rest:prog 64):=If(Cmp asm.Equal(Var Local(strlit "node"))(panLang.Const(n2w 0)))yes
(Dec(strlit "k")One(panLang.Load One(increment(strlit "node")(n2w 0)))(Seq reject_hash rest)).
Lemma normal_node_choice_tag {F}(s t:state 64 F) yes rest node:
code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(checked_node_choice yes rest,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;unfold checked_node_choice in E.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(take_false _ _ _ _ G) in E.
destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & Read & _ & Run & ->).
set(tag:=theWord(memory s node)).
assert(Cell:memory s(node+n2w 0)%w=Word tag) by(rewrite(proj1 WORD_ADD_0);unfold tag;destruct(memory s node);reflexivity).
pose proof(node_field_value s node 0 tag v N Cell Read) as ->.
destruct(seq_done _ _ _ _ Run) as(u & Reject & _);exact(proj1(reject_hash_normal (set_var(strlit "k")(ValWord tag)s) u tag C ltac:(reflexivity) Reject)).
Qed.
Lemma normal_insert_choice_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(insert_choice,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof. intros C N Nz E;eapply(normal_node_choice_tag s t _ _ node C N Nz);exact E. Qed.
Lemma normal_delete_row_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(erase_step,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;destruct(seq_done _ _ _ _ E) as(mid & Reset & Test);destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Test with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
eapply(normal_node_choice_tag en t _ _ node C Nd Nz);exact Test.
Qed.
End QcMD.

Module Qcvf.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.
Import Qbh3 QaI Qmc QzY Qag QnO QJ QaZ Qjc Qgz Qci Qaj QcM QAm.
Import QCO QbmZ Qhi Qix Qg8 QbA Qzi QzG Qbkg Qdg.
Import QC3 QaU Qes.
Import Qjk QcMD QacK Qae6 Qhm QbQ.
Lemma normal_insert_row_tag {F}(s t:state 64 F) node:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(insert_row,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 4 (let v:=fresh "value" in let z:=fresh "end_" in destruct(normal_reached_decl _ _ _ _ _ _ _ _ (reached_root _ _) E) as(v & z & _ & _ & Inner & ->);clear E;rename Inner into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & _).
destruct(assignment_state _ _ _ _ Reset) as(v0 & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_insert_choice_tag en z node C Nd Nz Choice).
Qed.
Lemma while_first_normal_row {F}(s t:state 64 F) g row:
ordinary_with_bytes row=true ->eval s g=Some(ValWord(n2w 1)) ->evaluate(While g row,s)=(None,t) ->
exists u,evaluate(row,dec_clock s)=(None,u).
Proof.
intros Ord G E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(row,dec_clock s)) as[[r|]u] eqn:Row;[|eauto].
pose proof(byte_flow_sound row Ord _ _ _ Row) as Ok;destruct r;try contradiction;discriminate E.
Qed.
Theorem insert_row_return_tag {F}(s t:state 64 F) node ret:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3 (let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Inner & ->);injection Read as <-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st) in *;change w with(While descent_guard insert_row) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While descent_guard insert_row,entry)) as[[r|]z] eqn:Loop.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- destruct(while_first_normal_row entry z descent_guard insert_row eq_refl ltac:(reflexivity) Loop) as(u & Row).
assert(Nd:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_insert_row_tag (dec_clock entry) u node C Nd Nz Row).
Qed.
Theorem erase_step_return_tag {F}(s t:state 64 F) node ret:code s=guest_table ->has_word s(strlit "node")node ->node<>n2w 0 ->
evaluate(function_body guestFn__mpt_delete_node_body,s)=(Some(panSem.Return ret),t) ->theWord(memory s node)<>n2w 0.
Proof.
intros C N Nz E;do 3 (let fin:=fresh "final" in destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Read & Inner & ->);injection Read as <-;clear E;rename Inner into E).
lazymatch type of E with evaluate(Seq ?w ?q,?st)=_=>set(entry:=st) in *;change w with(While descent_guard erase_step) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(While descent_guard erase_step,entry)) as[[r|]z] eqn:Loop.
- injection E as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard erase_step) eq_refl _ _ _ Loop)).
- destruct(while_first_normal_row entry z descent_guard erase_step eq_refl ltac:(reflexivity) Loop) as(u & Row).
assert(Nd:has_word(dec_clock entry)(strlit "node")node) by(unfold entry,has_word;cbn [dec_clock set_clock locals set_var set_locals];rewrite !FLOOKUP_UPDATE;exact N).
exact(normal_delete_row_tag (dec_clock entry) u node C Nd Nz Row).
Qed.
End Qcvf.

Module Qcvg.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH.
Import QaW QmW.
Import QIX.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QXL.
Import QajF QNR.
Import Q4H.
Import Qao QmI Qau Qcvf Qby3 Qby4 QaU Qes Qat Qeu.
Theorem returning_delete_wrapper_tag {F}(s t:state 64 F) node ret:code s=guest_table ->node<>n2w 0 ->has_word s(strlit "node")node ->
evaluate(delete_wrapper,s)=(Some(panSem.Return ret),t) ->
theWord(memory s node)<>n2w 0.
Proof.
intros C Nz Node E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & mark & z & last & [= <-] & Look & Mark & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C mark_lookup Look) as ->.
apply return_state in Mark;subst z.
do 2 (let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Tail) as(v & fin & Read & Body & ->);injection Read as <-;clear Tail;rename Body into Tail).
lazymatch type of Tail with evaluate(Seq ?a ?b,?entry)=(Some(panSem.Return ret),?end_)=>set(caller:=entry) in *;
destruct(seq_return_after a b caller end_ ret ltac:(intros x y v R;destruct(assigned_rethrow_exit _ _ _ _ _ _ _ x y _ R I) as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Bad & _);discriminate Bad) Tail) as(mid & Try & End) end.
destruct(assigned_rethrow_exit _ _ _ _ _ _ _ caller mid _ Try I) as(values & body & pars & sh & rv & finish & A & L & Inner & _ & ->).
assert(Nd:has_word caller(strlit "node")node) by(unfold caller,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
cbn [OPT_MMAP eval] in A;rewrite Nd in A;destruct(FLOOKUP(locals caller)(strlit "key")),(FLOOKUP(locals caller)(strlit "klen")),(FLOOKUP(locals caller)(strlit "level"));try discriminate A;injection A as <-.
assert(D:FLOOKUP guest_table(strlit "_mpt_delete_node_body")=Some(delete_formals,(function_body guestFn__mpt_delete_node_body,One))) by(vm_compute;reflexivity).
change(code caller=guest_table) in C.
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Inner with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(erase_step_return_tag entry finish node rv C N Nz Inner).
Qed.
Lemma normal_insert_setter_tag {F}(start s t:state 64 F) node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(insert_set_call,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c;?d;?e]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c),(eval s d),(eval s e);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(insert_row_return_tag entry z node v (path_code _ _ (proj1 M) _ _ Visit) N Nz Run).
Qed.
Lemma normal_delete_setter_tag {F}(start s t:state 64 F) node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_delete s ->
has_word s(strlit "root")node ->node<>n2w 0 ->
evaluate(setter_delete,s)=(None,t) ->theWord(memory s node)<>n2w 0.
Proof.
intros M B At Old Nz E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
change(OPT_MMAP(eval s)delete_args=Some vs) in Args;unfold delete_args in Args.
lazymatch type of Args with OPT_MMAP _ [?r;?a;?b;?c]=_ =>
cbn [OPT_MMAP] in Args;change(eval s r) with (FLOOKUP(locals s)(strlit "root")) in Args;rewrite Old in Args;
destruct(eval s a),(eval s b),(eval s c);try discriminate Args;injection Args as <- end.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),delete_wrapper_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [delete_formals set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(returning_delete_wrapper_tag entry z node v (path_code _ _ (proj1 M) _ _ Visit) Nz N Run).
Qed.
End Qcvg.

Module Qa5g.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import QaRq QoD.
Import QTZ QaTs.
Theorem matched_leaf_path_root {F}(s t:state 64 F) h n ptr len ret:
code s=guest_table ->path_returned_root s h n ->n<>n2w 0 ->theWord(memory s n)=n2w 1 ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(leaf_probe,s)=(Some(panSem.Return ret),t) ->ret=ValWord n /\path_returned_root t h n.
Proof.
intros C (hp & out & dst & sec & live & kinds & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & [Z|In] & Paths & High) Nz Tag Nd P L E;[contradiction|].
pose proof(proj1(Graph n In)) as T;rewrite Tag in T.
assert(K:kinds n=leaf_block) by(destruct(kinds n);first[reflexivity|discriminate T]).
pose proof(w2n_lt hp) as Limit;pose proof(proj1 Blocks n In) as Fit;rewrite K in Fit;cbn [trie_block_bytes] in Fit.
destruct(returning_leaf_probe s t (w2n hp) kinds live n ptr len ret C ltac:(lia) Blocks In K Graph Nd P L E) as(R & G & Post).
destruct(returning_leaf_frame s t n ptr len ret C Nd P L E) as(_ & _ & Frame).
assert(Offs:forall off,List.In off [48;56] ->off+8<=trie_block_bytes(kinds n) /\(QPI.path_block(kinds n) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaG.writes_within(node_changed n [48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(frame_live_node_writes s t(w2n hp)(w2n h+16)kinds live n [48;56] leaf_probe (Some(panSem.Return ret)) ltac:(lia) Blocks In Offs Paths High E W) as(New & After).
split;[exact R|];exists hp,out,dst,sec,live,kinds;rewrite G.
split;[exact Ptr|split;[exact Hash|split;[exact Key|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj(or_intror In)(conj New After))))].
rewrite Frame;[exact Secure| |];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;specialize(Above n In);lia.
Qed.
End Qa5g.

Module QaN4.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QkY.
Import Qtq QhM QaU Qes QaA.
Import QanO Qmc Qat QaB.
Import Qcvc QoD.
Import Qko QJS.
Theorem continuing_leaf_probe {F}(s t:state 64 F):
code s=guest_table ->evaluate(leaf_probe,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\locals t=locals s.
Proof.
intros C E;let p:=eval hnf in leaf_probe in lazymatch p with If ?g ?b panLang.Skip=>change(evaluate(If g b panLang.Skip,s)=(None,t)) in E end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s _) as[[[w]| |]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;auto].
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & u & Args & L & Compare & Q & ->).
rewrite C in L;pose proof(erase_reads_sound(strlit "memeq")eq_refl vs pc ls rt L (set_locals ls(dec_clock s))z _ C Compare) as Obs.
lazymatch type of Q with evaluate(If ?g ?yes panLang.Skip,?en)=_=>set(entry:=en) in *;set(arm:=yes) in Q end.
rewrite evaluate_eqn in Q;cbn [evaluate_body] in Q;destruct(eval entry _) as[[[v]| |]|];try discriminate Q.
destruct(negb _);[exfalso;exact(return_never_normal arm eq_refl entry u Q)|].
rewrite(evaluate_eqn panLang.Skip) in Q;injection Q as <-.
split;[exact(f_equal fst Obs)|split;[exact(f_equal snd Obs)|]].
unfold leave_local,entry;cbn [set_var set_locals locals];apply restore_single.
Qed.
End QaN4.

Module QbcG.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDx QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q4H Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib Qag.
Import QadV QaRq Qa5g QsQ QaN4 QoD QpX.
Theorem insert_stored_leaf {F}(start s t:state 64 F) h hp live kinds node rk rl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__insert_into_leaf)s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds rk rl ->has_word s(strlit "node")node ->has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->
has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(function_body guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & Paths & High).
pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w) as[ek] eqn:K;destruct(memory s(node+n2w 40)%w) as[el] eqn:L.
assert(Path:path_block(kinds node)) by(left;exact Kind).
assert(Old:split_buffer s h hp live kinds ek el) by(split;[eapply stored_graph_key;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(v & u & A & _ & At1 & E1 & ->).
pose proof(node_field_value s node 32 ek v N K A) as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s) in *.
assert(Na:has_word a(strlit "node")node) by(unfold a,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1) as(v & z & A2 & _ & Site & Run & ->).
pose proof(node_field_value a node 40 el v Na L A2) as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ls:has_word en(strlit "node")node /\has_word en(strlit "ek")ek /\has_word en(strlit "el")el /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,a,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd & Ek & El & X & Y & P & Ln).
change(evaluate(Seq leaf_probe leaf_split_prefix,en)=(Some(panSem.Return ret),z)) in Run.
change(reached QG.entry_call start(Seq leaf_probe leaf_split_prefix)en) in Site.
pose proof(path_code _ _ (proj1 M) _ _ Site) as C.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(leaf_probe,en)) as[[r|]mid] eqn:Probe.
- injection Run as -> <-;exists node;apply(matched_leaf_path_root en mid h node ptr size ret C);[apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))|exact Nz|exact Tag|exact Nd|exact P|exact Ln|exact Probe].
- destruct(continuing_leaf_probe en mid C Probe) as(Mem & G & Loc).
pose proof(evaluate_invariants _ _ _ _ Probe) as(D & _ & BE & _).
destruct(split_read_frame en mid h hp live kinds Mem G D BE) as(PoolAfter & KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe)) as Next.
apply(leaf_path_prefix start mid z h hp live kinds ek el rk rl ptr size ret M B Next (PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming));try assumption.
all:unfold has_word;rewrite Loc;assumption.
Qed.
End QbcG.

Module QaJg.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq QNR.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q4H Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib Qag.
Import QadV QaRq Qa5g QsQ QaN4 QoD QpX.
Import QbcG QaYP QIX Qeu QacK QDx Qmd QaTs.
Lemma invalidate_split_pool {F}(s t:state 64 F) h hp live kinds node:
code s=guest_table ->split_path_pool s h hp live kinds ->live node ->has_word s(strlit "node")node ->
evaluate(invalidate_site,s)=(None,t) ->split_path_pool t h hp live kinds /\locals t=locals s /\
forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l.
Proof.
intros C Pool In N E;pose proof Pool as(out & dst & sec & Ptr & Hash & Key & Room & Low & Idx & Above & Secure & Blocks & Graph & Paths & High).
destruct(invalidate_call_words s t node C N E) as(G & Store).
destruct(invalidate_footprint s t node C N E) as(Loc & Away).
pose proof(proj1 Blocks node In) as Fit;pose proof(w2n_lt hp) as Limit.
assert(Size:32<=trie_block_bytes(kinds node)) by(destruct(kinds node);cbn;lia).
assert(Tag:forall n,live n ->memory t n=memory s n).
{ intros n Ln;apply Away;intro Eq;pose proof(f_equal w2n Eq) as V;rewrite frame_slot_offset in V by lia;
destruct(decide(n=node)) as[->|Ne];try lia;destruct(proj2 Blocks n node Ln In Ne);lia. }
assert(Post:holds(trie_graph_assertion kinds live)(memory t)).
{ assert(Child:forall a,live_child live(theWord(memory s a)) ->live_child live(theWord(memory t a))).
{ intros a Old;rewrite Store;destruct(decide _);[left;reflexivity|exact Old]. }
intros n Ln;destruct(Graph n Ln) as(T & Edges);split;[rewrite Tag by exact Ln;exact T|].
destruct(kinds n);cbn [stored_edges] in *;try exact I;[apply Child,Edges|intros i Lt;apply Child,(Edges i Lt)]. }
assert(Offs:forall off,List.In off [8;16;24] ->off+8<=trie_block_bytes(kinds node) /\(path_block(kinds node) ->off<>32 /\off<>40)).
{ intros off [<-|[<-|[<-|[]]]];split;try lia;intros;split;discriminate. }
assert(W:writes_within(node_changed node [8;16;24])(memory s)(memory t)).
{ intros a No;apply Away;intro Eq;apply No;[exists 8|exists 16|exists 24];split;try exact Eq;cbn;tauto. }
destruct(pool_node_change s t h hp live kinds node [8;16;24] invalidate_site Pool In Offs E G Post W) as(Ready & Keep);auto.
Qed.
Lemma assign_stored_leaf {F}(start s t:state 64 F) h hp live kinds node dst x y vp vl rk rl ptr size:
let args:=[Var Local(strlit "node");x;y;vp;vl] in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r,has_word t dst r /\path_returned_root t h r.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & L & Run & ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply assigned_call_clock;exact E]]]. }
unfold args in Args;cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "node"))) with(FLOOKUP(locals s)(strlit "node")) in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(function_body guestFn__insert_into_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ (proj1 M) _ _ At),D in L;destruct(_ && _)%bool eqn:Sh in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "rk")rk /\has_word en(strlit "rl")rl /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd & K & Ln & P & Sz).
destruct(insert_stored_leaf start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run) as(r & -> & Post).
exists r;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Definition leaf_row_keys {F}(s:state 64 F) key len level ptr size:=has_word s(strlit "key")key /\has_word s(strlit "klen")len /\has_word s(strlit "level")level /\has_word s(strlit "vptr")ptr /\has_word s(strlit "vlen")size.
Theorem stored_leaf_dispatch {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_choice,s)=(None,t) ->exists r,has_word t(strlit "r")r /\path_returned_root t h r /\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->has_word s k w ->has_word t k w).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 1) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 1)) by reflexivity.
destruct(reject_hash_normal en x (n2w 1) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 1)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 1)(n2w 1) Ku) as Test;rewrite(take_true _ _ _ _ Test) in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test)) as Call.
assert(Args:leaf_row_keys u key len level ptr size).
{ unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk & Ul & Ue & Uv & Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w)) by(cbn [eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(assign_stored_leaf start u z h hp live kinds node (strlit "r") _ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu (KeepBuf _ _ Buf) X Y Uv Uvl Choice) as(r & R & Ready).
exists r;split;[apply leave_word;[discriminate|exact R]|split;[exact Ready|]].
intros k w Kr Kk H;apply leave_word;[congruence|].
destruct(assignment_call _ _ _ _ _ Choice) as(vs & pc & ls & rt & v & fin & _ & _ & _ & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaJg.

Module Qb9G.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib.
Import QadV QaRq Qa5g QsQ QaN4 QoD QpX.
Import QbcG QaYP QIX Qeu QDx Qmd QaTs.
Import QaJg Qa5f QaPE QcM QuK QaU Qes.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QNR.
Import Q4H.
Theorem stored_leaf_root_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_row s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->
split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At N Sl Pool In Kind Nz Buf (K & L & Lv & V & VL) E.
unfold insert_row,outer_step in At,E;cbn [first_loop function_body guestFn__mpt_insert_node body] in At,E.
do 4 (let v:=fresh "v" in let u:=fresh "u" in let Next:=fresh "Next" in let Body:=fresh "Body" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(v & u & _ & Next & Body & ->);clear At E;rename Next into At;rename Body into E).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(last & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as ChoSite.
destruct(assignment_state _ _ _ _ Reset) as(vr & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Params:has_word en(strlit "node")node /\has_word en(strlit "slot")(n2w 0) /\leaf_row_keys en key len level ptr size).
{ unfold en,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Params as(Nd & Slot & Keys).
destruct(stored_leaf_dispatch start en last h hp live kinds node key len level ptr size M B ChoSite Pool In Kind Nz Nd Buf Keys Choice) as(r & R & Ready & Keep).
pose proof(evaluate_code_invariant _ _ _ _ Choice) as Code.
destruct(path_null_relink last _ h r ltac:(rewrite Code;exact(path_code _ _ (proj1 M) _ _ ChoSite)) (Keep (strlit "slot") (n2w 0) ltac:(discriminate) ltac:(discriminate) Slot) R Ready (Keep (strlit "go") (n2w 0) ltac:(discriminate) ltac:(discriminate) eq_refl) Tail) as(root & Res & Post & Off).
exists root;split;[repeat apply leave_word;try discriminate;exact Res|split;[exact Post|unfold inactive in *;repeat apply leave_word;try discriminate;exact Off]].
Qed.
End Qb9G.

Module Qb9H.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa QmW Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq.
Import Q2J QHM Q0Z QTZ Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib.
Import QadV QaRq Qa5g QsQ QaN4 QoD QpX.
Import QbcG QaYP QIX Qeu QDx Qmd QaTs.
Import QaJg Qa5f.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QaPE QcM QuK QaU Qes.
Import QNR.
Import Q4H.
Import Qb9G.
Lemma one_stored_leaf_row {F}(start s t:state 64 F) h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(While descent_guard insert_row)s ->
has_word s(strlit "node")node ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->evaluate(While descent_guard insert_row,s)=(None,t) ->path_null_row_result t h.
Proof.
intros M B At Nd Slot Go Pool In Kind Nz Buf Keys E;assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(stored_leaf_root_row start (dec_clock s) u h hp live kinds node key len level ptr size M B Site Nd Slot Pool In Kind Nz Buf Keys Row) as(r & R & Ready & Off).
assert(Stop:eval u descent_guard=Some(ValWord(n2w 0))) by(unfold inactive,has_word in Off;cbn [descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Stop in E;injection E as <-;exists r;auto.
Qed.
Theorem stored_leaf_root_insertion {F}(start s t:state 64 F) h hp live kinds node key len level ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(function_body guestFn__mpt_insert_node)s ->
has_word s(strlit "node")node ->split_path_pool s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->split_buffer s h hp live kinds(key+level)%w(len-level)%w ->leaf_row_keys s key len level ptr size ->
evaluate(function_body guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->
exists r,ret=ValWord r /\path_returned_root t h r.
Proof.
intros M B At Nd Pool In Kind Nz Buf Keys Run;rewrite insertion_prologue_checked in Run,At;unfold insertion_prologue,insert_decl in Run,At.
do 3 (lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_ =>
let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & Read & BodyRun & ->);injection Read as <-;
pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl)) as Next;
clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in * end.
unfold insertion_tail in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While descent_guard insert_row,entry)) as[[o|]u] eqn:Loop.
- injection Run as -> _;exact(False_rect _ (byte_flow_sound (While descent_guard insert_row) eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)) as Site.
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:leaf_row_keys entry key len level ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct(one_stored_leaf_row start entry u h hp live kinds node key len level ptr size M B Site N ltac:(reflexivity) ltac:(reflexivity) Pool In Kind Nz Buf Args Loop) as(r & R & Ready & Off).
destruct(encoding_return u _ (Var Local(strlit "result"))r ret R Run) as(-> & ->);exists r;auto.
Qed.
End Qb9H.

Module Qb16.
Import Qdg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU Qbp QJ Qa0 Qbq Qbm Qy4 Qym Quw Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaZ QaM QnO Qba QaB Qhm QQ Qek Qnx QzZ Qny Qvs QzY Qaj.
Import lemmas.
Import QAm Qhi Qxk Qmd Qmc QcM Qix QiC QiF QgS.
Import Parameters.
Import QA3 Qix QbY QaV Qcl QaO Qhi Qan.
Import Qmw Qyr QiC QiF QmI Qx0 QhD.
Import QBu QBE QBD Qap QbT QaG QeJ QdG Qmh QnT Qlx QpX QZ QaP Qwg QcJ.
Import Parameters.
Import QmW QiF QiC QBt QBC Qlx QB6 QnA Qix Qay Qe2 QaB QaM QAL QnE QbW QpY.
Import QCb Qzl Qek QB5 QBW QxQ QvL Qyl QhM QaC QyJ Qeu.

Import QEb QDX Qnx Qny QnE Qa0 Qv0 Qhi.
Import QEj QaI.
Import QbY Qax QaV QaF Qbp Qcl QnA.
Import QEH QEv QEI QCO QzG QC3 Qzi QEJ Qaa Qmw.
Import QE4 QnT Qmh QtX QeU QaP QcJ.
Import QCV.
Import QFf QKr.
Import QPz QP4 QPX QKA QPH Qat.
Import Q3t Qtq.
Import QHM Q9i Q7G.
Import QIU QRl Q6b QPI Q74 Q3i Q9D.
Import QFR Q6s Qdk.
Import Qaat QaaJ Qaas Q95 Q9R Q94 Q5R.
Import Qacd QuU QR0 QJS.
Import Qadn Qzg QaA Q6N.
Import Qafa Q4H Q9T Qci.
Import Qac5 Qafp Qace Q4p Q6o Qib.
Import QadV QaRq Qa5g QsQ QaN4 QoD QpX.
Import QbcG QaYP QDx Qmd QaTs.
Import QaJg Qa5f QaPE QcM QuK QaU Qes.
Import QaW QmW.
Import QIX Qeu.
Import Qai9 QacK Qae6 Qe2 Qjk Qjc Qgz QjL QbQ Qag Qce.
Import QXL.
Import QajF QNR.
Import Q2J Q0Z Qa85 QbVS.
Import Qb9H QbPY Qben QTZ.
Theorem path_insert_leaf_update {F}(start s t:state 64 F) h node:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start insert_set_call s ->
has_word s(strlit "m")h ->has_word s(strlit "root")node ->encoded_index_paths s h ->memory s h=Word node ->node<>n2w 0 ->theWord(memory s node)=n2w 1 ->
evaluate(insert_set_call,s)=(None,t) ->path_replacement t h.
Proof.
intros M B At H Old Own Cell Nz Tag E;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=leaf_block) by(pose proof(proj1(Graph node In)) as T;rewrite Tag in T;destruct(kinds node);first[reflexivity|discriminate T]).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
assert(Buf0:split_buffer entry h hp live kinds(key+n2w 0)%w(len-n2w 0)%w) by(rewrite(proj1 WORD_ADD_0);replace(len-n2w 0)%w with len by word_ring;exact Buf).
destruct(stored_leaf_root_insertion start entry z h hp live kinds node key len (n2w 0) ptr size v M B Visit N Pool In Kind Nz Buf0 Keys Run) as(r & -> & Ready).
eapply(path_result_at_writeback _ h r);[| |exact Ready];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qb16.

Module QaaK.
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
Import words.
Import QbF Qbf Qp4 Qr3 QY QcE QaF QdD QJ QbA QfP.
Import QtS.
Import Qi2 QbD.
Import QeW Qn7 QMH QLf.
Import Qdl QZS Qfz Qw3 QId Qtv.
Import QeB Qasq.
Lemma priced_spill_loop {F} root (start s:state 64 F) price cap:
(driver_active s ->exists n,gas_potential s n /\ n<=cap) ->
spill_transitions root start ->reached_budget root start frame_iteration price ->
reached root start frame_loop s ->mapped s ->Qfz.work_at s frame_loop (4+(4+price)*cap).
Proof.
intros Initial Pay Row Site M r t k E NT W.
assert(Entry:exists j,spill_invariant root start s j /\ j<=cap).
{ destruct(classical_dec(driver_active s)) as [On|Off].
- destruct(Initial On) as (n & Bal & Bound);exists n;split;[split;[exact Site|split;[exact M|right;exact Bal]]|exact Bound].
- exists 0;split;[split;[exact Site|split;[exact M|left;auto]]|lia]. }
destruct Entry as (j & Inv & Bound);eapply N.le_trans with (m:=4+(4+price)*j);[|nia].
refine(ranked_fine_work statement_steps frame_guard frame_iteration (spill_invariant root start) price _ j s r t Inv E NT k W).
intros a n v res u (Here & Map & Info) Guard NZ Fuel Run Good.
assert(On:driver_active a) by(exists v;auto).
destruct Info as [(Off & _)|Bal];[contradiction|];pose proof(potential_positive a n Bal) as Positive.
split.
- intros h H;apply(Row (dec_clock a) res u h);try assumption.
eapply reached_child;[exact Here|eapply while_body_run;[exact Guard|exact NZ|lia]].
- destruct res as [res|];[destruct res|];try solve[lia|exfalso;exact(frame_iteration_flow _ _ _ Run)].
assert(Next:reached root start frame_loop u) by(eapply reached_child;[exact Here|eapply while_next_run;[exact Guard|exact NZ|lia|exact Run|auto]]).
pose proof(mapped_preserved _ _ _ _ Run Map) as Mu.
destruct(classical_dec(driver_active u)) as [Active|Off].
+ destruct(Pay _ _ _ Here Map On ltac:(lia) Bal Run Active) as (h & B & Less).
exists h;split;[exact Less|split;[exact Next|split;[exact Mu|right;exact B]]].
+ exists 0;split;[lia|split;[exact Next|split;[exact Mu|left;auto]]].
Qed.
Import Qfz Qw3 QId Qtv.
Theorem priced_spill_run_frames_from_transitions {F} root (start:state 64 F) price cap:
spill_transitions root start ->(forall s,reached root start(function_body guestFn_run_frames)s ->mapped s ->exists n,gas_potential s n /\n<=cap) ->reached_budget root start frame_iteration price ->
reached_budget root start (function_body guestFn_run_frames)(9+(4+price)*cap).
Proof.
intros Steps Initial Row s r t k Site M E NT W.
change(9+(4+price)*cap) with (9+(4+price)*cap).
replace(9+(4+price)*cap) with (2+(1+((4+(4+price)*cap)+2))) by lia.
apply(fine_decl_at (strlit "go") One (panLang.Const(n2w 1)) (Seq frame_loop (panLang.Return(panLang.Const(n2w 0)))) s t r k _);[|exact E|exact NT|exact W].
intros v [= <-] u o h Run Good Work;refine(seq_after_work _ frame_loop _ (4+(4+price)*cap) 2 _ _ o u h Run Good Work).
- apply(priced_spill_loop root start _ price cap);[intro;destruct(Initial _ Site M) as(n & Pot & Bound);exists n;split;[exact(potential_memory s (set_var(strlit "go")(ValWord(n2w 1)) s) n eq_refl eq_refl Pot)|exact Bound]|exact Steps|exact Row| |exact M].
eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;reflexivity]|apply seq_left_run].
- intros mid _ res z n _ _ H;rewrite QgH.source_work_unfold in H;injection H as <-;reflexivity.
Qed.
End QaaK.

Module Q1k.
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
Import Q6M QRB QHL QasJ Q6a.
Import Q7E Q8Y QUT Qn7 QMH.
Import QoN Qbkc QbmN.
Import Q8F QOj.
Import QuP.
Import QaCT Qa5d QbmS QabV.
Import Qa81 QaPH Qzl Q0h Q9B Q3Q Q9C.
Import Q9P QbyY QAO QZ5 Qak Q8E Qoc Qn5.
Import QaF QU Qaa Qhi Qus QPN Qbs QcE QauA Qav.
Import QGN Qa82 QbcE Q93 QhP.
Import QY QbA QGC QG0 Qfv Qa5e Qam9 QFP QaiE Qaj Qat Qbei.
Import words.

Import Qbej Qba QaN QaF Qana Qtv QOZ.
Import QbF QtM Qvd Q67 QbE Qec QLf QPP QPW QbCJ QOj Qbz Qdl Q3h QbD QoN Qa7N.
Import Parameters.
Import QxL.
Import Qk6 QbLk Qbr5 Qbvs Qbh0 QbcA QaZ0 QbyZ Qa6B Qmx QZ5 Qkx Qaf Qus.
Import Qb9w Qa3O Qbr3.
Import QBX.
Import QCk QaaK QeB QWj QQy.
Definition word_driver:=9+(4+ordered_row)*word_root_cap.
Definition word_message_quote:=normal_lookup(message_table_at word_driver)(strlit "process_message_call").
Definition word_message:=Eval vm_compute in match word_message_quote with Some n=>n|None=>0 end.


Definition word_transaction_quote:=transaction_cost word_message incorporation_work.
Definition word_transaction:=Eval vm_compute in match word_transaction_quote with Some n=>n|None=>0 end.
End Q1k.

Module QHe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeU Qk5 QaU QgW QbP QdT QbW QQ.
Import QT.
Import Qho QaB QjL Qiw Qip.
Import Qkx Qhm QJ Qk4 QgS Qla QjP Qjc Qjk Qg6 QaF QcE.
Local Opaque evaluate.
Import Qg8 Qau QeC.
Import Ast.
Import Qdf Qgg Qkh.
Import lemmas.
Import QaM.
Import alist.
Import panProps.
Import QbQ Qi3 QlK Qky QaI Qe2 QdQ.
Import asm.
Import Qk6 Qaj QaC Qaq Qa9.
Import Qma Qmx.
Import Qf8 QaZ Qa1 Qip QdV Qci QjI Qag Qji.
Import Qa8 QZ.
Import Qeu Ql6 QlZ Qll.
Import Parameters.
Import Qlb Qmm Qml Qm3 Qmp.
Import Qmu.
Local Opaque guest_table.
Import QlU Qmr QhM.
Import QmR.
Local Opaque guest_table.
Import Qme ProtectedGlobal Qj5 Qek QaW.
Import Qmt QlP QhD.
Import Qk8 QlC QmJ Ql3 QaL QjY Qmj Qay.
Import QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY.
Import Qax Qbc Qap Qij QbT Qis Qkt QG QcG Qak Qav.
Import QbR Qjh Qjs.
Import QhN Qan QcC Qcv.
Import Qaa Qe6 QnY Qiz QiE Ql1 QtL QlD Qio QbP QnW Qah.
Import Qoh Qsu QsD QiP QaO QgY.
Local Opaque guestAst guest_table evaluate.
Import QrW QzA QDW Qaf.
Import Qu0 QcX QiO QjM QrP Q0X QaB QY.
Import alignment.
Import Parameters.
Import QG5.
Import Qdv Qai QeP QbJ QbLk QabZ.

Lemma reflected_pair_order_complete {F} tag (s:state 64 F):
(forall scratch frame,eval s(scratch_operand tag)=Some(ValWord scratch) ->
eval s(frame_operand tag)=Some(ValWord frame) ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame) ->pair_words_check tag s=true.
Proof.
intros Order;unfold pair_words_check,read_size_word.
destruct(eval s(scratch_operand tag)) as [[[scratch]| | ]|] eqn:S;try reflexivity.
destruct(eval s(frame_operand tag)) as [[[frame]| | ]|] eqn:Fm;try reflexivity.
destruct(Order scratch frame eq_refl eq_refl) as (End & Align & P).
rewrite !Bool.andb_true_iff,N.leb_le,N.eqb_eq,frame_order_exact.
apply aligned_iff in Align;change(2^3) with 8 in Align;tauto.
Qed.
Lemma paired_launch_words {F} (start limit:state 64 F) scratch frame:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start (clock limit+1) ->
saved_pair_words QG.entry_call start (clock limit+1) ->
launched_pair start limit scratch frame ->
w2n scratch<=scratchEnd /\ aligned 3 scratch /\ safe_frame_mark scratch frame.
Proof.
intros M Base Prior Pairs Launch.
destruct(launch_capture _ _ _ _ (proj1 M) Launch) as (old & (tail & At) & Old & Sp & Fp).
destruct(consumer_arenas start old (DecCall sk One(strlit "scratch_mark")[]tail)(clock limit+1) M Base Prior Pairs eq_refl At ltac:(lia))
as (hp & fp & sp & (_ & FG & SG) & _ & _ & Low & Ord & End & _ & Al & Align).
rewrite Sp in SG;injection SG as <-;rewrite Fp in FG;injection FG as <-.
exact(conj End(conj Align(conj Low(conj Ord Al)))).
Qed.
End QHe.

Module QSG.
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
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox QFQ Qca.
Lemma mapped_handler_root {F}(s t:state 64 F) ev rec err ret:
mapped s ->empty_word s ->singleton_root s ev rec ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|unfold gas_cell;rewrite Safe;[exact Tag|split]]].
- intros j J Eq;apply(f_equal w2n) in Eq;destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !frame_address in Eq by lia;lia.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.
Lemma startup_tail_root {F}(s t:state 64 F) ev rec ret:singleton_root s ev rec ->
evaluate(startup_tail,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros(E & R & Tag) Run;destruct(startup_tail_writes s t rec ret R Run) as(G & [Eq|(_ & Keep)]);
unfold singleton_root;rewrite G;split;[exact E|split;[exact R|]|exact E|split;[exact R|]];unfold gas_cell.
- rewrite Eq;exact Tag.
- rewrite Keep;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QSG.

Module QaN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qvp Qs2 Qex QJ Qac Qag QN QT QaB Qa4 QaL QaU Qcu.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition prologue_call:prog 64:=
Call(Some(Some(Local,strlit "done"),Some(strlit "EvmErr",(strlit "err",startup_catch))))
(strlit "frame_prologue") [].
Local Example start_body_shape:
start_body=Dec(strlit "err")One(Const(n2w 0))
(Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail)).
Proof. reflexivity. Qed.

Local Example prologue_decl:
FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.

Definition frame_start_prologue_entry {F}(s:state 64 F):state 64 F:=
set_locals FEMPTY(dec_clock s).

Theorem frame_start_reaches_prologue {F}(s:state 64 F):
code s=guest_table ->clock s<>0 ->
reached start_body s prologue(frame_start_prologue_entry s).
Proof.
intros Code Tick.
set(bound:=set_var(strlit "err")(ValWord(n2w 0))s).
set(at_call:=set_var(strlit "done")(ValWord(n2w 0))bound).
unfold frame_start_prologue_entry.
change(set_locals FEMPTY(dec_clock s))with(set_locals FEMPTY(dec_clock at_call)).
assert(Enter:QJ.entry_call at_call(strlit "frame_prologue")[]prologue FEMPTY One).
{ exists [];split;[reflexivity|split;[|exact Tick]].
unfold lookup_code;change(code at_call)with(code s);rewrite Code,prologue_decl.
lazymatch goal with |-context[bool_decide ?P]=>
assert(Shape:bool_decide P=true)by(apply bool_decide_spec;constructor)
end;rewrite Shape;reflexivity. }
refine(reached_child _ _ prologue_call at_call _ _ _ (called_run _ _ _ _ _ _ _ Enter)).
refine(reached_child _ _ (Seq prologue_call startup_tail) at_call _ _ _
(seq_left_run _ _ _)).
refine(reached_child _ _ (Dec(strlit "done")One(Const(n2w 0))(Seq prologue_call startup_tail))
bound _ _ _ _);[|eapply dec_run;reflexivity].
rewrite start_body_shape.
refine(reached_child _ _ _ s _ _ (reached_root _ _) _).
eapply dec_run;reflexivity.
Qed.

Theorem reached_frame_start_path {F} (s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
exists (entry z before last:state 64 F),state_frame entry=state_frame s /\code entry=guest_table /\
reached (function_body guestFn_frame_start) s prologue entry /\
((exists v,evaluate(prologue,entry)=(Some(panSem.Return v),z) /\memory_globals before=memory_globals z) \/
(exists err (handler:state 64 F),evaluate(prologue,entry)=(Some(panSem.Exception (strlit "EvmErr") err),z) /\
FLOOKUP(locals handler)(strlit "err")=Some err /\state_frame handler=state_frame z /\code handler=guest_table /\evaluate(startup_catch,handler)=(None,before))) /\
evaluate(startup_tail,before)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros C E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (err & z1 & V & B1 & ->);injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (done & last & V & B2 & ->);injection V as <-.
rewrite evaluate_eqn in B2;cbn [evaluate_body] in B2;rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(?call,?st)]=>rewrite(evaluate_eqn call st) in B2 end.
cbn [evaluate_body extra.OPT_MMAP] in B2;unfold lookup_code in B2;cbn [set_var set_locals code] in B2.
assert(Fn:FLOOKUP guest_table(strlit "frame_prologue")=Some([],(prologue,One))) by (vm_compute;reflexivity).
rewrite C,Fn in B2.
destruct(_ && _)%bool in B2;[|discriminate B2].
destruct(clock _=?0) eqn:Tick in B2;[discriminate B2|].
apply N.eqb_neq in Tick.
change(clock s<>0)in Tick.
rewrite fix_clock_evaluate in B2.
lazymatch type of B2 with context[evaluate(prologue,?st)]=>set(entry:=st) in B2 end.
assert(At:reached (function_body guestFn_frame_start) s prologue entry).
{ exact(frame_start_reaches_prologue s C Tick). }
destruct(evaluate(prologue,entry)) as [r z] eqn:Run in B2.
destruct r as [res|];[destruct res|];try discriminate B2.
all:try (lazymatch type of B2 with context[if bool_decide (?tag=strlit "EvmErr") then _ else _] => destruct(bool_decide(tag=strlit "EvmErr")) eqn:Tag in B2;[apply bool_decide_spec in Tag;subst tag|discriminate B2] end).
all:repeat match type of B2 with context[match FLOOKUP ?m ?k with _=>_ end] =>destruct(FLOOKUP m k) in B2;try discriminate B2 end.
all:repeat match type of B2 with context[if ?b then _ else _]=>destruct b in B2;try discriminate B2 end.
all:try solve[lazymatch type of B2 with evaluate(_,?before)=_=>exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[left;exists v;auto|auto]]] ] end].
lazymatch type of B2 with context[evaluate(?p,?st)]=>set(handler:=st) in B2;change p with startup_catch in B2 end.
destruct(evaluate(startup_catch,handler)) as [[o|] before] eqn:Catch in B2.
- injection B2 as -> _;exact(False_rect _ (falls_through_sound startup_catch eq_refl _ _ _ Catch)).
- exists entry,z,before,last;split;[reflexivity|split;[exact C|split;[exact At|split;[right|auto]]]].
exists v,handler;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[|exact Catch]]]].
exact(eq_trans (evaluate_code_invariant _ _ _ _ Run) C).
Qed.
End QaN5.

Module Qcj.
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
Local Opaque evaluate guest_table.
 
Definition normal_end {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue.
Fixpoint keeps_local(key:varname)(p:prog 64):bool:=match p with
| Assign Local x _|Primitive x _ _|ShMemLoad _ Local x _=>negb(bool_decide(key=x))
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>keeps_local key b
| Seq a b|If _ a b=>keeps_local key a && keeps_local key b
| Call(Some(d,h))_ _=>(match d with Some(Local,x)=>negb(bool_decide(key=x)) | _=>true end) &&
(match h with Some(_,(ev,b))=>negb(bool_decide(key=ev)) && keeps_local key b | None=>true end)
| _=>true end.
Fixpoint no_return(p:prog 64):bool:=match p with
| panLang.Return _|Call None _ _=>false
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>no_return b
| Seq a b|If _ a b=>no_return a && no_return b
| Call(Some(_,h))_ _=>match h with Some(_,(_,b))=>no_return b | None=>true end
| _=>true end.
Lemma res_var_lookup(m:fmap varname(v 64)) x o k:FLOOKUP(res_var m(x,o))k=if decide(x=k) then o else FLOOKUP m k.
Proof. destruct o as[w|];cbn [res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide(x=k));reflexivity. Qed.
Lemma restore_key {F}(st u:state 64 F) x key:(x<>key ->FLOOKUP(locals u)key=FLOOKUP(locals st)key) ->
FLOOKUP(res_var(locals u)(x,FLOOKUP(locals st)x))key=FLOOKUP(locals st)key.
Proof. intros H;rewrite res_var_lookup;destruct(decide(x=key))as[<-|D];[reflexivity|exact(H D)]. Qed.
Lemma set_var_key {F}(s:state 64 F) x v key:x<>key ->FLOOKUP(locals(set_var x v s))key=FLOOKUP(locals s)key.
Proof. intros D;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=key));[contradiction|reflexivity]. Qed.
Lemma neq_of_negb(key x:varname):negb(bool_decide(key=x))=true ->x<>key.
Proof. intros N E;subst;rewrite(proj2(bool_decide_spec(key=key))eq_refl)in N;discriminate N. Qed.
Theorem keeps_local_sound {F} key(x:prog 64*state 64 F):keeps_local key(fst x)=true ->
forall r t,evaluate x=(r,t) ->normal_end r ->FLOOKUP(locals t)key=FLOOKUP(locals(snd x))key.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E N.
assert(Desc:forall q u,child_run p st q u ->keeps_local key q=true ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->
FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros q u Step Kq rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [keeps_local] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
-   destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B N);exact(set_var_key st x val key D).
-   destruct(eval st e);[|injection E as <- <-;reflexivity];destruct(is_valid_value _ _ _ _);injection E as <- <-;[|reflexivity].
destruct vk;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
-   destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;reflexivity];destruct(pan_primop _ _);[|injection E as <- <-;reflexivity].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(set_var_key st x _ key(neq_of_negb _ _ K))|reflexivity].
-   apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L N).
+ rewrite(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E N);exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L(or_introl eq_refl)).
-   apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E N)|exact(Desc _ _ Step K2 _ _ E N)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_introl eq_refl)))];
try solve[rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E N);
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_intror(or_intror eq_refl)))].
+ rewrite(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E N).
exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B(or_introl eq_refl)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|reflexivity].
apply Bool.andb_true_iff in K as(K1 & _);exact(set_var_key _ name _ key(neq_of_negb _ _ K1)).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
apply Bool.andb_true_iff in K as(_ & Kh);apply Bool.andb_true_iff in Kh as(Ke & Kb).
rewrite(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kb _ _ E N).
exact(set_var_key _ binding _ key(neq_of_negb _ _ Ke)).
-   destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-;cbn [set_locals locals].
apply restore_key;intros D;rewrite(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail N).
exact(set_var_key _ x val key D).
-   destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;reflexivity].
destruct(lookup_kvar Local x st)as[[[old]| | ]|];try solve[injection E as <- <-;reflexivity].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[reflexivity|destruct N as[D|[D|D]];discriminate D|exact(set_var_key _ x _ key(neq_of_negb _ _ K))].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
Theorem no_return_sound {F}(x:prog 64*state 64 F):no_return(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(panSem.Return v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->no_return q=true ->forall v,evaluate(q,u)<>(Some(panSem.Return w),v)).
{ intros q u Step Kq v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)Kq _ _ Ev w eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [no_return] in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ E)|exact(Desc _ _ Step K2 _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ E)];
injection E as -> _;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct o as[[dst h]|];[|discriminate K].
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate E.
+ destruct(negb _)in E;[discriminate E|].
destruct dst as[[k name]|];[destruct(is_valid_value _ _ _ _)in E|];discriminate E.
+ destruct h as[[label[binding body]]|];[|discriminate E].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|discriminate E].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V].
apply bool_decide_spec in T;exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try discriminate E.
destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ Tail).
Qed.
End Qcj.

Module QtT.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbK Qaf Qno Qbo Qbc.
Open Scope N_scope.
 
Definition clocked_writes_separate {F} root (start:state 64 F) addr cut:=
(forall e value s dst v,reached root start (Store e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->
eval s value=Some v ->misses_words addr dst (flatten v)) /\
(forall e value s dst,reached root start (StoreByte e value) s ->cut<=clock s ->eval s e=Some(ValWord dst) ->addr<>byte_align dst).


Section Clocked.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64) (cut:N).
Hypothesis Code:code start=guest_table.
Hypothesis Layout:clocked_writes_separate root start addr cut.
Lemma leaf_layout cmd st:reached root start cmd st ->cut<=clock st ->(forall q u,~child_run cmd st q u) ->
table_writes_separate cmd st addr.
Proof.
intros Reach Cst Leaf;split.
- intros e value s dst v R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj1 Layout e value s dst v Reach Cst).
- intros e value s dst R;destruct(reach_first _ _ _ _ R)as[(-> & ->)|(q & u & Step & _)];[|exfalso;exact(Leaf _ _ Step)].
exact(proj2 Layout e value s dst Reach Cst).
Qed.
Ltac clk:=cbn [clock set_var set_locals dec_clock set_clock set_memory set_globals set_kvar set_global empty_locals] in *;lia.
Lemma clocked_run_cell (x:prog 64*state 64 F):
reached root start (fst x)(snd x) ->checked_writes (fst x)=true ->
forall r t,evaluate x=(r,t) ->cut<=clock t ->memory t addr=memory(snd x) addr.
Proof.
induction x as [[p st] IH] using (well_founded_induction eval_lt_wf);cbn [fst snd];intros Reach Q r t E Cut.
pose proof(path_code _ _ Code _ _ Reach) as Cs.
pose proof(evaluate_clock _ _ _ _ E) as Ct.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->cut<=clock v ->memory v addr=memory u addr).
{ intros q u Step;exact(IH (q,u) (child_decreases _ _ _ _ Step)
(reached_child _ _ _ _ _ _ Reach Step) (checked_child _ _ _ _ Step Cs Q)). }
clear IH.
assert(Cst:cut<=clock st) by lia.
destruct p;try solve [exact(f_equal (fun m=>m addr) (shared_store_memory _ _ _ _ _ _ E))|
exact(f_equal (fun m=>m addr) (shared_read_memory _ _ _ _ _ _ _ E))|
lazymatch type of Reach with reached _ _ ?cmd _=>exact(proj1 (separated_stores cmd st addr (leaf_layout cmd st Reach Cst ltac:(intros ? ? Step;inversion Step))) cmd eq_refl _ _ _ (reached_root _ _) E) end|
exact(proj2 (separated_stores _ st addr (leaf_layout _ st Reach Cst ltac:(intros ? ? Step;inversion Step))) _ _ eq_refl _ _ _ (reached_root _ _) E)|discriminate Q].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Q;
apply bool_decide_spec in Q;subst;exact(f_equal (fun m=>m addr) (zero_output_memory _ _ _ _ _ _ _ E)) end.
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve [repeat first [solve[injection E as <- <-;reflexivity]|match type of E with context [match ?x with _=>_ end]=>destruct x in E end];
injection E as <- <-;destruct v;reflexivity].
- destruct(eval st e) as [val|] eqn:V;[|injection E as <- <-;reflexivity];destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|injection E as <- <-;reflexivity].
destruct(evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;exact(Desc _ _ (dec_run _ _ _ _ _ _ V S) _ _ B ltac:(clk)).
- destruct(evaluate(p1,st)) as [o u] eqn:L;pose proof(Desc _ _ (seq_left_run p1 p2 st) _ _ L) as D.
destruct o;[injection E as <- <-;exact(D Cut)|].
pose proof(evaluate_clock _ _ _ _ E) as Cr.
rewrite(Desc _ _ (seq_right_run _ _ _ _ L) _ _ E Cut);exact(D ltac:(lia)).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
pose proof(branch_run _ p1 p2 _ _ G) as Step;destruct(negb _);exact(Desc _ _ Step _ _ E Cut).
- destruct(eval st e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;reflexivity].
destruct(negb _) eqn:Z;[|injection E as <- <-;reflexivity].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st)) as [o u] eqn:B.
pose proof(Desc _ _ (while_body_run _ _ _ _ G Nz C) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D Cut)].
all:pose proof(evaluate_clock _ _ _ _ E) as Cr.
all:refine(eq_trans (Desc _ _ (while_next_run _ _ _ _ _ _ G Nz C B _) _ _ E Cut) (D ltac:(lia)));auto.
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o1 u] eqn:B;pose proof(Desc _ _ (called_run o _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o1 as [[| | | |val|tag exn|event]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
+ destruct(negb _) in E;[injection E as <- <-;exact(D ltac:(clk))|].
destruct o as [[[[k name]|] handler]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;destruct k;exact(D ltac:(clk)).
+ destruct o as [[dst [[label [key body]]|]]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(D ltac:(clk))].
destruct(FLOOKUP(eshapes st)tag) as [shape|] eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact(D ltac:(clk))].
apply Bool.andb_true_iff in Ok as [T V];apply bool_decide_spec in T.
pose proof(evaluate_clock _ _ _ _ E) as Cr.
exact(eq_trans(Desc _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V) _ _ E Cut) (D ltac:(clk))).
- destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;reflexivity].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;reflexivity].
destruct(clock st=?0) eqn:C;[injection E as <- <-;reflexivity|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l b ls sh) by (exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:B;pose proof(Desc _ _ (bound_run _ _ _ _ _ _ _ _ _ Entry) _ _ B) as D.
destruct o as [[]|];try solve[injection E as <- <-;exact(D ltac:(clk))].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(D ltac:(clk))];apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
pose proof(evaluate_clock _ _ _ _ Tail) as Cr.
exact(eq_trans(Desc _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T) _ _ Tail ltac:(clk)) (D ltac:(clk))).
Qed.
End Clocked.


 
End QtT.

Module Qp0.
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
Import QT QN QU QQ QZ QY Quv Qaq Qc6 QaW Qhe QaU QbM QgV.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Inductive cont_chain {F}(s:state 64 F)(base:word 64)(floor:N):word 64->Prop:=
| chain_base:cont_chain s base floor base
| chain_link rec parent prev kind:floor<=w2n rec ->w2n rec+104<=scratchEnd ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->frame_record parent ->floor<=w2n parent ->cont_chain s base floor prev ->cont_chain s base floor rec.
 


Lemma record_cell_above (rec:word 64) floor off:floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
floor<=w2n(rec+n2w off)%w.
Proof.
intros Lo Hi Off;rewrite frame_slot_offset;[lia|].
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma record_cell_frame {F}(s t:state 64 F) floor (rec:word 64) off:
(forall a,floor<=w2n a ->memory t a=memory s a) ->floor<=w2n rec ->w2n rec+104<=scratchEnd ->off<=16 ->
gas_cell t rec off=gas_cell s rec off.
Proof. intros Keep Lo Hi Off;unfold gas_cell;apply Keep;exact(record_cell_above rec floor off Lo Hi Off). Qed.
 
Lemma chain_frame {F}(s t:state 64 F) base floor rec:
(forall a,floor<=w2n a ->memory t a=memory s a) ->cont_chain s base floor rec ->cont_chain t base floor rec.
Proof.
intros Keep Chain;induction Chain as[|rec parent prev kind Lo Hi P V K Nz Fr Fl _ IH];[apply chain_base|].
apply(chain_link t base floor rec parent prev kind Lo Hi);try assumption;
rewrite(record_cell_frame s t floor rec);try assumption;lia.
Qed.




 


 


Lemma global_assign_effect {F} k e(s t:state 64 F):evaluate(Assign Global k e,s)=(None,t) ->
exists v,eval s e=Some v /\t=set_global k v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(is_valid_value _ _ _ _);[|discriminate];intro E;injection E as <-;exists v;split;reflexivity.
Qed.
 
Definition finish_pop_ev:prog 64:=Assign Global(strlit "ev")(Var Local(strlit "parent")).
Definition finish_pop_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(increment(strlit "rec")(n2w 8))).
Definition is_finish_pop(x y:prog 64):bool:=match x,y with
| Assign Global k(Var Local p),Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c])))_=>
bool_decide(k=strlit "ev") && bool_decide(p=strlit "parent") && bool_decide(k'=strlit "cur_cont") &&
bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
| _,_=>false end.
Fixpoint pops_at(p:prog 64):bool:=match p with
| Seq x y=>is_finish_pop x y || pops_at x || pops_at y
| If _ x y=>pops_at x || pops_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>pops_at x
| _=>false end.




 
Lemma frame_open_child_record {F}(s t:state 64 F) fp sp ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & P & Body & _).
destruct(scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ ret eq_refl)) Body)
as(vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code] in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(frame_new_record entry u fp sp value C Fp Sp Low Order Hi New)as(child & -> & Record & Gap).
exists child;split;[|exact(conj Record Gap)].
eapply(returns_binding_sound _ _ checked_open_return);[|exact Tail];unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
 
Lemma frame_open_push_effect {F}(s t:state 64 F) parent prev kind msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists (child rec:word 64),ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\w2n rec+104<=w2n child /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 0=panSem.Word parent /\gas_cell t rec 8=panSem.Word prev /\gas_cell t rec 16=panSem.Word kind /\
(forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_disjoint_memory s t parent kind msg fp sp len gas bank ret M Ev(ex_intro _ prev Cc)K Msg Fp Sp Order Place Room Len Fit Gas Bank Run)
as(child & Keep & -> & Evt & Gap & _ & _ & _ & (rec & Rt & Below)).
destruct(frame_open_child_record s t fp sp _ (proj1 M) Fp Sp Low Order Hi Run)as(child' & E' & Record & _);injection E' as <-.
destruct(frame_open_saved_link s t parent prev kind msg _ (proj1 M) Ev Cc K Msg Run)as(child' & rec' & _ & _ & Rt' & L0 & L8 & L16 & _).
rewrite Rt in Rt';injection Rt' as <-.
exists child,rec;split;[reflexivity|split;[exact Record|split;[exact Gap|split;[exact Below|split;[exact Evt|split;[exact Rt|]]]]]].
split;[unfold gas_cell;rewrite(proj1 WORD_ADD_0 rec);exact L0|split;[exact L8|split;[exact L16|exact(Keep Empty)]]].
Qed.
 


 
End Qp0.

Module Qjq.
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
Import QT QN QU QQ QZ QY Quv Qaq Qc6 QbM Qp0 QbK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Inductive framed_chain {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| framed_base ev:w2n base+104<=w2n ev ->frame_record ev ->gas_cell s base 16=panSem.Word(n2w 0) ->framed_chain s base base ev
| framed_link rec ev parent prev kind:w2n rec+104<=w2n ev ->frame_record ev ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
kind<>n2w 0 ->w2n ev+280<=w2n prev ->framed_chain s base prev parent ->framed_chain s base rec ev.
Definition stack_placement {F}(s:state 64 F) base oev ocont rec ev:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
framed_chain s base rec ev /\gas_cell s base 0=panSem.Word oev /\gas_cell s base 8=panSem.Word ocont.
 
Definition stack_cells(rec ev a:word 64):=w2n rec<=w2n a<w2n rec+24 \/w2n ev+280<=w2n a.
Lemma framed_top {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n rec+104<=w2n ev /\frame_record ev.
Proof. intros[ev' B R _|rec' ev' parent prev kind B R _ _ _ _ _ _];exact(conj B R). Qed.
Lemma frame_record_room ev:frame_record ev ->w2n ev+280<=scratchEnd /\scratchStart<=w2n ev.
Proof. intros(Lo & Hi & _);lia. Qed.
Lemma cell_offset(rec ev:word 64) k:frame_record ev ->w2n rec+104<=w2n ev ->k<=104 ->w2n(rec+n2w k)%w=w2n rec+k.
Proof.
intros R B K;destruct(frame_record_room ev R)as(Hi & _);apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma framed_base_above {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->rec=base \/w2n ev+280<=w2n base.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[left;reflexivity|right].
destruct IH as[<-|Far];[lia|destruct(framed_top s base prev parent Tail)as(Bp & _);lia].
Qed.
Lemma framed_base_room {F}(s:state 64 F) base rec ev:framed_chain s base rec ev ->w2n base+104<=scratchEnd.
Proof.
intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[|exact IH].
destruct(frame_record_room ev R);lia.
Qed.
Lemma base_offset {F}(s:state 64 F) base rec ev k:framed_chain s base rec ev ->k<=104 ->w2n(base+n2w k)%w=w2n base+k.
Proof.
intros Chain Kk;pose proof(framed_base_room s base rec ev Chain)as Hi;apply frame_slot_offset.
unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia.
Qed.




 


 
Theorem stack_base_push {F}(s t:state 64 F) oev ocont msg fp sp len gas bank ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) ->
has_word s(strlit "kind")(n2w 0) ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child /\w2n child+280<=w2n sp /\stack_placement t rec oev ocont rec child.
Proof.
intros M Ev Cc K Msg Fp Sp Low Order Hi Place Room Len Fit Gas Bank Empty Run.
destruct(frame_open_push_effect s t oev ocont(n2w 0)msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order Hi
Place Room Len Fit Gas Bank Empty Run)as(child & rec & -> & Record & Gap & Below & Evt & Rt & L0 & L8 & L16 & _).
exists child,rec;split;[reflexivity|split;[exact Gap|]].
exact(conj Evt(conj Rt(conj(framed_base t rec child Below Record L16)(conj L0 L8)))).
Qed.
 


 
Definition exit_ev:prog 64:=Assign Global(strlit "ev")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 0)])).
Definition exit_cont:prog 64:=Assign Global(strlit "cur_cont")(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 8)])).
Definition is_frames_exit(x y:prog 64):bool:=match x,y with
| Assign Global k(panLang.Load One(Op asm.Add[Var Global c;panLang.Const z])),
Seq(Assign Global k'(panLang.Load One(Op asm.Add[Var Global c';panLang.Const e])))_=>
bool_decide(k=strlit "ev") && bool_decide(c=strlit "cur_cont") && bool_decide(z=n2w 0) &&
bool_decide(k'=strlit "cur_cont") && bool_decide(c'=strlit "cur_cont") && bool_decide(e=n2w 8)
| _,_=>false end.
Fixpoint exits_at(p:prog 64):bool:=match p with
| Seq x y=>is_frames_exit x y || exits_at x || exits_at y
| If _ x y=>exits_at x || exits_at y
| While _ x|Dec _ _ _ x|DecCall _ _ _ _ x=>exits_at x
| _=>false end.


Lemma global_increment_eval {F}(s:state 64 F) k w step:FLOOKUP(globals s)k=Some(ValWord w) ->
eval s(Op asm.Add[Var Global k;panLang.Const step])=Some(ValWord(w+step)%w).
Proof.
intro H;cbn [eval extra.OPT_MMAP];rewrite H.
change(Some(ValWord(w+(step+n2w 0))%w)=Some(ValWord(w+step)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem stack_exit {F}(u u1 u2:state 64 F) base oev ocont rec ev:
stack_placement u base oev ocont rec ev ->gas_cell u rec 16=panSem.Word(n2w 0) ->
evaluate(exit_ev,u)=(None,u1) ->evaluate(exit_cont,u1)=(None,u2) ->
rec=base /\FLOOKUP(globals u2)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u2)(strlit "cur_cont")=Some(ValWord ocont) /\
memory u2=memory u.
Proof.
intros(Ev & Cc & Chain & O0 & O8)K E1 E2.
assert(Rb:rec=base).
{ destruct Chain as[|rec' ev' parent prev kind _ _ _ _ K' Nz _ _];[reflexivity|rewrite K' in K;injection K as ->;contradiction]. }
subst rec.
destruct(global_assign_effect _ _ _ _ E1)as(v1 & V1 & ->).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 0) Cc) V1)as(w1 & -> & M1).
change(gas_cell u base 0=panSem.Word w1)in M1;rewrite O0 in M1;injection M1 as <-.
destruct(global_assign_effect _ _ _ _ E2)as(v2 & V2 & ->).
assert(Cc1:FLOOKUP(globals(set_global(strlit "ev")(ValWord oev)u))(strlit "cur_cont")=Some(ValWord base))
by(cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact Cc).
destruct(load_scalar_word _ _ _ _ (global_increment_eval _ _ _ (n2w 8) Cc1) V2)as(w2 & -> & M2).
change(gas_cell u base 8=panSem.Word w2)in M2;rewrite O8 in M2;injection M2 as <-.
split;[reflexivity|];cbn [set_global set_globals globals memory];rewrite !FLOOKUP_UPDATE;cbn.
exact(conj eq_refl(conj eq_refl eq_refl)).
Qed.
 
Lemma store_effect {F} a e(s t:state 64 F):evaluate(panLang.Store a e,s)=(None,t) ->
exists dst v m,eval s a=Some(ValWord dst) /\eval s e=Some v /\mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s a)as[[[dst]| |]|];try discriminate;destruct(eval s e)as[v|];try discriminate.
destruct(mem_stores _ _ _ _)as[m|]eqn:S;[|discriminate];intro E;injection E as <-.
exists dst,v,m;repeat split;assumption.
Qed.
End Qjq.

Module QcO.
Import Base Classical.
Import words.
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
Import QN QJ QbK Qaf Qbo Qah QtT Qaa QZ QY Qaq Qp0 Qjq.
Open Scope N_scope.
 
Definition frame_specials:list funname:=map strlit["frame_open";"finish_child";"run_frames";"process_message";"process_create_message"].
Fixpoint callees(p:prog 64):list funname:=match p with
| Seq a b|If _ a b=>callees a++callees b
| While _ b|Dec _ _ _ b=>callees b
| DecCall _ _ f _ b=>f::callees b
| panLang.Call(Some(_,Some(_,(_,b))))f _=>f::callees b
| panLang.Call _ f _=>[f]
| _=>[] end.
Definition body_named(f:funname):prog 64:=match List.find(fun x=>bool_decide(fst x=f))(functions guestAst)with
| Some(_,(_,(b,_)))=>b | None=>panLang.Skip end.
Fixpoint call_closure(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>
match todo with []=>seen|f::r=>if existsb(fun g=>bool_decide(g=f))seen then call_closure n seen r
else call_closure n(f::seen)(callees(body_named f)++r)end end.
Definition reaches_special(f:funname):bool:=
existsb(fun g=>existsb(fun h=>bool_decide(g=h))frame_specials)(call_closure 5000 [] [f]).
Definition neutral_names:list funname:=Eval vm_compute in
List.filter(fun f=>negb(reaches_special f))(map fst(functions guestAst)).
Definition neutral(f:funname):bool:=existsb(fun g=>bool_decide(g=f))neutral_names.
Example neutral_frame_globals:
List.forallb(Qah.entry_ok(strlit "ev")neutral)(functions guestAst)=true /\
List.forallb(Qah.entry_ok(strlit "cur_cont")neutral)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Section Neutral.
Context {F:Type}.
 
Lemma neutral_reached_globals(st:state 64 F) f args pc ls sh p u:
code st=guest_table ->neutral f=true ->QJ.entry_call st f args pc ls sh ->
reached pc(set_locals ls(dec_clock st))p u ->
FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals st)(strlit "ev") /\
FLOOKUP(globals u)(strlit "cur_cont")=FLOOKUP(globals st)(strlit "cur_cont").
Proof.
intros C N Entry Path;destruct neutral_frame_globals as(Gev & Gcc).
split;[exact(proj2(reached_keeps_key(strlit "ev")neutral Gev pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "ev")neutral Gev st f args pc ls sh C Entry N)Path))|
exact(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc pc(set_locals ls(dec_clock st))p u C(allowed_callee(strlit "cur_cont")neutral Gcc st f args pc ls sh C Entry N)Path))].
Qed.
 


End Neutral.
 
Lemma frame_words_miss(ev a:word 64) k ws:frame_record ev ->k+8*N.of_nat(length ws)<=280 ->
(w2n a<w2n ev \/w2n ev+280<=w2n a) ->misses_words a(ev+n2w k)%w ws.
Proof.
intros R;destruct(frame_record_room ev R)as(Hi & Lo);revert k;induction ws as[|w ws IH];intros k Fit Out;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite frame_slot_offset in Eq;
[|unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia];lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;[lia|exact Out].
Qed.
End QcO.

Module QlW.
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
 
Fixpoint body_decls(p:prog 64):list(varname*shape):=match p with
| Dec v sh _ b=>(v,sh)::body_decls b
| DecCall v sh _ _ b=>(v,sh)::body_decls b
| Seq a b|If _ a b=>body_decls a++body_decls b
| While _ b=>body_decls b
| Call(Some(_,Some(_,(_,h))))_ _=>body_decls h
| _=>[] end.
Definition all_decls:list(varname*shape):=
List.concat(map(fun d=>fst(snd d)++body_decls(fst(snd(snd d))))(functions guestAst)).
Lemma guest_table_in f d:FLOOKUP guest_table f=Some d ->In(f,d)(functions guestAst).
Proof.
unfold guest_table at 1;rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros E;injection E as ->;apply ALOOKUP_In in L;apply List.in_rev in L;exact L.
Qed.
Lemma valid_local {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->exists w,FLOOKUP(locals s)x=Some w /\shape_of v=shape_of w.
Proof.
unfold is_valid_value,lookup_kvar;destruct(FLOOKUP(locals s)x)as[w|];[|discriminate].
intros S;exists w;split;[reflexivity|exact(proj1(bool_decide_spec _)S)].
Qed.
Lemma zip_shapes(ps:list(varname*shape))(args:list(v 64)) x v:
LIST_REL(fun p a=>snd p=shape_of a)ps args ->In(x,v)(ZIP(MAP fst ps,args)) ->In(x,shape_of v)ps.
Proof.
revert args;induction ps as[|[y sh]ps IH];intros args R I;inversion R;subst;[destruct I|].
cbn [MAP ZIP] in I;destruct I as[E|I];[injection E as <- <-;left;cbn in *;subst;reflexivity|right;exact(IH _ H3 I)].
Qed.
Section Good.
Variable good:varname->shape->bool.
Fixpoint decls_good(p:prog 64):bool:=match p with
| Dec v sh _ b=>good v sh && decls_good b
| DecCall v sh _ _ b=>good v sh && decls_good b
| Seq a b|If _ a b=>decls_good a && decls_good b
| While _ b=>decls_good b
| Call(Some(_,Some(_,(_,h))))_ _=>decls_good h
| _=>true end.
Definition function_good(d:funname*(list(varname*shape)*(prog 64*shape))):bool:=
decls_good(fst(snd(snd d))) && forallb(fun ps=>good(fst ps)(snd ps))(fst(snd d)).
Hypothesis guest_good:forallb function_good(functions guestAst)=true.
Lemma guest_function_good f d:FLOOKUP guest_table f=Some d ->function_good(f,d)=true.
Proof.
intros L;pose proof guest_good as All;rewrite forallb_forall in All;exact(All _(guest_table_in f d L)).
Qed.
Definition gl_map(m:fmap varname(v 64)):=forall x v,FLOOKUP m x=Some v ->good x(shape_of v)=true.
Definition good_locals {F}(s:state 64 F):=gl_map(locals s).
Lemma gl_empty:gl_map FEMPTY.
Proof. intros x v L;rewrite FLOOKUP_EMPTY in L;discriminate L. Qed.
Lemma gl_update m x v:gl_map m ->good x(shape_of v)=true ->gl_map(m |+ (x,v)).
Proof.
intros W S y w L;rewrite FLOOKUP_UPDATE in L;destruct(decide(x=y))as[<-|_];[injection L as <-;exact S|exact(W y w L)].
Qed.
Lemma gl_valid m x v w:gl_map m ->FLOOKUP m x=Some w ->shape_of v=shape_of w ->gl_map(m |+ (x,v)).
Proof. intros W L S;apply(gl_update m x v W);rewrite S;exact(W x w L). Qed.
Lemma gl_restore m x o:gl_map m ->(forall v,o=Some v ->good x(shape_of v)=true) ->gl_map(res_var m(x,o)).
Proof.
intros W O;destruct o as[v|];cbn [res_var].
- exact(gl_update m x v W(O v eq_refl)).
- intros y w L;rewrite DOMSUB_FLOOKUP_THM in L;destruct(decide(x=y));[discriminate L|exact(W y w L)].
Qed.
Lemma entry_good_locals {F}(s:state 64 F) f vs b ls rt:code s=guest_table ->
lookup_code(code s)f vs=Some(b,(ls,rt)) ->gl_map ls /\decls_good b=true.
Proof.
intros C L;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool eqn:Good in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
pose proof(guest_function_good f _ T)as Ok;unfold function_good in Ok;cbn [fst snd] in Ok.
apply Bool.andb_true_iff in Ok as(Body & Params);split;[|exact Body].
intros x v Lk;rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Lk;destruct(ALOOKUP _ x)as[w|]eqn:A;[injection Lk as ->|discriminate Lk].
apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof(zip_shapes ps vs x v Shapes A)as In_.
rewrite forallb_forall in Params;exact(Params _ In_).
Qed.
Local Opaque evaluate guest_table.
Lemma child_decls_good {F} p(s:state 64 F) q u:child_run p s q u ->code s=guest_table ->decls_good p=true ->decls_good q=true.
Proof.
intros Step C Q;destruct Step;cbn [decls_good] in Q;repeat match type of Q with(_ && _)%bool=true=>apply Bool.andb_true_iff in Q as[? Q]end;
try assumption;try(destruct(negb _);assumption);
try match goal with H:entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & L & _);exact(proj2(entry_good_locals _ _ vs _ _ _ C L))end.
Qed.
Ltac gl_close W:=first[exact W|exact gl_empty].
Lemma run_good_locals {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->decls_good(fst x)=true ->good_locals(snd x) ->
forall r t,evaluate x=(r,t) ->good_locals t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs Q W r t E.
assert(Desc:forall q u,child_run p st q u ->good_locals u ->forall rr v,evaluate(q,u)=(rr,v) ->good_locals v).
{ intros q u Step Wu;exact(IH(q,u)(child_decreases _ _ _ _ Step)
(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))(child_decls_good _ _ _ _ Step Cs Q)Wu). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;exact W.
-   cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(D & _).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;exact W].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;exact W].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Wd:good_locals(set_var x val st)).
{ apply(gl_update(locals st)x val W);rewrite <-S;exact D. }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)Wd _ _ B)as Du.
apply(gl_restore(locals u)x _ Du);intros w L;exact(W x w L).
-   destruct(eval st e)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct vk;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
-   destruct(OPT_MMAP _ _);[|injection E as <- <-;exact W].
destruct(pan_primop _ _)as[val|];[|injection E as <- <-;exact W].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|injection E as <- <-;exact W];injection E as <- <-.
destruct(valid_local _ _ _ Valid)as(w & L & Sh);exact(gl_valid _ _ _ _ W L Sh).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;exact W.
-   destruct(evaluate(p1,st))as[o u]eqn:L;pose proof(Desc _ _(seq_left_run p1 p2 st)W _ _ L)as D.
destruct o;[injection E as <- <-;exact D|exact(Desc _ _(seq_right_run _ _ _ _ L)D _ _ E)].
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step W _ _ E).
-   destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;exact W].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact W].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
pose proof(Desc _ _(while_body_run _ _ _ _ G Nz C)W _ _ B)as D.
destruct o as[[]|];try solve[injection E as <- <-;exact D].
all:refine(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B _)D _ _ E);auto.
- injection E as <- <-;exact W.
- injection E as <- <-;exact W.
-   destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls sh Cs L))as We.
destruct(evaluate(b,_))as[o1 u]eqn:B;pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
+ destruct(negb _)in E;[injection E as <- <-;exact D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[exact D|exact gl_empty|exact W]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|exact D].
destruct k;[|exact W].
destruct(valid_local _ _ _ Valid)as(w & Lw & Sh);exact(gl_valid _ _ _ _ W Lw Sh).
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;exact gl_empty].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact gl_empty].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;exact D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;exact D].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(valid_local _ _ _ V)as(w & Lw & Shw).
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)(gl_valid _ _ _ _ W Lw Shw)_ _ E).
-   cbn [decls_good] in Q;apply Bool.andb_true_iff in Q as(Dk & _).
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact W].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;exact W].
destruct(clock st=?0)eqn:C;[injection E as <- <-;exact gl_empty|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(proj1(entry_good_locals st f vs b ls rsh Cs L))as We.
destruct(evaluate(b,_))as[o u]eqn:B;pose proof(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)We _ _ B)as D.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;first[exact D|exact gl_empty]].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;exact D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
assert(Wk:good_locals(set_var x val(set_locals(locals st)u))).
{ apply(gl_update(locals st)x val W);rewrite S;exact Dk. }
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Wk _ _ Tail)as Dz.
apply(gl_restore(locals z)x _ Dz);intros w Lw;exact(W x w Lw).
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
-   destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact W].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lk;try solve[injection E as <- <-;exact W].
unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;first[exact W|exact gl_empty|(apply(gl_update(locals st)x _ W);exact(W x _ Lk))].
+ repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
try(unfold sh_mem_load in E);repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;
injection E as <- <-;gl_close W.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;injection E as <- <-;gl_close W.
- injection E as <- <-;exact W.
Qed.
 
Theorem reached_good_locals {F} root(start:state 64 F) p s:code start=guest_table ->decls_good root=true ->good_locals start ->
reached root start p s ->good_locals s /\decls_good p=true.
Proof.
intros C Q W Path;induction Path as[|p s q u Path IH Step];[exact(conj W Q)|].
destruct IH as(Ws & Qp);pose proof(path_code _ _ C _ _ Path)as Cs;split;[|exact(child_decls_good _ _ _ _ Step Cs Qp)].
destruct Step.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)x val Ws);rewrite <-H0;exact D.
- exact Ws.
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(Q1 & _);exact(run_good_locals(p,s)Cs Q1 Ws _ _ H).
- exact Ws.
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- destruct H as(vs & _ & L & _);exact(proj1(entry_good_locals s _ vs body ls rt Cs L)).
- exact Ws.
- exact(run_good_locals(p,dec_clock s)Cs Qp Ws _ _ H2).
- destruct(valid_local _ _ _ H3)as(w & Lw & Sh);exact(gl_valid _ _ _ _ Ws Lw Sh).
- cbn [decls_good] in Qp;apply Bool.andb_true_iff in Qp as(D & _).
apply(gl_update(locals s)key val Ws);rewrite H1;exact D.
Qed.
End Good.
End QlW.

Module QeT.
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
 
Definition evm_tag:mlstring:=strlit "EvmErr".
Fixpoint evm_free(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag))
| Dec _ _ _ b|While _ b=>evm_free allow b
| DecCall _ _ f _ b=>allow f && evm_free allow b
| Seq a b|If _ a b=>evm_free allow a && evm_free allow b
| Call c f _=>allow f && match c with Some(_,Some(_,(_,b)))=>evm_free allow b | _=>true end
| _=>true end.
Fixpoint raises_evm(p:prog 64):bool:=match p with
| Raise e _=>bool_decide(e=evm_tag)
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_evm b
| Seq a b|If _ a b=>raises_evm a || raises_evm b
| Call(Some(_,Some(_,(_,b)))) _ _=>raises_evm b
| _=>false end.
Definition evm_risky:list funname:=map strlit
["check_gas"; "charge_gas"; "charge_state_gas"; "stack_pop"; "stack_push"; "stack_push_word"; "stack_push_bool";
"charge_with_memory"; "require_not_static"; "op_add"; "op_mul"; "op_sub"; "op_div"; "op_sdiv"; "op_mod";
"op_smod"; "op_addmod"; "op_mulmod"; "op_exp"; "op_signextend"; "op_lt"; "op_gt"; "op_slt"; "op_sgt"; "op_eq";
"op_iszero"; "op_and"; "op_or"; "op_xor"; "op_not"; "op_byte"; "op_shl"; "op_shr"; "op_sar"; "op_clz";
"op_keccak"; "op_jump"; "op_jumpi"; "op_pc"; "op_gas"; "op_jumpdest"; "op_mstore"; "op_mstore8"; "op_mload";
"op_msize"; "op_mcopy"; "op_pop"; "op_push"; "op_dup"; "op_swap"; "decode_single"; "op_dupn"; "op_swapn";
"op_exchange"; "op_log"; "op_sload"; "op_sstore"; "op_tload"; "op_tstore"; "op_address"; "op_balance";
"op_origin"; "op_caller"; "op_callvalue"; "op_calldataload"; "op_calldatasize"; "copy_from_buffer";
"op_calldatacopy"; "op_codesize"; "op_codecopy"; "op_gasprice"; "op_extcodesize"; "op_extcodecopy";
"op_returndatasize"; "op_returndatacopy"; "op_extcodehash"; "op_selfbalance"; "op_basefee"; "op_blobhash";
"op_blobbasefee"; "op_blockhash"; "op_coinbase"; "op_timestamp"; "op_number"; "op_gaslimit"; "op_chainid";
"op_prevrandao"; "op_slotnum"; "op_return"; "op_revert"; "op_selfdestruct"; "set_delegation";
"prepare_dispatch"; "op_dispatch"; "frame_prologue"; "frame_start"; "finish_child"; "run_frames";
"start_child"; "depth0_prepare"; "process_message"; "create_finish"; "process_create_message";
"generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall";
"op_staticcall"; "process_message_call"; "pre_p256verify"; "pre_alt_bn128_add"; "pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check"; "pre_bls_g1_add"; "pre_bls_g1_msm"; "pre_bls_g2_add"; "pre_bls_g2_msm";
"pre_bls_pairing"; "pre_bls_map_fp_to_g1"; "pre_bls_map_fp2_to_g2"; "pre_kzg_point_evaluation"; "pre_identity";
"pre_sha256"; "pre_ecrecover"; "pre_ripemd160"; "pre_blake2f"; "pre_modexp"; "run_precompile";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition evm_quiet_fn(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))evm_risky).
Example evm_quiet_table:forallb(fun d=>negb(evm_quiet_fn(fst d)) || evm_free evm_quiet_fn(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma quiet_callee {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->evm_quiet_fn f=true ->
evm_free evm_quiet_fn b=true.
Proof.
intros C(vs & _ & L & _)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
pose proof evm_quiet_table as All;rewrite forallb_forall in All.
pose proof(All _(QlW.guest_table_in f _ T))as Ok;cbn [fst snd] in Ok;rewrite A in Ok;exact Ok.
Qed.
Theorem evm_free_sound {F}(x:prog 64*state 64 F):code(snd x)=guest_table ->evm_free evm_quiet_fn(fst x)=true ->
forall r t,evaluate x=(r,t) ->forall v,r<>Some(Exception evm_tag v).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros Cs K r t E w ->.
assert(Desc:forall q u,child_run p st q u ->evm_free evm_quiet_fn q=true ->forall x v,evaluate(q,u)<>(Some(Exception evm_tag x),v)).
{ intros q u Step Kq x v Ev;exact(IH(q,u)(child_decreases _ _ _ _ Step)(path_code _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step))Kq _ _ Ev x eq_refl). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E;cbn [evm_free] in K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
- destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as -> _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as -> _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+ exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1 & K2).
destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[v]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:v<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;try discriminate E;
try solve[exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))K _ _ E)];
injection E;intros;subst;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)K _ _ B).
+ exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))K _ _ E).
- apply Bool.andb_true_iff in K as(Kf & Kh).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls sh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;discriminate E].
destruct o as[[dst h]|].
+ destruct h as[[label[binding body]]|].
* destruct(bool_decide(tag=label))eqn:Tag.
-- apply bool_decide_spec in Tag;subst label.
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|discriminate E].
destruct(_ && _)%bool eqn:Ok in E;[|discriminate E].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)Kh _ _ E).
-- injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
* injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
+ injection E as Et _;subst tag;exact(Desc _ _(called_run _ _ _ _ _ _ _ Entry)Kb _ _ B).
- apply Bool.andb_true_iff in K as(Kf & Kq).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
pose proof(quiet_callee st f l b ls rsh Cs Entry Kf)as Kb.
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val|tag exn|]|];try discriminate E.
+ destruct(_ && _)%bool eqn:Shp;[|discriminate E];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as -> _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)Kq _ _ Tail).
+ injection E as Et _;subst tag;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Entry)Kb _ _ B).
- destruct(FLOOKUP(eshapes st)eid),(eval st e);try discriminate E;destruct(_ && _)%bool;[|discriminate E].
injection E as Eq _;subst eid;rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in K;discriminate K.
Qed.
End QeT.

Module QeM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qox Qow QeB Qr4 Qbt Qa4 QJ Qaf Qan QN Qah Qcm QY QaG Qex QeT.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem root_tag_action_from_exit {F} root(start:state 64 F)site f args ev rec:
code start=guest_table ->leaves_active f=true ->
(forall s body ls rt r t,reached root start site s ->
QJ.entry_call s f args body ls rt ->
singleton_root s ev rec ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
holds(word_points_to(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t)) ->
preserves_invocation root start(fun s=>root_credit s ev rec word_root_cap)site f args.
Proof.
intros Code Allowed Frame s body ls rt r t At Credit Enter Run Flow.
apply single_root_credit in Credit.
pose proof(path_code _ _ Code _ _ At)as SiteCode.
pose proof(Frame s body ls rt r t At Enter Credit Run Flow)as Tag.
assert(Keep:forall key,
List.forallb(entry_ok key leaves_active)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Closure.
exact(run_keeps_key _ _ Closure(body,set_locals ls(dec_clock s)) SiteCode
(allowed_callee _ _ Closure _ _ _ _ _ _ SiteCode Enter Allowed)r t Run). }
apply single_root_credit;destruct Credit as(Ev & Cur & _).
unfold singleton_root;rewrite(Keep _ (proj1 active_writer_table)),(Keep _ (proj2 active_writer_table)).
exact(conj Ev(conj Cur Tag)).
Qed.

Definition prologue_exit_tags {F}(en:state 64 F)ev rec:Prop:=
forall site f args,prologue_mutates f=true ->calls_here site f args ->
forall s body ls rt r t,reached prologue en site s ->
QJ.entry_call s f args body ls rt ->
singleton_root s ev rec ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
holds(word_points_to(rec+n2w 16)%w(panSem.Word(n2w 0)))(memory t).

Theorem prologue_actions_from_exit_tags {F}(en:state 64 F)ev rec:
code en=guest_table ->prologue_exit_tags en ev rec ->
prologue_actions en ev rec word_root_cap.
Proof.
intros Code Tags site f args Mut Here.
apply(root_tag_action_from_exit prologue en site f args ev rec Code);
[|exact(Tags site f args Mut Here)].
unfold prologue_mutates,prologue_writers in Mut;apply existsb_exists in Mut as(name & Seen & Same).
apply bool_decide_spec in Same;subst f.
destruct Seen as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

Lemma quiet_call_finishes_as_return {F}(s t:state 64 F) f args body ls rt r:
code s=guest_table ->evm_quiet_fn f=true ->
QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
exists ret,r=Some(panSem.Return ret).
Proof.
intros Code Quiet Enter Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
- exists ret;reflexivity.
- subst tag;exfalso.
pose proof(quiet_callee s f args body ls rt Code Enter Quiet)as Checked.
exact(evm_free_sound (body,set_locals ls(dec_clock s)) Code Checked _ _ Run payload eq_refl).
Qed.
End QeM.

Module QcP.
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
Import SourceSemantics Parameters.
Import Qak Qao.
Import Qah Qcm Qbo QbK Qbt Qan Qa4.
Import QeB Qr4 Qow QbS Qcl Qyv QmZ.
Import Qox QFQ Qca.
Import QSG QaN5.

Theorem reached_frame_start_mapped_root {F}(s t:state 64 F) ev rec ret:
mapped s ->empty_word s ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
(forall entry z r,reached (function_body guestFn_frame_start) s prologue entry ->
state_frame entry=state_frame s ->prologue_exit r ->evaluate(prologue,entry)=(r,z) ->singleton_root z ev rec) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->singleton_root t ev rec.
Proof.
intros M Em Gap Cells Pro Run;destruct(reached_frame_start_path _ _ _ (proj1 M) Run) as(en & z & before & last & Entry & C & At & Path & Tail & End).
apply(singleton_root_frame last t _ _ End), (startup_tail_root before last _ _ ret);[|exact Tail].
destruct Path as[(value & Body & Eq)|(exn & handler & Body & Err & Eq & Hcode & Catch)].
- exact(singleton_root_frame z before _ _ Eq (Pro en z (Some(panSem.Return value)) At Entry Logic.I Body)).
- pose proof(Pro en z (Some(Exception(strlit "EvmErr")exn)) At Entry eq_refl Body) as Credit.
destruct(caught_handler_body handler before exn Hcode Err Catch) as(err & ls & u & rv & _ & Local & Hand & Res).
set(st:=set_locals ls(dec_clock handler)) in Hand;assert(Hst:state_frame st=state_frame z) by exact Eq.
assert(Men:mapped en) by(split;[exact C|change(memaddrs(state_frame en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z) by exact(mapped_preserved _ _ _ _ Body Men).
assert(Mst:mapped st) by(split;[exact Hcode|change(memaddrs(state_frame st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en) by(change(empty_word(state_frame en));rewrite Entry;exact Em).
assert(Ez:empty_word z) by exact(global_word_after _ _ _ _ (strlit "evm_empty") Een Body).
assert(Est:empty_word st) by(change(empty_word(state_frame st));rewrite Hst;exact Ez).
apply(singleton_root_frame u before _ _ (f_equal (@memory_globals F) Res)).
exact(mapped_handler_root st u ev rec err rv Mst Est (singleton_root_frame z st _ _ (f_equal (@memory_globals F) Hst) Credit) Gap Cells Local Hand).
Qed.

Import QeM Qaa Qaq.

Local Lemma start_call_has_clock {F}(x y:state 64 F):
evaluate(Qcn.start_call,x)=(None,y) ->clock x<>0.
Proof.
intros Run Zero;rewrite evaluate_eqn in Run;cbn[Qcn.start_call evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[body[ls sh]]|]in Run;[|discriminate Run].
rewrite Zero in Run;discriminate Run.
Qed.




Import QfH.

Lemma reached_subrun_clock {F} root (start:state 64 F) p s r t outcome last:
reached root start p s ->evaluate(root,start)=(r,t) ->
evaluate(p,s)=(outcome,last) ->clock t<=clock last.
Proof.
intros Path Root Run.
assert(Bound:clock(snd(evaluate(root,start)))<=clock(snd(evaluate(p,s)))).
{ clear Root Run;induction Path;[reflexivity|].
exact(N.le_trans _ _ _ IHPath(child_exit_clock _ _ _ _ H)). }
rewrite Root,Run in Bound;exact Bound.
Qed.

Theorem reached_launch_with_returning_prologue input ctxt s0 k x y(s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)process_launch_tail x ->
evaluate(Qcn.start_call,x)=(None,y) ->memory_globals s=memory_globals y ->
(exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall en fin outcome ev rec,
reached QG.entry_call (set_clock k s0) prologue en ->
state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->
prologue_exit outcome ->clock y<=clock fin ->singleton_root fin ev rec) ->
root_structure s.
Proof.
intros D At Call End Prep Tags;set(start:=set_clock k s0)in *.
assert(Code:code start=guest_table)by(change(code s0=guest_table);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped x).
{ split;[exact(path_code _ _ Code _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(declaration_domain _ _ _ D)]. }
pose proof(installed_frame_words input ctxt s0 k QG.entry_call process_launch_tail x
(strlit "evm_empty")D At(or_introl eq_refl))as Em.
destruct Prep as(ev & rec & Root & Gap & Cells & Record & Floor).
pose proof(start_call_has_clock x y Call)as Tick.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)
as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & ->).
assert(Declaration:FLOOKUP guest_table(strlit "frame_start")=
Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(mapped_body x _ _ _ _ _ _ _ _ (proj1 M)Declaration L)as ->.
assert(En:QJ.entry_call x(strlit "frame_start")[](function_body guestFn_frame_start)ls sh).
{ exists [];exact(conj eq_refl(conj L Tick)). }
assert(Act:reached QG.entry_call start (function_body guestFn_frame_start)(set_locals ls(dec_clock x))).
{ refine(reached_child _ _ Qcn.start_call x _ _ _
(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
exists ev,rec;apply(singleton_root_frame z s ev rec End).
apply(reached_frame_start_mapped_root (set_locals ls(dec_clock x)) z ev rec ret M Em Gap Cells);
[|exact Body].
intros entry fin r Inside Frame Outcome Run.
assert(Fx:state_frame entry=state_frame x)by exact Frame.
pose proof(reached_trans _ _ _ _ _ _ Act Inside)as Real.
assert(Time:clock z<=clock fin).
{ exact(reached_subrun_clock _ _ _ _ _ _ _ _ Inside Body Run). }
exact(Tags entry fin r ev rec Real Fx Root Record Floor Gap Run Outcome Time).
Qed.
End QcP.

Module Qvu.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QeV QaO QbY QaR Qaf Qan QJ Qcl Qcn QN QG Qag.

Open Scope N_scope.

Theorem timed_driver_startup_cutoff {F}(start en:state 64 F):code start=guest_table ->
reached QG.entry_call start driver_body en ->
exists x y,clock en<clock x /\clock en+1<=clock y /\reached QG.entry_call start process_launch_tail x /\evaluate(start_call,x)=(None,y) /\
memory_globals en=memory_globals y.
Proof.
intros Code R;destruct driver_origins_checked as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P QG.entry_call start en driver_body Code eq_refl eq_refl R eq_refl) as(p & u & At & Edge & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Tick:clock u<>0) by(destruct Enter as(vs & A & L & T);exact T).
unfold driver_named in N;apply bool_decide_spec in N;subst f.
assert(I:invokes_driver p=true).
{ destruct p;cbn [calls_here] in Call;try contradiction;destruct Call as[-> _];reflexivity. }
destruct(reached_incoming _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I) as(q & v & Prev & Link & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
apply driver_tail_exact in T;subst q.
assert(S:u=v).
{ unfold driver_tail in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(reached_incoming _ _ _ D2 P2 QG.entry_call start v driver_tail Code eq_refl eq_refl Prev eq_refl) as(q & x & Init & Before & [T|(f & a & l & sh & Bad & _) ]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as Earlier.
apply start_tail_exact in T;subst q;unfold process_launch_tail in Before;inversion Before;subst.
exists x,v;split;[change(clock v-1<clock x);lia|].
split;[change(clock v-1+1<=clock v);lia|].
split;[exact Init|split;[assumption|reflexivity]].
Qed.
End Qvu.

Module QKf.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcP Qvi QeB Qbm Qcn QaT Qcl QG QJ QN QT Qaq Qox QbM Qca QeV QeM Qac Qex Qow Qvu.

Open Scope N_scope.







Theorem timed_launch_with_returning_prologue input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
(forall x,lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
exists ev rec,singleton_root x ev rec /\w2n rec+104<=w2n ev /\handler_frame_cells ev /\
frame_record ev /\scratchStart<=w2n rec) ->
(forall x en fin outcome ev rec,
lower<=clock x ->reached QG.entry_call start process_launch_tail x ->
reached QG.entry_call start prologue en ->state_frame en=state_frame x ->
singleton_root x ev rec ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->lower<=clock fin ->
singleton_root fin ev rec) ->
forall s,lower<=clock s+1 ->reached QG.entry_call start driver_body s ->root_structure s.
Proof.
intros D start Prepared Prologue s Cutoff At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct(timed_driver_startup_cutoff start s Code At)as(x & y & Before & After & Origin & Call & Same).
assert(Low:lower<=clock x)by lia.
exact(reached_launch_with_returning_prologue input ctxt s0 k x y s D Origin Call Same
(Prepared x Low Origin)
(fun en fin outcome ev rec P E R Fm S G Run End Time=>
Prologue x en fin outcome ev rec Low Origin P E R Fm S G Run End ltac:(lia))).
Qed.
End QKf.

Module QRC.
Import Base.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QeV Qaq Qai Qex Qac QJ Qcn Qow QeB QG QKf Qox.

Open Scope N_scope.

Definition timed_root_structure {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
forall s,lower<=clock s+1 ->reached QG.entry_call start driver_body s ->root_structure s.

Definition returning_prologue_roots {F}(start:state 64 F):Prop:=
forall lower,unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
forall launch en fin outcome ev rec,
lower<=clock launch ->reached QG.entry_call start process_launch_tail launch ->
reached QG.entry_call start prologue en ->state_frame en=state_frame launch ->
singleton_root launch ev rec ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(outcome,fin) ->prologue_exit outcome ->
lower<=clock fin ->singleton_root fin ev rec.
End QRC.

Module QNJ.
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
Import Q6M QRB QHL QasJ Q6a.
Import Q7E Q8Y QUT Qn7 QMH.
Import QoN Qbkc QbmN.
Import Q8F QOj.
Import QuP.
Import QaCT Qa5d QbmS QabV.
Import Qa81 QaPH Qzl Q0h Q9B Q3Q Q9C.
Import Q9P QbyY QAO QZ5 Qak Q8E Qoc Qn5.
Import QaF QU Qaa Qhi Qus QPN Qbs QcE QauA Qav.
Import QGN Qa82 QbcE Q93 QhP.
Import QY QbA QGC QG0 Qfv Qa5e Qam9 QFP QaiE Qaj Qat Qbei.
Import words.

Import Qbej Qba QaN QaF Qana Qtv QOZ.
Import QbF QtM Qvd Q67 QbE Qec QLf QPP QPW QbCJ QOj Qbz Qdl Q3h QbD QoN Qa7N.
Import Parameters.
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
Import Q6M QRB QHL QasJ Q6a.
Import Q7E Q8Y QUT Qn7 QMH.
Import QoN Qbkc QbmN.
Import Q8F QOj.
Import QuP.
Import QaCT Qa5d QbmS QabV.
Import Qa81 QaPH Qzl Q0h Q9B Q3Q Q9C.
Import Q9P QbyY QAO QZ5 Qak Q8E Qoc Qn5.
Import QaF QU Qaa Qhi Qus QPN Qbs QcE QauA Qav.
Import QGN Qa82 QbcE Q93 QhP.
Import QY QbA QGC QG0 Qfv Qa5e Qam9 QFP QaiE Qaj Qat Qbei.
Import words.

Import Qbej Qba QaN QaF Qana Qtv QOZ.
Import QbF QtM Qvd Q67 QbE Qec QLf QPP QPW QbCJ QOj Qbz Qdl Q3h QbD QoN Qa7N.
Import Parameters.

Import Qk6 QbLk Qbr5 Qbvs Qbh0 QbcA QaZ0 QbyZ Qa6B Qmx QZ5 Qkx Qaf Qus.
Import Qb9w Qa3O Qbr3.
Import QBX.
Import QCk QtM Qsu Qiz.
Import Qdv.
Import Qdg Q93.
Import Qzi.
Import QzG.
Import QEj QaTq Qhi.
Import QaTr QmW.
Import QV6 Q8g.

Import QaN3.
Import Qmw QajF Qb9F Qcvg Qtq Q2J Qb16 Q0Z QTZ QXL.
Import Q1k QeB.
Import QmZ QeP Qai.
Import QjM QbJ QHe QiO QxL QPP QOj Q67 Qec QPW Qvd.
Definition output_pair_checks {F}(start:state 64 F):=forall tag s,
(tag=system_pair \/tag=transaction_pair) ->reached QG.entry_call start(scratch_restore tag)s ->
unpaired_releases_from QG.entry_call start(clock s+1) ->saved_pair_words QG.entry_call start(clock s+1) ->
pair_words_check tag s=true.


Import Qav QRC.
End QNJ.

Module Qrm.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import Qg1 Qa1 QsO.
Definition stack_in_bounds {F}(s:state 64 F) ev:=
cell_nat s ev 16<=cell_nat s ev 232 /\cell_nat s ev 232<=1024.
Lemma discarded_push_throws {F}(s t:state 64 F) args ev err:mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(discard "stack_push" args,s)=(Some(Exception(strlit "EvmErr")err),t) ->
cell_nat s ev 16=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s.
Proof.
intros M Frame Ev Bound E;unfold stack_in_bounds,cell_nat in Bound|-*.
destruct(gas_cell s ev 16) as[sp] eqn:Sp;destruct(gas_cell s ev 232) as[cap] eqn:Cap.
rewrite evaluate_eqn in E;cbn [discard evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|discriminate E];destruct(lookup_code _ _ _) as[[p[ls rt]]|] eqn:L;[|discriminate E].
assert(Fn:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_stack_push,_)) as[[r|]z] eqn:B;[destruct r|];try discriminate E.
- destruct(negb _) in E;discriminate E.
- injection E as -> -> <-.
exact(caught_stack_push (set_locals ls(dec_clock s)) z ev sp cap err M Frame Ev Sp Cap (proj1 Bound)(proj2 Bound) B).
Qed.
End Qrm.

Module Qa2F.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import Qg1 Qa1 QsO.
Import Qrm QeK Qci QaU Qaj.
Definition free_result_slot {F}(s:state 64 F) ev:=stack_in_bounds s ev /\cell_nat s ev 16<1024.
Theorem returned_pop_frees_slot {F}(s t:state 64 F) ev ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->
evaluate(function_body guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->
cell_nat t ev 16+1=cell_nat s ev 16 /\free_result_slot t ev.
Proof.
intros Ev (Size & Cap) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & last & Read & Rest & End).
change(eval s(gas_load(strlit "ev")16)=Some v) in Read;destruct(scalar_load_word _ _ _ Read) as(sp & ->).
destruct(after_raise_guard _ _ _ _ _ _ _ Rest) as(Test & _).
assert(Pos:sp<>n2w 0).
{ intro Z;rewrite Z in Test;cbn [eval set_var set_locals locals] in Test;rewrite FLOOKUP_UPDATE in Test;discriminate Test. }
pose proof(read_cell_word _ _ _ _ (gas_address_eval s _ ev 16 Ev) Read) as Cell.
destruct(stack_pop_frame s t ev sp ret Ev Read Run) as(_ & New & Other).
assert(Unchanged:cell_nat t ev 232=cell_nat s ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qa8.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
assert(S:cell_nat s ev 16=w2n sp) by(unfold cell_nat,gas_cell;rewrite Cell;reflexivity).
assert(Positive:0<w2n sp) by(destruct(N.eq_dec (w2n sp) 0) as[Z|NZ];[exfalso;apply Pos;rewrite <-(n2w_w2n sp),Z;reflexivity|lia]).
assert(H:cell_nat t ev 16=w2n sp-1).
{ unfold cell_nat;rewrite New;change(w2n(sp-n2w 1)%w=w2n sp-1);rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);reflexivity. }
unfold free_result_slot,stack_in_bounds;lia.
Qed.
End Qa2F.

Module QSj.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import Qg1 Qa1 QsO.
Import Qrm Qci QaU Qaj.
Import Qa2F Qat QeC Qjf.
Import QiK QtG QhG Qa9 QeK.
Definition operand_binding_price (f:mlstring):option N:=
if bool_decide(f=strlit "stack_pop") then Some 1 else
if bool_decide(f=strlit "to_address_masked") then Some 0 else None.
Lemma operand_binding_height {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
stack_in_bounds s ev ->binding_reaches s t key f args ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds t ev /\cell_nat t ev 16+cost=cell_nat s ev 16 /\cell_nat t ev 232=cell_nat s ev 232.
Proof.
intros Check M Fm Ev Bounds (vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
set(en:=set_locals ls(dec_clock s)) in *.
destruct(returned_pop_frees_slot en z ev rv Ev Bounds Run) as(H & Valid & _).
destruct(gas_cell en ev 16) as[sp] eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run) as(G & _ & Other).
assert(Cap:cell_nat z ev 232=cell_nat en ev 232).
{ unfold cell_nat,gas_cell;rewrite Other;[reflexivity|intro Eq;apply(proj1(Qa8.offset_equal ev 232 16 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity))) in Eq;discriminate Eq]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|exact(conj Valid (conj H Cap))].
- destruct(bool_decide(f=strlit "to_address_masked")) eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run) as(G & Mem).
assert(Same:forall off,off=16 \/off=232 ->cell_nat z ev off=cell_nat s ev off).
{ intros off D;unfold cell_nat,gas_cell;rewrite Mem;[reflexivity|left;destruct D as[->| ->];rewrite frame_address by lia;lia]. }
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
change(stack_in_bounds z ev /\cell_nat z ev 16+0=cell_nat s ev 16 /\cell_nat z ev 232=cell_nat s ev 232).
unfold stack_in_bounds in *;rewrite !Same by auto;lia.
Qed.
End QSj.

Module Qafq.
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
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO Qbp QEP QaB QY.
Import Qdf Qaq QDW Qao.
Import QrW Qhb Qag QbS.
Import list.
Import QQ QzA QG5 QbM.
Import QcX.
Import Ql8 Qc6.
Import QxJ QrR.
Import QLg QjD Qw0.
Import QeV Qbc Qaa QbF QoN.
Import QgU.
Import QcY QG8 Qmq QiR QjH Qag Qac QaB.

Import Qa4.
Import Qcm Qah Qbo Qno QbK Qkd.
Import Q3d QmZ Qbf QbO QaT.
Import QaaH QFu.

Import QbC.
Import QyL.
Import Qae7.
Import Qae8.
Import Qafm QPg.
Import Qjf QafT.
Import QbD Qi2.
Import QhV Qb5 QmE Qc7 QjJ Qfc Qbz Qaq QaC Qaj Qdl.
Import lemmas.
Import QFe QhI.
Import QV4 Qux Qrh Qnz Qw0.
Import QEY.
Import QnI.
Import Qg1 Qa1 QsO.
Import Qrm QeK Qci QaU Qaj.
Import Qa2F Qat QeC Qjf.
Import QSj QtG.
Fixpoint scan_message_operands (fuel:nat)(p:prog 64):prog 64*N:=
match fuel,p with
|S k,DecCall _ _ f _ rest=>match operand_binding_price f with
|Some cost=>let '(tail,n):=scan_message_operands k rest in (tail,cost+n)
|None=>(p,0) end
|_,_=>(p,0) end.
Theorem scan_message_operands_sound {F} fuel p root(start s t:state 64 F) ev ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds u ev /\cell_nat u ev 16+n=cell_nat s ev 16 /\cell_nat u ev 232=cell_nat s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Site E.
Ltac unchanged_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;lia]]]]].
- unchanged_scan Scan s t.
- destruct p;try solve[unchanged_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|unchanged_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_binding_height s mid _ f _ ev cost Price M Fm Ev Stack Bind) as(Em & Valid & H & Cap).
assert(Mid:mapped mid) by exact(mapped_preserved _ _ _ _ Call M).
destruct(IH rest mid last q consumed Next Mid Fm Em Valid At Body) as(u & finish & Path & R & Mem & Eu & Vu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;lia]]]]].
Qed.
Definition message_operands op:=scan_message_operands 8 (function_body(opcode_decl op)).
End Qafq.

Module QBv.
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
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Definition saved_cells (ev rec:word64)(a:word64):Prop:=
a=(rec+n2w 48)%w \/a=(rec+n2w 56)%w \/a=(ev+n2w 208)%w \/a=(ev+n2w 224)%w.
Lemma saved_outside_handler ev rec a: w2n rec+104<=w2n ev -> w2n ev+280<=dimword 64 ->
saved_cells ev rec a ->handler_outside ev rec a.
Proof.
intros Sep Room Cells;split.
- intros j J Eq;assert(B:j<=192 /\ j<>208 /\ j<>224) by(destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia);destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- intro Eq;destruct Cells as [->|[->|[->| ->]]];apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QBv.

Module QwQ.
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
Import Qaq QaC.
Local Opaque guestAst guest_table evaluate.
Import Qkd QmZ QBv.

Definition record_band (ev rec p:word 64):=p=rec \/(w2n ev+280<=w2n p /\w2n p+104<=dimword 64).
Definition record_chain_band ev rec root (stack:list(word 64)):=record_band ev rec root /\forall p,List.In p stack ->record_band ev rec p.
Lemma band_slot_outside ev rec p off:w2n rec+104<=w2n ev ->w2n ev+280<=dimword 64 ->
record_band ev rec p ->off<104 ->off<>32 ->handler_outside ev rec (p+n2w off)%w.
Proof.
intros Gap Room Band Bound NotDone;destruct Band as [->|(Old & Fit)];split.
all:try (intros i In;assert(I:i<=192) by(destruct In as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia)).
all:intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End QwQ.

Module Qcvh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcX QY Qaj QQ Qaq Qc6 QG5 Qkd QbD Qbz Qdl QFe Qrh Qux QhI.
Open Scope N_scope.

Definition saved_address root stack (a:word 64):=
a=(root+n2w 16)%w \/exists rec off,List.In rec stack /\List.In off [8;16;48;56] /\a=(rec+n2w off)%w.



Import QwQ Qfc.
End Qcvh.

Module QUU.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaU Qaj QY QmE Qi9 Qau QhI Qa1 Qdk QaI QaC QQ Qm4.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_memory {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;reflexivity.
Qed.
End QUU.

Module Qbf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qan QhI QcX Qb5 Qag Qac Qah Qcm Qcjb QeR Qbt Qa4 QjC Qqr Qnb.
Open Scope N_scope.
Definition repayment_call f:=bool_decide(f=strlit "htab_union_into" \/ f=strlit "log_append").
Definition repayment_leaf(p:prog 64):=match p with
|Store a e=>slot_write [96] a e|_=>read_only(fun _=>false)p end.
Example repayment_syntax:invariant_check repayment_leaf repayment_call after_repayment=true /\
keeps_key(strlit "ev")leaves_active after_repayment=true /\
evm_safe_callee 18(strlit "htab_union_into")=true /\evm_safe_callee 18(strlit "log_append")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qbf8.

Module Qrn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba QuF Qpk Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition account_initializers:=match function_body guestFn_acct_new with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example account_initializers_shape:function_body guestFn_acct_new=DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]account_initializers /\
stores_at_offsets(strlit "a")48 account_initializers=true.
Proof. split;reflexivity. Qed.
Theorem new_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run;rewrite(proj1 account_initializers_shape) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite(proj1 Map),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 56) tmp (proj1 Map) eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Mb:mapped b) by exact(mapped_preserved _ _ _ _ Allocate Map).
intros a Low;change(memory last a=memory s a).
rewrite(stores_at_offsets_preserve_below _ _ _ (proj2 account_initializers_shape) b last hp _ Mb ltac:(apply bind_same)
ltac:(change(w2n hp<=2952790016) in Fit;change(w2n hp+48<18446744073709551616);lia) Next a Low).
exact(f_equal(fun m=>m a)Mem).
Qed.
Theorem empty_account_preserves_older {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Fit Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & last & Args & Look & Construct & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "acct_new")=Some([(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "code_hash",One)],(function_body guestFn_acct_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn Look) as ->.
pose proof(new_account_preserves_older (set_locals ls(dec_clock s)) z hp val Map Hp Fit Construct) as Keep.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;destruct(eval _ _) in Tail;[|discriminate Tail];destruct(_<=?_) in Tail;[injection Tail as _ <-|discriminate Tail];exact Keep.
Qed.
End Qrn.

Module Qcjo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba QuF Qpk Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qrn Qw8 Qcy QbQ QaA QdT QaP.
Import Qcp Qbf4 QaTm QB4 Qfv Qa5a QkN QaC Qa8 QaM QJ.
Definition get_comparison:=match find_binding(strlit "eq")(function_body guestFn_htab_get) with Some p=>p|_=>panLang.Skip end.
Lemma hit_pair_return {F}(s t:state 64 F) e ret:
evaluate(panLang.Return(panLang.RStruct[Const(n2w 1);e]),s)=(Some(panSem.Return ret),t) ->
exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
rewrite evaluate_eqn;cbn [evaluate_body eval extra.OPT_MMAP];destruct(eval s e) as[v|];[|discriminate];cbn;intros E;destruct(_<=?_) in E;[injection E as <- _;eauto|discriminate E].
Qed.
Theorem resident_get_comparison {F}(s t:state 64 F) stored key ret:
mapped s ->has_word s(strlit "key")key ->has_word s(strlit "klen")(n2w 20) ->
eval s existing_key_address=Some(ValWord stored) ->~different_keys s stored key 20 ->
evaluate(get_comparison,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map Key Len Addr Same Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Compare & Tail & ->).
change(extra.OPT_MMAP(eval s)[existing_key_address;loc "key";loc "klen"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "key")=Some(ValWord key)) in Key;change(eval s(loc "klen")=Some(ValWord(n2w 20))) in Len.
rewrite Addr,Key,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compare with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(NZ:result<>ValWord(n2w 0)).
{ intro E;subst result;apply Same;exact(rejected_access_key en z stored key 20 Map eq_refl eq_refl eq_refl (or_introl eq_refl) Compare). }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail;destruct(decide(strlit "eq"=strlit "eq")) in Tail;[|contradiction].
destruct result as[[val]| |];cbn [ValWord asm.word_cmp] in Tail;try discriminate Tail.
destruct(bool_decide(val=n2w 0)) eqn:Z in Tail;[exfalso;apply NZ;apply bool_decide_spec in Z;subst val;reflexivity|].

rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
exact(hit_pair_return _ _ _ _ Tail).
Qed.
End Qcjo.

Module Qbh4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qba QuF Qpk Qes Qao.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qrn Qw8 Qcy QbQ QaA QdT QaP.
Import Qbf4 QaTm QB4 Qfv Qa5a QkN QaC Qa8 QaM QJ.
Import Qac Qcjo Q6L Q0Y QfT QaD QpI Qkw QaU QSg QaMp.
Definition sender_leaf_key (keys stride leaf:word 64):=(keys+(leaf*stride+n2w 0))%w.
Definition resident_sender_index {F}(s:state 64 F) tab key (accept:word 64->word 64->Prop):=exists keys stride nodes root live tag,
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\
ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s (sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Definition resident_sender_table {F}(s:state 64 F) tab key:=resident_sender_index s tab key(fun _ _=>True).
Theorem resident_sender_lookup {F}(s t:state 64 F) tab key ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->resident_sender_table s tab key ->
evaluate(function_body guestFn_htab_get,s)=(Some(panSem.Return ret),t) ->exists v,ret=panSem.RStruct[ValWord(n2w 1);v].
Proof.
intros Map T Key (keys & stride & nodes & root & live & tag & Len & Str & Keys & Ns & Root & Ordered & Top & Member) Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & A & L & Find & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Find with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(lookup_routed_result en z tab(n2w 20) nodes root live tag key result eq_refl eq_refl Len Ns Root Ordered Top Find) as(leaf & -> & Live & Walk).
destruct(Member leaf Live Walk) as(NZ & Same & _).
pose proof(leaf_preserves_frame en z _ (proj1 Map) Find) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Leaf:has_word b(strlit "leaf")leaf) by apply bind_same.
assert(G:eval b zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite Leaf;cbn [ValWord asm.word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
lazymatch type of Tail with context[evaluate(If ?cond ?yes ?no,b)]=>rewrite(if_zero cond yes no b G) in Tail end;
rewrite(evaluate_eqn panLang.Skip) in Tail;cbn [evaluate_body] in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as(len & v & Read & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(str & v1 & ReadS & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(ks & v2 & ReadK & End & ->).
assert(Tb:has_word b(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Lb:leaf_table_slot b tab 0(n2w 20)) by(change(leaf_table_slot(state_frame z)tab 0(n2w 20));rewrite Frame;exact Len).
change(eval b(table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ Tb (proj1 Lb)(proj2 Lb)) in Read;injection Read as <-.
lazymatch type of ReadS with eval ?st _=_=>set(b1:=st) in * end.
assert(T1:has_word b1(strlit "t")tab) by(apply bind_other;[discriminate|exact Tb]).
assert(Sb:leaf_table_slot b1 tab 8 stride) by(change(leaf_table_slot(state_frame z)tab 8 stride);rewrite Frame;exact Str).
change(eval b1(table_arg 8)=Some str) in ReadS;rewrite(header_read_at _ _ _ _ T1 (proj1 Sb)(proj2 Sb)) in ReadS;injection ReadS as <-.
lazymatch type of ReadK with eval ?st _=_=>set(b2:=st) in * end.
assert(T2:has_word b2(strlit "t")tab) by(apply bind_other;[discriminate|exact T1]).
assert(Kb:leaf_table_slot b2 tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Keys).
change(eval b2(table_arg 32)=Some ks) in ReadK;rewrite(header_read_at _ _ _ _ T2 (proj1 Kb)(proj2 Kb)) in ReadK;injection ReadK as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(ready:=st) in * end.
apply(resident_get_comparison ready v2 (sender_leaf_key keys stride leaf) key ret).
- exact(mapped_preserved _ en _ _ Find Map).
- unfold ready,b2,b1,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key.
- unfold ready,b2,b1,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold existing_key_address,ready,b2,b1,b;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros Diff;apply Same;apply(different_keys_frame s ready _ _ _ Frame Diff).
- exact End.
Qed.
End Qbh4.

Module QcME.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i.
Import QsT.
Import QGG QSg QfT.

Import Qbpo.
Import QaFi Qatn QB4 QrN Qai5 QkN QSE Qac QaM.
Import Q1t Qa8Y QFn.
Import Qh9 QbyP.
Import QbPM Qbf4 Qa5a QaTm.
Theorem resident_set_updates_leaf {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
~different_keys s a b size ->evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
exists fuel w fin, evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros M B A Len Width Equal E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;exfalso;apply Equal;exact(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call).
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
exists(clock cont),w,fin;auto.
Qed.
End QcME.

Module QbPZ.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import Qa5a Qbh4 QcME Q1t.
Import QaZ.
Lemma resident_update_globals {F}(s t:state 64 F) ret:evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->globals t=globals s.
Proof.
intros Run;destruct(return_after_store _ _ _ _ _ _ Run) as(u & Put & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(proj2(store_keeps_bindings _ _ _ _ Put)).
Qed.
Import Qoi Qa8Y.
Theorem resident_sender_set_exact {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\memory t(node_field_word nodes leaf(n2w 8))=value /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V (keys & stride & nodes & root & live & tag & Len & Str & Ks & Ns & Root & Tree & Top & Member) Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w 20))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w 20))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w 20)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(Member leaf Valid Path) as(NZ & Same & Protected).
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(sender_leaf_key keys stride leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(K0:has_word st0(strlit "key")key) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Len0:has_word st0(strlit "klen")(n2w 20)) by(unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(resident_set_updates_leaf st0 last (sender_leaf_key keys stride leaf) key 20 ret (mapped_preserved _ entry _ _ Call M) K0 Adr Len0 (or_introl eq_refl)
ltac:(intro Diff;apply Same;exact(different_keys_frame s st0 _ _ _ F0 Diff)) End) as(fuel & w & fin & Update & Fr).
lazymatch type of Update with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(unfold pre,st0,lookup_end,before,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Np:leaf_table_slot pre tab 40 nodes) by(change(leaf_table_slot(state_frame st0)tab 40 nodes);rewrite F0;exact Ns).
assert(Lp:has_word pre(strlit "leaf")leaf) by(change(has_word(set_var(strlit "eq")(ValWord w)st0)(strlit "leaf")leaf);apply bind_other;[discriminate|exact L]).
assert(Vp:eval pre(Var Local(strlit "value"))=Some(Val value)) by(unfold pre,st0,lookup_end,before;cbn [eval set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(return_after_store _ _ _ _ _ _ Update)as(written & Put & Exit).
assert(Addr:eval pre existing_value_address=Some(ValWord(node_field_word nodes leaf(n2w 8)))).
{ unfold existing_value_address;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ Tp(proj1 Np)(proj2 Np)),Lp;reflexivity. }
destruct(stored_scalar _ _ _ _ _ _ Addr Vp Put)as(_ & Lane & Unchanged).
pose proof(resident_update_globals pre fin ret Update)as GG.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;[injection Exit as _ <-|discriminate Exit].
split;[change(globals(state_frame last)=globals(state_frame s));rewrite Fr;exact(eq_trans GG(f_equal (@globals 64 F) F0))|].
exists nodes,leaf;split;[exact Protected|split;[change(memory(state_frame last)(node_field_word nodes leaf(n2w 8))=value);rewrite Fr;exact Lane|intros x Sep]];change(memory(state_frame last)x=memory(state_frame s)x);rewrite Fr.
exact(eq_trans(Unchanged x Sep)(f_equal(fun st=>memory st x) F0)).
Qed.

Theorem resident_sender_set_idempotent {F}(s t:state 64 F) tab key value ret:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key (fun nodes leaf=>memory s(node_field_word nodes leaf(n2w 8))=value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret _ M T K V Index Run)
as(G & nodes & leaf & Old & New & Other).
split;[exact G|intro a;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart];[exact(eq_trans New(eq_sym Old))|exact(Other a Apart)]].
Qed.
End QbPZ.

Module Qcjp.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import Qgz.

Import QSO Qrs QU3.
Import QBV QUF.
Import Qh9 QfT QhP.
Import QWv QC2 QV5.
Import QYg.
Import Qsy QYh.
Import QZT QVr Q0A QsT Qpd QcF.
Import Q3f QZs QEC QUG QjW QSs QSi.
Import alignment.
Import Parameters.
Import QYM.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo Q8W QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import Qa5a Qbh4 QcME Q1t.
Import QaZ.
Import QbPZ.


Theorem resident_sender_set {F}(s t:state 64 F) tab key value ret accept:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->eval s(Var Local(strlit "value"))=Some(Val value) ->
resident_sender_index s tab key accept ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\exists nodes leaf,accept nodes leaf /\forall a,a<>node_field_word nodes leaf(n2w 8) ->memory t a=memory s a.
Proof.
intros M T K V Index Run.
destruct(resident_sender_set_exact s t tab key value ret accept M T K V Index Run)
as(G & nodes & leaf & Member & _ & Keep).
split;[exact G|exists nodes,leaf;exact(conj Member Keep)].
Qed.
End Qcjp.

Module Qa2G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU Qac QQ QiN QGV QaG QUU Qbh4 Qcjp QdA Qbs Qat Qan.
Open Scope N_scope.
Local Abbreviation union :=(function_body guestFn_htab_union_into).
Local Abbreviation setter :=(function_body guestFn_htab_set).

Definition framed_union_setters {F}(s:state 64 F) dst (P:footprint):=forall u key val,
reached union s setter u ->has_word u(strlit "t")dst ->has_word u(strlit "key")key ->has_word u(strlit "value")val ->
resident_sender_index u dst key (fun nodes leaf=>forall a,P a ->a<>node_field_word nodes leaf(n2w 8)) \/
forall z rv,evaluate(setter,u)=(Some(panSem.Return rv),z) ->
exists W,disjoint_cells P W /\writes_within W (memory u)(memory z).

Theorem union_setters_frame {F}(s t:state 64 F) dst rv (P:footprint):
mapped s ->has_word s(strlit "dst")dst ->framed_union_setters s dst P ->
evaluate(union,s)=(Some(panSem.Return rv),t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M D Setters Run a A.
set(J:=fun st:state 64 F=>holds(word_points_to a (memory s a))(memory st)).
refine(union_iteration_return s J (proj1 M) _ t rv Run eq_refl).
intros u z value Hit Body Before.
destruct(union_setter_arguments s u dst (proj1 M) D Hit)as(caller & key & val & _ & T & K & V & _).
assert(Mu:mapped u)by(split;[exact(path_code _ _ (proj1 M) _ _ Hit)|rewrite(reached_domain _ _ _ _ Hit);exact(proj2 M)]).
destruct(Setters u key val Hit T K V)as[Resident|Other].
- destruct(resident_sender_set u z dst key (panSem.Word val) value _ Mu T K V Resident Body)as(_ & nodes & leaf & Sep & Frame).
change(memory z a=memory s a);rewrite Frame by exact(Sep a A);exact Before.
- destruct(Other z value Body)as(W & Sep & Write).
apply(heap_frame (word_points_to a (memory s a)) W (memory u)(memory z) Write);[|exact Before].
intros x Eq;change(x=a)in Eq;subst;apply Sep,A.
Qed.
End Qa2G.

Module Qof.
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
Import QN QT QU Qaj QY QaU QaC QaI Qi9 Qa8 QhC.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Theorem spare_list_slot {F}(s t:state 64 F) l data n cap esz rv:
has_word s(strlit "l")l ->has_word s(strlit "esz")esz ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->
w2n n<w2n cap ->evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(data+n*esz)%w /\gas_cell t l 8=panSem.Word(n+n2w 1)%w /\
forall a,a<>(l+n2w 8)%w ->memory t a=memory s a.
Proof.
intros List Size Data N Cap Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")cap /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Ne,Ce in SeqRun;cbn [ValWord word_cmp]in SeqRun;rewrite Low in SeqRun;cbn iota in SeqRun.
rewrite(evaluate_eqn panLang.Skip)in SeqRun;cbn[evaluate_body]in SeqRun.
destruct(return_after_store _ _ _ _ _ _ SeqRun)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval entry _ l (n2w 8) Le) (increment_eval entry _ n (n2w 1) Ne) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word data).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply offset_equal in Eq;try reflexivity;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;repeat split;assumption.
Qed.
Import Qat QaB Qau.
Theorem append_with_spare_slot {F}(s t:state 64 F) ev log l data n cap rv:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->
gas_cell s l 8=panSem.Word n ->gas_cell s l 16=panSem.Word cap ->w2n n<w2n cap ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,a<>(l+n2w 8)%w ->a<>(data+n*n2w 8)%w ->memory t a=memory s a.
Proof.
intros C E Lg List Data Count Capacity Space Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(spare_list_slot en z l data n cap (n2w 8) slot eq_refl eq_refl Data Count Capacity Space Call)as(-> & New & Keep) end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")(data+n*n2w 8)%w)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a H J;change(memory u a=memory s a);rewrite Frame by exact J;exact(Keep a H).
Qed.
Definition log_push_entry {F}(s:state 64 F)(l:word 64):=
set_locals((FEMPTY |+ (strlit "l",ValWord l)) |+ (strlit "esz",ValWord(n2w 8)))(dec_clock s).
Definition returning_log_slot {F}(s:state 64 F) l (P:word 64->Prop):=forall z rv,
evaluate(function_body guestFn_lst_push,log_push_entry s l)=(Some(panSem.Return rv),z) ->
exists ptr,rv=ValWord ptr /\forall a,P a ->a<>ptr /\memory z a=memory s a.
Lemma log_append_after_slot {F}(s t:state 64 F) ev log l rv P:
code s=guest_table ->has_word s(strlit "e")ev ->has_word s(strlit "log")log ->
gas_cell s ev 88=panSem.Word l ->returning_log_slot s l P ->
evaluate(function_body guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
forall a,P a ->memory t a=memory s a.
Proof.
intros C E Lg List Push Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & b & ls & sh & slot & z & last & Args & Look & Call & Body & ->).
lazymatch type of Args with extra.OPT_MMAP _ [?read;_] = _=>set(field:=read)in Args end.
cbn [extra.OPT_MMAP]in Args;destruct(eval s field)as[v|]eqn:R;[|discriminate Args].
pose proof(list_field_value s _ ev 88 _ v E List R)as ->;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Push z slot Call)as(ptr & -> & Keep)end.
destruct(return_after_store _ _ _ _ _ _ Body)as(u & Put & End);apply return_zero_state in End;subst last.
lazymatch type of Put with evaluate(_,?entry)=_=>assert(S:has_word entry(strlit "slot")ptr)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
assert(L:has_word entry(strlit "log")log)by(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lg) end.
destruct(stored_word _ u (Var Local(strlit "slot")) (Var Local(strlit "log")) _ _ S L Put)as(_ & _ & Frame).
intros a A;destruct(Keep a A)as(J & H);change(memory u a=memory s a);rewrite Frame by exact J;exact H.
Qed.
End Qof.

Module QaOQ.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qan Qbp QQ Qab QU QY Qa2G QUU Qof Qbf8 QhI.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union:=(function_body guestFn_htab_union_into).
Local Abbreviation append_log:=(function_body guestFn_log_append).




Lemma two_word_entry {F}(s:state 64 F) f x y body args b ls rt:x<>y ->
FLOOKUP guest_table f=Some([(x,One);(y,One)],(body,One)) ->code s=guest_table ->
QJ.entry_call s f args b ls rt ->b=body /\exists a v,
has_word(set_locals ls(dec_clock s))x a /\has_word(set_locals ls(dec_clock s))y v.
Proof.
intros Diff Fn C (vs & _ & Look & _);unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_ && _)%bool eqn:Good;[|discriminate Look];injection Look as <- <- <-.
apply andb_true_iff in Good as(_ & Shapes);apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>destruct(shaped_one v(eq_sym H))as(? & ->);clear H end.
split;[reflexivity|exists x1,x0];unfold has_word;cbn[locals set_locals];change(FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))x=Some(ValWord x1) /\ FLOOKUP((FEMPTY |+ (x,ValWord x1)) |+ (y,ValWord x0))y=Some(ValWord x0)).
rewrite !FLOOKUP_UPDATE;split;repeat destruct(decide _);congruence.
Qed.
End QaOQ.

Module Qo5.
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
Definition clear_return_data:prog 64:=match function_body guestFn_set_retdata with
|Seq(If _ a _) _=>a|_=>panLang.Skip end.
Definition clear_cell i (e:exp 64):=panLang.Store(gas_addr(strlit "ev")i)e.
Example clear_return_shape:clear_return_data=
Seq(clear_cell 144 (Var Global(strlit "evm_empty")))
(Seq(clear_cell 152 (panLang.Const(n2w 0)))
(Seq(clear_cell 216 (panLang.Const(n2w 0))) (panLang.Return(panLang.Const(n2w 0))))).
Proof. reflexivity. Qed.
Theorem clear_return_footprint {F}(s t:state 64 F) ev empty ret:
has_word s(strlit "n")(n2w 0) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros N Ev Empty Run.
lazymatch type of Run with evaluate(?prog,s)=_=>let code:=eval cbn [function_body guestFn_set_retdata body] in prog in change(evaluate(code,s)=(Some(panSem.Return ret),t)) in Run end.
destruct(guarded_returns s t _ clear_return_data _ ret eq_refl Run) as(w & Test & Path).
rewrite(zero_guard_local _ _ _ _ N Test) in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return ret),t)) in Path.
rewrite clear_return_shape in Path;unfold clear_cell in Path.
destruct(return_after_store _ _ _ _ _ _ Path) as(u & U & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest) as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last) as(z & Z & End).
assert(T:t=empty_locals z) by(rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;injection End as _ <-;reflexivity).
subst t.
destruct(store_keeps_bindings _ _ _ _ U) as(_ & Gu).
destruct(store_keeps_bindings _ _ _ _ V) as(_ & Gv).
destruct(store_keeps_bindings _ _ _ _ Z) as(_ & Gz).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev)) by(rewrite Gu;exact Ev).
assert(Ev':FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev)) by(rewrite Gv;exact Eu).
destruct(stored_word s u _ (Var Global(strlit "evm_empty")) _ empty (gas_address_eval _ _ _ 144 Ev) Empty U) as(_ & _ & A).
destruct(stored_word u v _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 152 Eu) eq_refl V) as(_ & _ & B).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0) (gas_address_eval _ _ _ 216 Ev') eq_refl Z) as(_ & _ & C).
split;[change(globals z=globals s);congruence|intros a Outside;change(memory z a=memory s a);rewrite C,B,A by(apply Outside;cbn;auto);reflexivity].
Qed.
Import extra.
Import alist.
Import QpE Qao.
Definition clear_at_call:=discard "set_retdata"[Var Local(strlit "empty");panLang.Const(n2w 0)].
Theorem clear_at_call_frame {F}(s t:state 64 F) ev empty:
code s=guest_table ->has_word s(strlit "empty")empty ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(clear_at_call,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros Code Local Ev Empty E.
destruct(source_work_total statement_steps clear_at_call s) as(k & W).
destruct(discard_returned_grade s t _ _ k E W) as(vs & p & ls & sh & rv & z & j & Args & L & Body & _ & -> & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Local in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct (_ && _)%bool eqn:Valid in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty rv) end;try assumption.
unfold has_word;cbn [set_locals locals];vm_compute;reflexivity.
Qed.
End Qo5.

Module QOw.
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
Import QCa QeK QPx QaAB Qary Qbz Qta QayK QoH Qce QhS Qc7.
Import Qeg QaCm.
Import QAS.
Import QBI.
Import QmE Qrh Qt9 Qo5 QaZ.
Lemma zero_message_set_retdata {F}(s t:state 64 F) ev empty:
code s=guest_table ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(message_set_retdata,s)=(None,t) ->
globals t=globals s /\forall a,(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->
memory t a=memory s a.
Proof.
intros C Len Ev Empty Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & out & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Len in Args;destruct(eval s(child_gas_load 120))as[ptr|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(clear_return_footprint entry z ev empty out)end;try assumption.
unfold has_word;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End QOw.

Module QbVT.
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
Import Qnb Qqr QjC Qrh Qnz Ql8 QnI QY.
Import Qt9 QN5.
Import asm.
Import QsO Qux QU QaM QhC Qw0.
Lemma raise_before_suffix {F} p q(s t:state 64 F)exn:
code s=guest_table ->@avoids_evm_error F q ->evaluate(Seq p q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")exn),t).
Proof.
intros C Safe E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s)) as[[r|]u] eqn:B;[exact E|exfalso;exact(Safe _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ B) C) E)].
Qed.
End QbVT.

Module Qaac.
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
Open Scope N_scope.

Import QEA Qlj Qhv QtF QqU Qrv Qu3 QbW.

Import QvI QcE QrC QrV Qgw QaF QaN QdD.
Import QaU Qat Qfn Qaj QaC.
Import QaI Qa8.
Import QhC.
Local Opaque evaluate.
Import QmE.


Import QhI.

Import QY QZ QgW Qay QgQ QgV QaM QfP.
Import alignment.
Local Opaque guest_table.

Import Qaq.

Import Qc6.
Import Ql8 Qcm.
Import Qw0 QjD Ql5 QlD Qbo QbK Qno QJ Qau.
Import QcX Qnz.
Lemma decl_raised_site {F} root(start s t:state 64 F) key sh e q exn:
reached root start (Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists val last,eval s e=Some val /\reached root start q (set_var key val s) /\
evaluate(q,set_var key val s)=(Some(Exception(strlit "EvmErr")exn),last).
Proof.
intros At E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e) as[v|] eqn:V;[|discriminate E].
destruct(bool_decide _) eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(q,_)) as[r u] eqn:R;injection E as -> _;exists v,u;split;[reflexivity|split;[eapply reached_child;[exact At|apply dec_run;assumption]|exact R]].
Qed.
Lemma raised_after_assign {F} vk k e q (s t:state 64 F) exn:
evaluate(Seq(Assign vk k e)q,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists u,evaluate(Assign vk k e,s)=(None,u) /\evaluate(q,u)=(Some(Exception(strlit "EvmErr")exn),t) /\
(vk=Global ->locals u=locals s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Assign vk k e,s)) as[[r|]u] eqn:R.
- rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;congruence.
- exists u;split;[reflexivity|split;[exact E|intro G;subst vk]].
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate R;injection R as <-;reflexivity.
Qed.
Theorem exceptional_message_dispatch {F}(s t:state 64 F) rec kind exn:
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell s rec 16=panSem.Word kind ->kind<>n2w 2 ->
evaluate(finish_body,s)=(Some(Exception(strlit "EvmErr")exn),t) ->
exists d z,reached finish_body s finish_dispatch d /\has_word d(strlit "kind")kind /\evaluate(finish_dispatch,d)=(Some(Exception(strlit "EvmErr")exn),z).
Proof.
intros Cur Kind NC E;pose proof(reached_root finish_body s) as At.
Ltac open_field At E value read :=
let z:=fresh "last" in let Site:=fresh "site" in let T:=fresh "tail" in
destruct(decl_raised_site _ _ _ _ _ _ _ _ _ At E) as(value & z & read & Site & T);clear E At;rename T into E;rename Site into At.
open_field At E r R;change(FLOOKUP(globals s)(strlit "cur_cont")=Some r) in R;rewrite Cur in R;injection R as <-.
open_field At E child C;open_field At E parent P;open_field At E k K.
lazymatch type of K with eval ?st _=Some _=>assert(Re:has_word st(strlit "rec")rec) by(unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);
pose proof(record_value st rec 16 kind k Re Kind K) as -> end.
do 7(let x:=fresh "field" in let B:=fresh "read" in open_field At E x B).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st) in E end.
assert(Ke:has_word entry(strlit "kind")kind) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Skip:evaluate(creation_finish_prefix,entry)=(None,entry)).
{ assert(G:eval entry(Cmp Equal (Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn [eval];rewrite Ke;cbn [ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence || reflexivity. }
rewrite evaluate_eqn;cbn [evaluate_body creation_finish_prefix drop_declarations function_body guestFn_finish_child body];rewrite G;change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity. }
lazymatch type of E with evaluate(Seq ?first ?q,entry)=_=>change first with creation_finish_prefix in E;pose proof(reached_child _ _ _ _ _ _ At (seq_right_run creation_finish_prefix q _ _ Skip)) as A1 end.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,Skip in E.
destruct(raised_after_assign _ _ _ _ _ _ _ E) as(u & Ev & Tail & Lu).
pose proof(reached_child _ _ _ _ _ _ A1 (seq_right_run _ _ _ _ Ev)) as A2.
destruct(raised_after_assign _ _ _ _ _ _ _ Tail) as(d & Prev & Dispatch & Ld).
lazymatch type of Dispatch with evaluate(_,d)=(_,?z)=>exists d,z end;split;[exact(reached_child _ _ _ _ _ _ A2 (seq_right_run _ _ _ _ Prev))|split;[unfold has_word;rewrite(Ld eq_refl),(Lu eq_refl);exact Ke|exact Dispatch]].
Qed.
End Qaac.
