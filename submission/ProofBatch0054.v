From Candidate Require Import ProofBatch0022 ProofBatch0000 ProofBatch0004 ProofBatch0005 ProofBatch0014 ProofBatch0007 ProofBatch0043 ProofBatch0046 ProofBatch0047 ProofBatch0033 ProofBatch0013 ProofBatch0038 ProofBatch0024 ProofBatch0034 ProofBatch0018 ProofBatch0026 ProofBatch0023 ProofBatch0006 ProofBatch0042 ProofBatch0015 ProofBatch0053 ProofBatch0049 ProofBatch0037 ProofBatch0036 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0019 ProofBatch0051 ProofBatch0030 ProofBatch0012 ProofBatch0028 ProofBatch0044 ProofBatch0003 ProofBatch0008 ProofBatch0031 ProofBatch0011 ProofBatch0010 ProofBatch0041 ProofBatch0025 ProofBatch0027 ProofBatch0045 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src Require option.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QN Qae Qat QaL Qhl.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qa3 Qe7 Qcjs QbT Qbv QQ Qad.
Definition journal_capacity:N:=524288.
Definition journal_bytes:N:=journal_capacity*32.
Definition journal_globals g (buf log stop:word 64):=
FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\
FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma journal_tail_layout {F}(s t:state 64 F)buf ret:
mapped s ->heap_ptr_at s buf ->w2n buf<=w2n heap_limit ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->
exists log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M H Hi Run;destruct(returning_sequence sk_alloc after_key_alloc s t ret eq_refl Run)as(a & Key & Rest).
set(log:=heap_next buf(n2w 64));destruct(allocate_global_layout s a (strlit "sk_buf")64 buf (proj1 M)H Hi eq_refl Key)as(Gap & Limit & _ & Ga);fold log in Gap,Limit,Ga.
destruct(returning_sequence (Assign Global(strlit "journal_cap")(Const(n2w journal_capacity))) _ a t ret eq_refl Rest)as(b & AssignCap & More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w journal_capacity)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w journal_capacity))a)in *.
destruct(returning_sequence (allocated_global "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)])) _ b t ret eq_refl More)as(c & Alloc & End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a |+ (strlit "journal_cap",ValWord(n2w journal_capacity))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(allocate_global_bytes(strlit "journal")journal_bytes,b)=(None,c)).
{ unfold allocated_global in Alloc;unfold allocate_global_bytes;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=heap_next log(n2w journal_bytes));destruct(allocate_global_layout b c (strlit "journal")journal_bytes log (eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M)) Hb Limit eq_refl ConstAlloc)as(Span & Bound & _ & Gc);fold stop in Span,Bound,Gc.
destruct(returning_sequence (Assign Global(strlit "journal_n")(Const(n2w 0))) _ c t ret eq_refl End)as(d & N & Tail).
destruct(returning_sequence (Assign Global(strlit "ts")(Const(n2w 0))) _ d t ret eq_refl Tail)as(e & T & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as <-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold journal_globals;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End QaE.

Module QbQt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qbv QaxD Qcd QaL Qeo Qa3 QjE Qae Qad QaP Qag Qah QcC Qaf QgN Qab Qdk QaA QqV Qat.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QaE Qe7.
Theorem returned_initializer_journal {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf log stop,journal_globals(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
destruct(journal_tail_layout u last hp ret (path_mapped _ _ _ _ M At) H Lim Body)as(log & stop & Facts).
exists hp,log,stop;exact Facts.
Qed.
End QbQt.

Module QfE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbG QT Qah QaV Qbb QaE Qbr QQ Qaf QJ QeD QaP QbJ QbQt Qbm Qaa QN QG Qt2 Qbv Qch QcA Qad Qao Qau Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.


Theorem initialized_tail_journal {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start initialized_attempt_tail st ->
exists buf log stop,journal_globals(globals st)buf log stop /\w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n stop<=w2n heap_limit.
Proof.
intros M Base Site.
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(returned_initializer_journal start _ last v M Base E Run).
Qed.
Definition fixed_journal_global key:=keeps_key key after_init_name initialized_attempt_tail=true /\
forallb(Qah.entry_ok key after_init_name)(functions guestAst)=true.
Example journal_globals_fixed:fixed_journal_global(strlit "journal") /\fixed_journal_global(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem journal_before_block_output {F}(start s:state 64 F) hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start output_init s ->heap_ptr_at s hp ->
exists buf log,w2n buf+64<=w2n log /\w2n log+journal_bytes<=w2n hp /\
forall p u,reached output_init s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Bad At)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(initialized_tail_journal start st M Base Reach)as(buf & log & stop & (Sk & J & Cap & Ptr) & Gap & Low & Limit).
assert(Floor:allocated_through(w2n log+journal_bytes)(globals st))by(exists stop;auto).
destruct(observed_output_floor alloc_output_mark initialized_attempt_tail st s output_init (w2n log+journal_bytes)
output_init_observer C (proj1(proj2 initialized_tail_checked)) Floor Sub eq_refl)as(old & P & Bound & Hi).
unfold heap_ptr_at in H;rewrite H in P;injection P as <-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(reached_trans _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End QfE.

Module Qaj0.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import QbQp QbCY QbG Qgl QE5 Qdv Qai Qs8 Qiz QlD Qio.
Import QJC Qdk QawQ Qvc QZ Qae Qamr QaD.
Import alignment.


Import Qt2 QfV Qou.
Example output_tail_keeps_record:
forallb(Qah.entry_ok (strlit "bo") outside_block_execution)(functions guestAst)=true /\
keeps_key(strlit "bo")outside_block_execution output_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem initialized_key_before_block_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo /\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(storage_key_before_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & Order & Stable).
destruct Tab as(bs & tab & Bs & Slot & Lo & Fit & Top & Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
- rewrite(proj2(reached_keeps_key _ _ (proj1 Qou.block_pointer_after_init) _ _ _ _ Ct (eq_refl:keeps_key(strlit "bs")after_init_name output_tail=true) R4));exact Bs.
Qed.
End Qaj0.

Module Qbna.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import QbQp QbCY QbG Qgl QE5 Qdv Qai Qs8 Qiz QlD Qio.
Import QJC Qdk QawQ Qvc QZ Qae Qamr QaD.
Import alignment.


Import Qt2 QfV Qou.
Import QfE QaE Qaj0.
Theorem initialized_journal_before_output input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_execute_body_table input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(reach_first _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached output_init s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start output_init s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[exact(declaration_base _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq allocate_output(Seq clear_output output_tail))s (function_body guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(reach_first _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) allocate_output _ _ sys (proj1 Ms) eq_refl R3)as Bad;discriminate Bad. }
destruct(reach_first _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) clear_output _ _ sys (child_code _ _ _ _ (proj1 Ms) E3) eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(allocate_output,_)=(None,_),B:evaluate(clear_output,_)=(None,_) |- _=>destruct(initialize_output_table _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab) end.
destruct(journal_before_block_output start s bo M (declaration_base _ _ _ D) At (proj1 P))as(key & log & Order & Bound & Stable).
destruct(Stable _ _ R2)as(J & Cap & Sk).
assert(Ct:code t=guest_table)by(exact(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) E3) E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(reached_keeps_key _ _ (proj1 output_tail_keeps_record) _ _ _ _ Ct (proj2 output_tail_keeps_record) R4));exact Bo.
Qed.
End Qbna.

Module Qb4.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qafr Qc4 Qb0 Qfw.
Import QdN QcR Qac.
Import QSP Qi1 Q3j Qou Qcb Qaz.
Import Qe3 QbcL Qdr.
Import QaSu Qms Qbna QaE.
Definition journal_output_regions key log bo arr b n:=request_output_regions key bo arr b n \/ (b=log /\n=journal_bytes).
Definition journal_output_state {F}(s:state 64 F)bo arr idx:=
exists hp key log bs tab,heap_ptr_at s hp /\FLOOKUP(globals s)sk_key=Some(ValWord key) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
88<=w2n key /\w2n key+64<=w2n log /\w2n log+journal_bytes<=w2n bo /\w2n bo+88<=w2n arr /\
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\owned_block_read_layout s hp bs tab (journal_output_regions key log bo arr).
Lemma journal_output_forget {F}(s:state 64 F)bo arr idx:journal_output_state s bo arr idx ->request_output_state s bo arr idx.
Proof.
intros(hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap & Out & Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(block_ownership_restrict _ _ _ _ _ _ (fun b n P=>or_introl P) Rows).
Qed.
Theorem beacon_journal_from_layout input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall b hdr bo arr,reached QG.entry_call start beacon_call_site b ->reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys ->
block_output_layout b hdr bo ->w2n bo+88<=w2n arr ->output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->
exists first,reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\journal_output_state first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:block_output_layout first hdr bo)by(change(block_output_layout(state_frame first)hdr bo);rewrite Frame;exact Layout).
assert(O:output_fields first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(output_fields(state_frame first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(initialized_system_key_address input ctxt s0 k first _ first D Root (reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=block_key_address bs)in *.
assert(Initial:sponge_block_table first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(initialized_journal_before_output input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(path_clock_bound _ _ _ _ Reach);lia]) U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
assert(Own:exists bs' tab',owned_block_read_layout first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(older_empty_block_owned first key hp _ Initial ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia.
- apply(older_empty_block_owned first hdr hp _ Table ltac:(lia));intros u n [[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia. }
destruct Own as(q & t & Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as <-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End Qb4.

Module Qgx.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import QeG Qaz.
Theorem initialized_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b hdr bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)sys /\block_output_layout b hdr bo /\w2n bo+88<=w2n arr /\output_fields b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\initial_block_tables b bs /\installed_builder_regions b (w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(initialized_cleared_block_group input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:block_output_layout s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(prepare_request_allocation s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(publish_request_array u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(request_array_reaches_builder v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(prefix_crosses_factories _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(old_input_frame s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:initial_block_tables b bs).
{ apply(initial_block_tables_frame s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(same_builder_initialization s b bb (proj1 Ms) B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_table _ _ hdr bo Mb A Kept H)as Layout;pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(returning_builder_regions _ _ _ Mb A (proj1(proj2(proj2 Fb))) H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with installed_builder_regions ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(old_input_frame b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:initial_block_tables post bs)by(apply(initial_block_tables_frame b post bs Gb Dom);intros;apply Kt;lia).
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qgx.

Module Qev.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Theorem first_beacon_table_groups input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
exists b first (hdr:word 64) bo arr pl rows n bs,reached QG.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n(block_key_address bs)+64<=w2n hdr /\w2n hdr<=w2n bo /\initial_block_tables first bs /\installed_builder_regions first (w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(initialized_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & pl & rows & n & bs & Visit & Next & Layout & Gap & Out & W & KeyEnd & Group & Builder).
destruct(beacon_journal_from_layout input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first & At & Frame & Which & J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(initial_block_tables(state_frame first)bs /\installed_builder_regions(state_frame first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End Qev.

Module QdE.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import Qg7 QQ0 QQG.
Import Qjz QDo.
Import QWQ.

Import Qeb Qb9.


Import QaKw QaJ Qdn QaS Qbw Qja Qay.
Import Qjb QjE.
Local Abbreviation builder_new_body:=(function_body guestFn_htab_new).
Import Qa3 QaA QaU QgQ.
Import QaJW QaK6 Qah QiM.
Import Qd3 QaK3.
Lemma builder_extent {F}(s:state 64 F) rows buf:
forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi & _ & R & _ & H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:
initialized_builder_tables s lo buf rows ->List.In row rows ->
exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab /\w2n tab+88<=w2n last<=w2n buf /\
empty_owned_table s last tab(builder_size row)(builder_stride row)no_segments.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi & Root & Room & New & More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(builder_extent s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In) as(tab & last & R & L & Bound & E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition with_builder_buffer (regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf /\n=64).


Lemma builder_query_covered regions buf size:
size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->
forall a,query_words buf size a ->exists b n,with_builder_buffer regions buf b n /\contained_word b n a.
Proof.
intros Limit A Fits a (j & J & ->);exists buf,64;split;[right;auto|].
unfold contained_word;rewrite(query_cell_address buf size j ltac:(lia) J).
apply aligned_w2n in A;change(w2n buf mod 8=0) in A.
pose proof(N.div_mod (w2n buf) 8 ltac:(discriminate));lia.
Qed.
End QdE.

Module Qcr.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q3j Qg7 Qjb.
Import alignment.
Import QcV Qcg Qei QcF QaD.
Import QaX.
Import QgC.
Import Qi1 QaJ Qb9.
Import Qar Qbj.
Lemma same_table_members {F}(s:state 64 F) hp owns xs ys:
(forall r,List.In r ys ->List.In r xs) ->instance_group s hp owns xs ->instance_group s hp owns ys.
Proof. intros In (A & B);split;[intros r I;exact(A _ (In _ I))|intros r q I J;exact(B _ _ (In _ I)(In _ J))]. Qed.
Lemma group_data_frame {F}(s t:state 64 F) hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(table_contents_frame s t hp stop _ _ _ (table_lanes r)_ Rep Grow Width eq_refl Dom Byte (fun b n a=>W r b n a In)).
Qed.
Lemma group_older_frame {F}(s t:state 64 F)hp stop owns rows:
instance_group s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->
instance_group t stop owns rows.
Proof.
intros Gr Grow D B W;apply(group_data_frame s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S [Lo Hi].
destruct(proj1 Gr r In)as(Ready & Away);destruct(instance_span s hp r seg bytes Ready S)as(_ & End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End Qcr.

Module QAe.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbj QaS Qcr QcU QaX.
Lemma ordered_addresses_distinct {F}(s:state 64 F)hi items:forall lo,
ordered_instances s lo hi items ->List.NoDup(map table_address items).
Proof.
induction items as[|r rs IH];intros lo H;[constructor|];destruct H as(stop & Low & End & Ready & More).
constructor;[|exact(IH stop More)];intro InR;apply in_map_iff in InR as(q & Same & Q).
destruct(ordered_instance_range _ _ _ _ q More Q)as(limit & Bound & _);rewrite Same in Bound;lia.
Qed.
Lemma transaction_addresses_distinct {F}(s t:state 64 F)hp stop owns old fresh:
instance_group s hp owns old ->List.NoDup(map table_address old) ->
w2n hp<=w2n(heap_next hp(n2w 72)) ->ordered_instances t (heap_next hp(n2w 72)) stop fresh ->
List.NoDup(map table_address(old++fresh)).
Proof.
intros G ND Next R;rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(ordered_addresses_distinct _ _ _ _ R).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(ordered_instance_range _ _ _ _ q R Q)as(limit & Bound & _);rewrite Eq in Bound.
pose proof(proj1(proj1 G p P))as Ready.
assert(Seg:instance_segments p(table_address p)88)by(left;auto).
destruct(instance_span s hp p _ _ Ready Seg);lia.
Qed.
End QAe.

Module Qas.
Import Base.
Import words.
Import lemmas.
Import QZ.
Open Scope N_scope.

Inductive builder_region :=
| BuilderArena (base:word 64)
| BuilderKeyBuffer (buf:word 64).

Coercion BuilderArena : word >-> builder_region.

Definition builder_base region:=match region with BuilderArena base|BuilderKeyBuffer base=>base end.
Definition builder_end region (tx:word 64):=match region with
|BuilderArena _=>tx|BuilderKeyBuffer buf=>(buf+n2w 64)%w end.
Definition builder_buffer_binding region (buf:word 64):=match region with
|BuilderArena base=>w2n base<=w2n buf|BuilderKeyBuffer key=>key=buf end.
Lemma bound_key_region region tx buf:
builder_buffer_binding region buf ->w2n buf+64<=w2n tx ->
w2n(builder_base region)<=w2n buf /\w2n buf+64<=w2n(builder_end region tx).
Proof.
destruct region as[base|key];cbn[builder_buffer_binding builder_base builder_end];intros Bound End;[lia|subst key].
rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qas.

Module Qbd.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import QAe.
Import Qas.
Definition withdrawal_block_regions (bs pl rows n log bo arr:word 64)(region:builder_region)(hp b:word 64)(len:N):Prop:=
(b=bs /\len=80) \/(b=pl /\len=64) \/(b=rows /\len=44*w2n n /\0<w2n n) \/
journal_output_regions(block_key_address bs)log bo arr b len \/(b=builder_base region /\len=w2n(builder_end region hp)-w2n(builder_base region)) \/(b=n2w 88 /\len=w2n bs+80-88).
Definition prepared_block_tables {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log builder buf items,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
initialized_builder_tables s builder buf builder_rows /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items /\
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr builder hp)items /\
List.NoDup(map table_address items) /\forall b len,withdrawal_block_regions bs pl rows n log bo arr builder hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem prepare_block_instances {F}(caller s:state 64 F)(hdr:word 64) bs pl rows n bo arr:
state_frame s=state_frame caller ->withdrawal_inputs caller pl rows n bs ->initial_block_tables s bs ->
w2n(block_key_address bs)+64<=w2n hdr ->w2n hdr<=w2n bo ->
Qcb.installed_key_address s ->journal_output_state s bo arr(n2w 0) ->installed_builder_regions s(w2n arr+128) ->
prepared_block_tables s bs pl rows n bo arr.
Proof.
intros Frame (_ & Bs & Pl0 & PlHi & Rows0 & RowsHi & _) (Start & RecEnd & Records) Room Hdr
(owner & G & K) (hp & key & log & owner' & tab & H & Sk & J & Cap & KeyLow & KeyLog & LogBo & BoArr & Fields & Table)
(builder & buf & stop & ArrBuilder & Stop & Al & Space & Buf & Builders).
change(FLOOKUP(globals(state_frame s))(strlit "bs")=Some(ValWord owner))in G;rewrite Frame in G;
change(FLOOKUP(globals caller)(strlit "bs")=Some(ValWord owner))in G;rewrite Bs in G;injection G as <-.
rewrite K in Sk;injection Sk as <-. unfold heap_ptr_at in Stop;rewrite H in Stop;injection Stop as <-.
assert(Base:sourceBase<=w2n bs)by lia.
destruct(record_instances s bs (block_key_address bs) (block_rows++[account_index_table]) (heap_next bs(n2w 80)) ltac:(lia) block_row_compatible Records)
as(items & Rep & Layout).
pose proof(builder_extent s builder_rows buf builder Builders)as BuilderEnd.
exists hp,log,builder,buf,items;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Builders|split;[exact ArrBuilder|split;[lia|split;[exact Rep|]]]]]]].
split.
- apply(ordered_instance_group s (heap_next bs(n2w 80)) (block_key_address bs) hp items _ Layout ltac:(lia)).
intros b len [(-> & ->)|[(-> & ->)|[(-> & -> & _)|[Region|[(-> & ->)|(-> & ->)]]]]];change (w2n(n2w 88:word 64)) with 88 in *;cbn[builder_base builder_end] in *;try(left;lia);try(right;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold journal_bytes,journal_capacity in *;intuition lia.
- split;[exact(ordered_addresses_distinct _ _ _ _ Layout)|]. intros b len [(-> & ->)|[(-> & ->)|[(-> & -> & Pos)|[Region|[(-> & ->)|(-> & ->)]]]]];change (w2n(n2w 88:word 64)) with 88 in *;cbn[builder_base builder_end] in *;try(unfold sourceBase in *;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold journal_bytes,journal_capacity in *;intuition lia.
Qed.
End Qbd.

Module QbU.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Definition plus_tx_record (owns:word 64->N->Prop) (tx b:word 64)(n:N):Prop:=owns b n \/(b=tx /\n=72).
Theorem extend_by_transaction {F}(s t:state 64 F) hp stop owns old fresh:
instance_group s hp owns old ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp+72<=w2n(heap_next hp(n2w 72)) ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
ordered_instances t (heap_next hp(n2w 72)) stop fresh ->
instance_group t stop(plus_tx_record owns hp)(old++fresh).
Proof.
intros G Limit Step Grow Dom Byte Mem Rows.
assert(Old:instance_group t stop owns old).
{ apply(group_data_frame s t hp stop owns old G Grow Dom Byte);intros r b n a InR Seg [A E].
destruct(proj1 G r InR)as(Ready & Sep);destruct Ready as(Base & W & Wide & Contents).
destruct(table_contents_segments _ _ _ _ _ _ Contents Base Wide b n Seg)as(Low & _ & High);apply Mem;lia. }
assert(Span:forall r b n,List.In r old ->instance_segments r b n ->w2n b+n<=w2n hp).
{ intros r b n InR Seg;exact(proj2(instance_span s hp r b n (proj1(proj1 G r InR)) Seg)). }
assert(New:instance_group t stop(plus_tx_record owns hp)fresh).
{ apply(ordered_instance_group t (heap_next hp(n2w 72)) stop stop fresh _ Rows (N.le_refl _)).
intros b n [O|(-> & ->)];left;[specialize(Limit b n O);lia|exact Step]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->apart_from(instance_segments r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(ordered_instance_range _ _ _ _ q Rows J)as(top & Low & End & Ready);
pose proof(proj1(instance_span t top q c k Ready Y));left;lia. }
split.
- intros r InR;apply in_app_or in InR as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Sep);split;[exact Ready|].
intros b n c k [O|(-> & ->)] Seg;[exact(Sep _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
- intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
+ exact(proj2 Old r q I J Ne).
+ exact(apart_instances r q (Cross r q I J)).
+ exact(Cross q r J I).
+ exact(proj2 New r q I J Ne).
Qed.
End QbU.

Module QeS.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Theorem set_group_member {F}(s t:state 64 F)hp owns prefix r suffix key value ret:
instance_group s hp owns(prefix++r::suffix) ->List.NoDup(map table_address (prefix++r::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,query_words key(table_bytes r)cell ->exists b n,other_segments owns (prefix++suffix) b n /\contained_word b n cell) ->
w2n key+table_bytes r<=dimword 64 ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop owns(prefix++replace_arrays r new::suffix) /\
forall b n a,other_segments owns (prefix++suffix) b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros G Unique Bounds Query Fit H Al High M T K V Run.
assert(Front:instance_group s hp owns(r::prefix++suffix)).
{ apply(same_table_members s hp owns (prefix++r::suffix));[intros q X;apply middle_members;exact X|exact G]. }
assert(Ne:forall q,List.In q(prefix++suffix) ->table_address r<>table_address q).
{ intros q Q Eq;rewrite map_app in Unique;cbn[map] in Unique.
pose proof(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique)as N.
apply N;rewrite <-map_app,Eq;apply in_map;exact Q. }
destruct(insert_in_table_group s t hp owns r (prefix++suffix) key value ret Front Ne Bounds Query Fit H Al High M T K V Run)
as(stop & new & P & A & Span & Group & Frame).
exists stop,new;split;[exact P|split;[exact A|split;[exact Span|split;[|exact Frame]]]].
apply(same_table_members t stop owns(replace_arrays r new::prefix++suffix));[intros q Q;apply middle_members;exact Q|exact Group].
Qed.
End QeS.

Module Qbe.
Import Qas.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Definition table_bindings_frame {F}(s t:state 64 F) base width:=
memaddrs t=memaddrs s /\forall a,contained_word base width a ->memory t a=memory s a.
Lemma transfer_table_bindings {F}(s t:state 64 F)base rows items width:
w2n base+width<=dimword 64 ->(forall row,List.In row rows ->record_offset row+8<=width) ->
table_bindings_frame s t base width ->List.Forall2(represents_block_row s base)rows items ->
List.Forall2(represents_block_row t base)rows items.
Proof.
intros Fit Sizes (Dom & Keep) B;induction B as[|row item more tail Entry Rest IH];[constructor|constructor].
- destruct Entry as((D & W) & Len & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Len Str)].
unfold gas_cell;rewrite Keep;[exact W|unfold contained_word;specialize(Sizes row(or_introl eq_refl));rewrite frame_slot_offset;lia].
- apply IH;intros r I;apply Sizes;now right.
Qed.
Lemma preblock_query_covered bs pl rows n log bo arr builder tx key width:
96<=w2n key ->w2n key+width<=w2n bs ->w2n bs+80<=dimword 64 ->
forall a,query_words key width a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a.
Proof.
intros Low End Fit cell(j & J & ->);exists(n2w 88),(w2n bs+80-88);split.
- left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
- unfold contained_word;rewrite(query_cell_address key width j)by lia;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma row_binding_member {F}(s:state 64 F) base specs items row:
List.Forall2(represents_block_row s base)specs items ->List.In row specs ->
exists pre r post,items=pre++r::post /\represents_block_row s base row r.
Proof.
intros H;induction H as[|q item rs tail B H IH];intros InR;[contradiction|].
destruct InR as[<-|InR];[exists [],item,tail;auto|].
destruct(IH InR)as(pre & r & post & -> & K);exists(item::pre),r,post;auto.
Qed.
Lemma updated_row_bindings {F}(s:state 64 F)base specs pre r post a:
List.Forall2(represents_block_row s base)specs(pre++r::post) ->
List.Forall2(represents_block_row s base)specs(pre++replace_arrays r a::post).
Proof.
revert specs;induction pre as[|item ps IH];intros specs B;inversion B;subst;constructor;auto.
Qed.
End Qbe.

Module Qxr.
Import Qba.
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
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import Qn9.
Import Qeg.
Import extra.
Import QajY Qbw QcH Qac Qbq.
Import alignment.
Import Qajl Qoi QaJ QaD Qad Qat Qga Qb9.
Definition warm_final_fields:=match warm_storage_binding with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route system_route_mark warm_final_fields.
Lemma storage_constructor_shape:warm_storage_binding=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)warm_final_fields /\warm_storage_steps=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Import Qai QbJ QaO.
Import SourceSemantics.
Import QOg Qb9.
Lemma warm_storage_pair {F}(s last:state 64 F)msg tab ak:
warm_owner s msg tab ak ->sourceBase<=w2n tab ->follows_route warm_storage_steps warm_storage_binding s system_route last ->
exists u stop,created_table u ak stop 52 56 /\empty_owned_table u ak tab 20 24 no_segments /\
has_word u(strlit "ak")ak /\has_word u(strlit "m")msg /\follows_route warm_final_steps warm_final_fields u system_route last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin ak 52 56 4 _ M Heap ltac:(lia) (proj2 Room) Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[exact(conj H(conj Align(conj Range New)))|split;[|split;[apply bind_same|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact Rest]]]];
apply(empty_header_transport s u ak ak tab 20 24 no_segments Empty (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ B)));
intros off Fit;unfold gas_cell;exact(fresh_table_keeps_cell ent fin ak _ (tab+n2w off)%w M Heap (proj2 Room) ltac:(pose proof(proj1 Room);rewrite frame_slot_offset by(pose proof(w2n_lt ak);lia);lia) B) end end end.
Qed.
Lemma warm_pair_at_wrapper {F}(s last:state 64 F)msg tab ak stop:
created_table s ak stop 52 56 ->empty_owned_table s ak tab 20 24 no_segments ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->
has_word s(strlit "ak")ak ->has_word s(strlit "m")msg ->follows_route warm_final_steps warm_final_fields s system_route last ->
created_table last ak stop 52 56 /\empty_owned_table last ak tab 20 24 no_segments.
Proof.
intros (H & Al & Room & New) Old Low Gap Ak Msg Route.
rewrite(proj1 warm_final_shape),(proj2 warm_final_shape)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(stored_scalar s _ _ (Var Local(strlit "ak")) _ (panSem.Word ak)(increment_eval s _ msg(n2w 160)Msg) Ak W)as(Access & Written & Same).
assert(Keep:forall base, w2n msg+176<=w2n base ->w2n base+88<=w2n stop ->forall off,off<=80 ->gas_cell u base off=gas_cell s base off).
{ intros base BTop End off Size;unfold gas_cell;apply Same;intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia. }
split;[split;[unfold heap_ptr_at;rewrite G;exact H|split;[exact Al|split;[exact Room|]]]|].
- apply(empty_header_transport s u stop stop ak 52 56 no_segments New (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
- apply(empty_header_transport s u ak ak tab 20 24 no_segments Old (N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
Qed.
Theorem initialized_warm_pair input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start system_route last ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->lower<=clock last ->has_word last(strlit "m")msg ->
exists tab ak stop,leaf_table_slot last msg 152 tab /\leaf_table_slot last msg 160 ak /\sourceBase<=w2n tab /\
w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\empty_owned_table last ak tab 20 24 no_segments /\created_table last ak stop 52 56.
Proof.
intros D start Site U P Time Msg.
destruct(published_system_warm_table last msg (reached_system_warm_table input ctxt s0 k last msg lower D Site U P Time Msg) Msg)
as(s & tab & ak & M & W & Slot & Base & Low & New & Route).
assert(Init:warm_owner s msg tab ak)by(exact(conj M(conj W(conj Slot(conj Low New))))).
destruct(warm_storage_pair s last msg tab ak Init Base Route)as(z & stop & Storage & Old & Ak & Zmsg & Rest).
assert(Gap:w2n tab+88<=w2n ak)by exact(proj1(proj1(proj2(proj2 New)))).
destruct(warm_pair_at_wrapper z last msg tab ak stop Storage Old Low Gap Ak Zmsg Rest)as(Final & Other).
destruct(warm_owner_after_storage s last msg tab ak Init Base Route)as(u & bound & Own & Key & Ext & End).
destruct(warm_owner_at_wrapper u last msg tab bound ak Own Key End)as((_ & _ & Field & _) & Pub).
exists tab,ak,stop;exact(conj Field(conj Pub(conj Base(conj Low(conj Gap(conj Other Final)))))).
Qed.
End Qxr.

Module Qbn.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Definition add_interval (owns:word 64->N->Prop)(lo hi b:word 64)n:=owns b n \/(b=lo /\n=w2n hi-w2n lo).
Lemma extend_ordered_tables {F}(s t:state 64 F)hp first stop owns old fresh:
instance_group s hp owns old ->List.NoDup(map table_address old) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp<=w2n first ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->ordered_instances t first stop fresh ->
instance_group t stop(add_interval owns hp first)(old++fresh) /\List.NoDup(map table_address(old++fresh)).
Proof.
intros G ND Bound Lo Dom Byte Mem Rows;pose proof(ordered_extent _ _ _ _ Rows)as End.
assert(Span:forall r b n,List.In r old ->instance_segments r b n ->w2n b+n<=w2n hp)
by(intros r b n I Sg;exact(proj2(instance_span s hp r b n (proj1(proj1 G r I))Sg))).
assert(Old:instance_group t stop owns old).
{ apply(group_data_frame s t hp stop owns old G ltac:(lia) Dom Byte);intros r b n a I Seg [L E];specialize(Span r b n I Seg);apply Mem;lia. }
assert(New:instance_group t stop(add_interval owns hp first)fresh).
{ apply(ordered_instance_group t first stop stop fresh _ Rows (N.le_refl _)).
intros b n [O|(-> & ->)];left;[specialize(Bound b n O);lia|lia]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->apart_from(instance_segments r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(ordered_instance_range _ _ _ _ q Rows J)as(top & Low & E & Ready).
pose proof(proj1(instance_span t top q c k Ready Y));left;lia. }
split.
- split.
+ intros r R;apply in_app_or in R as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Apart);split;[exact Ready|].
intros b n c k [O|(-> & ->)] Seg;[exact(Apart _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
+ intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
* exact(proj2 Old r q I J Ne).
* exact(apart_instances r q (Cross r q I J)).
* exact(Cross q r J I).
* exact(proj2 New r q I J Ne).
- rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(ordered_addresses_distinct _ _ _ _ Rows).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(ordered_instance_range _ _ _ _ q Rows Q)as(limit & Lower & _);rewrite Eq in Lower.
specialize(Span p (table_address p)88 P ltac:(left;split;reflexivity));lia.
Qed.
End Qbn.

Module QE6.
Import Qas.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbd QbU QiX Qdi QaX Qb8.
Import alignment.
Import QAe.
Lemma block_bindings_older {F}(s t:state 64 F)bs hp items:
88<=w2n bs ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->older_words s t hp ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])items.
Proof.
intros Low End Dom Cells H;set(rs:=block_rows++[account_index_table])in *.
assert(B:forall row,List.In row rs ->record_offset row+8<=80).
{ unfold rs;intros row InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity]. }
clearbody rs;induction H as[|r item rs items Pair Tail IH];[constructor|constructor].
- destruct Pair as((D & Slot) & Size & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Size Str)].
specialize(B r(or_introl eq_refl));unfold gas_cell;rewrite Cells;[exact Slot| |];rewrite frame_slot_offset;pose proof(w2n_lt hp);lia.
- apply IH;intros r' InR;apply B;now right.
Qed.
Theorem fresh_block_transaction_instances {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->prepared_block_tables s bs pl rows n bo arr ->
exists hp stop log builder old fresh,heap_ptr_at s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row t hp)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group t stop(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0 (hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,log,builder,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bind).
- split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Group Unique ltac:(lia) Layout)|].
split.
+ apply(extend_by_transaction s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
End QE6.

Module QbN.
Import Qas.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbd QbU QiX Qdi QaX Qb8.
Import alignment.
Import QAe.
Import QE6.
Definition active_block_transaction_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.NoDup(map table_address(old++fresh)) /\instance_group s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Theorem returning_fresh_table_group {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
prepared_block_tables s bs pl rows n bo arr ->exists tx log builder,active_block_transaction_tables t bs pl rows n bo arr tx log builder.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(fresh_block_transaction_instances start s t lower bs pl rows n bo arr M Base At U P Cut Run Low Init)
as(tx & hp & log & builder & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,log,builder,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
End QbN.

Module Qaw.
Import Qas.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Definition message_table_regions bs pl rows n bo arr tx log builder fence first:=
add_interval(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)fence first.
Definition active_message_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma install_message_tables {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak stop:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->heap_ptr_at s fence ->w2n fence<=w2n msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
leaf_table_slot t msg 152 first ->leaf_table_slot t msg 160 ak ->sourceBase<=w2n first ->w2n msg+176<=w2n first ->
w2n first+88<=w2n ak ->empty_owned_table t ak first 20 24 no_segments ->created_table t ak stop 52 56 ->
active_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (h & old & fresh & H & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & ND & Gr & Bounds) Ptr Fence Dom Byte Keep BG TG One Two Low Msg Gap E1 (Stop & An & Room & E2).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
set(a:=Build_record_table 152 20 24 4);set(k:=Build_record_table 160 52 56 4).
assert(Ca:row_compatible a)by(unfold a,row_compatible,table_key_width;cbn;intuition (vm_compute;congruence)).
assert(Ck:row_compatible k)by(unfold k,row_compatible,table_key_width;cbn;intuition (vm_compute;congruence)).
destruct(empty_row_instance t first ak a Low Ca E1)as(r & Ar & Sr & Wr & Ready).
destruct(empty_row_instance t ak stop k ltac:(lia) Ck E2)as(q & Aq & Sq & Wq & Ready2).
assert(Ord:ordered_instances t first stop[r;q]).
{ exists ak;rewrite Ar;split;[lia|split;[exact Gap|split;[exact Ready|]]].
exists stop;rewrite Aq;split;[lia|split;[exact(proj1 Room)|split;[exact Ready2|apply N.le_refl]]]. }
destruct(extend_ordered_tables s t fence first stop _ (old++fresh)[r;q] Gr ND (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) Dom Byte Keep Ord)as(Group & Unique).
exists stop,old,fresh,[r;q];split;[exact Stop|split;[exact An|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Fence|split;[exact Msg|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* change(List.Forall2(represents_block_row t msg)[a;k][r;q]);constructor;[unfold represents_block_row;rewrite Ar;auto|constructor;[unfold represents_block_row;rewrite Aq;auto|constructor]].
* split;[exact Group|split;[exact Unique|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O);lia|].
assert(Base:88<=w2n bs)by(exact(proj1(Bounds bs 80 (or_introl(or_introl(conj eq_refl eq_refl))))));lia.
Qed.
End Qaw.

Module QaH.
Import Qb8 Qa3.
Import alignment.
Import Qbw Qaz.
Import Qbd.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qev Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU QaX.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw Qeh.
Definition reusable_instance_ready {F}(s:state 64 F)hp r:=
sourceBase<=w2n(table_address r) /\table_key_width(table_bytes r) /\8<=table_stride r /\
reusable_table_contents s hp (table_address r)(table_bytes r)(table_stride r)(table_arrays_at r).
Definition reusable_instance_group {F}(s:state 64 F)hp (owns:word 64->N->Prop) rows:=
(forall r,List.In r rows ->reusable_instance_ready s hp r /\apart_from owns r) /\
forall r q,List.In r rows ->List.In q rows ->table_address r<>table_address q ->apart_from(instance_segments q)r.
Definition runtime_message_tables {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
reusable_instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem seed_runtime_group {F}(s:state 64 F) hp owns rows:
instance_group s hp owns rows ->reusable_instance_group s hp owns rows.
Proof.
intros(Items & Pairs);split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Stride & Contents) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Stride|now apply fresh_contents_reusable]]]|exact Apart].
Qed.
Theorem seed_runtime_message {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & B & T & W & Group & ND & Owned).
exists hp,old,fresh,warm;repeat first[assumption|apply seed_runtime_group;exact Group|split].
Qed.
End QaH.

Module QaIy.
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
Import QlJ Qa9 QaF QaN Qt7 Qfz QId Qkw Qfv Qdt Qaj QY.
Import Qad Qae.
Record deposit_buffer_bounds (floor base used cap hp:word 64):Prop:={
deposit_base_above_floor:w2n floor<=w2n base;
deposit_used_within_capacity:w2n used<=w2n cap;
deposit_capacity_allocated:w2n base+w2n cap<=w2n hp;
deposit_heap_bounded:w2n hp<=w2n heap_limit
}.
Definition next_deposit_size (used:word 64):=(used+n2w 192)%w.
Definition next_deposit_capacity (cap:word 64):=(cap*n2w 2+n2w 1024)%w.
Lemma deposit_amounts_exact floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(next_deposit_size used)=w2n used+192 /\w2n(next_deposit_capacity cap)=2*w2n cap+1024.
Proof.
intros[F U C Top];change(w2n hp<=2952790016)in Top.
unfold next_deposit_size,next_deposit_capacity,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 192:word 64))with 192;change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1024:word 64))with 1024.
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma deposit_bounds_grow floor base used cap hp next:
deposit_buffer_bounds floor base used cap hp ->w2n hp+w2n(next_deposit_capacity cap)<=w2n next ->w2n next<=w2n heap_limit ->
deposit_buffer_bounds floor hp used(next_deposit_capacity cap)next /\ w2n(next_deposit_size used)<=w2n(next_deposit_capacity cap).
Proof.
intros Inv Room Bound;destruct(deposit_amounts_exact _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv;split;[constructor|];lia.
Qed.
Lemma deposit_bounds_append floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(next_deposit_size used)<=w2n cap ->
let dst:=(base+used)%w in w2n dst=w2n base+w2n used /\w2n floor<=w2n dst /\w2n dst+192<=w2n hp /\
deposit_buffer_bounds floor base(next_deposit_size used)cap hp.
Proof.
intros Inv Room dst;destruct(deposit_amounts_exact _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv.
assert(Addr:w2n dst=w2n base+w2n used)by(unfold dst,word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
split;[exact Addr|split;[lia|split;[lia|constructor;lia]]].
Qed.
End QaIy.

Module QM5.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Lemma fresh_transaction_request_output {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->88<=w2n bo ->request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof.
intros M B At U P Time Run BoLow (hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Time Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(reached_fresh_tx_records start s t M B At Run)as(owner & stop & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
exists stop,buf,bs,tab;split;[exact Q|split;[rewrite(run_keeps_key _ _ Stable (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name QcB.fresh_tx_call=true) _ _ Run);exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (base & Pr & Fits & Hi) & Cells);rewrite H in Pr;injection Pr as <-.
split;[rewrite(run_keeps_key _ _ (proj1 output_tail_keeps_record) (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key(strlit "bo")outside_block_execution QcB.fresh_tx_call=true) _ _ Run);exact Bo|split;[exact Ends|split]].
+ exists stop;split;[exact Q|lia].
+ intros j v Member;destruct(Cells _ _ Member)as(Size & Dom & W);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
destruct Frame as(_ & _ & _ & Keep);unfold gas_cell;rewrite Keep;[exact W| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(enlarge_block_cap t hp stop bs tab _);[exact(prefix_keeps_owned_block s t hp hp bs tab _ Frame (N.le_refl _) Rows)|lia].
Qed.
End QM5.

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
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa9 QL3 QL4 QQz Qes QwX Qat Qkk QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import QDD Qa1r QaZ8 Qae Qad QaB QaZ.
Import Qa5l QazR QaA QoP QSH QU.
Import Qao QaK7 QaD Qa5m QaSu Qao0 QaoG QaYR Qi1 QSP Q5T QG QJ Qaf Qau QcA Qab Qa32.
Import Qe3 Qms Q3j.
Import QaIy QZ QY Qdr QG1.
Import QM5 QcB QaO Qai.
Import SourceSemantics Parameters.

Import lemmas.
Lemma allocated_output_lower {F}(s:state 64 F) bo arr idx:
mapped s ->request_output_state s bo arr idx ->88<=w2n bo.
Proof.
intros M(hp & buf & bs & tab & Pt & K & Low & Gap & (Bo & End & (h & P & Fits & Hi) & Cells) & Rows).
destruct(Cells 56 arr (or_introl eq_refl))as(_ & D & W);rewrite(proj2 M)in D.
assert(Addr:w2n(bo+n2w 56)%w=w2n bo+56)by(apply frame_slot_offset;pose proof(w2n_lt h);lia).
unfold ordinaryDomain in D;apply pan_globalsProof.in_addresses in D as(i & E & Range).
change(i<3888119741)in Range;change((bo+n2w 56)%w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
apply(f_equal w2n)in E;rewrite Addr,word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in E;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma reached_fresh_request_output {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->request_output_state s bo arr idx ->request_output_state t bo arr idx.
Proof. intros M B At U P Cut Run O;exact(fresh_transaction_request_output start s t lower bo arr idx M B At U P Cut Run (allocated_output_lower _ _ _ _ (path_mapped _ _ _ _ M At)O) O). Qed.
End Qazv.

Module QNK.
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
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Local Abbreviation find_body:=(function_body guestFn_htab_find_leaf).
Lemma empty_get_returns_value {F}(s t:state 64 F) tab key ret:
code s=guest_table ->FLOOKUP(locals s)(strlit "key")=Some key ->has_word s(strlit "t")tab ->
root_known_empty s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
pose proof(empty_lookup_returns en z tab v eq_refl Empty Call) as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x) in * end.
assert(L:has_word cont(strlit "leaf")(n2w 0)) by(unfold cont,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;
cbn [evaluate_body eval] in Tail;rewrite L in Tail.
change(evaluate(panLang.Return lookup_missing,cont)=(Some(panSem.Return ret),u)) in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _)) in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u)) in Tail.
now injection Tail.
Qed.
Local Abbreviation destroy:=(function_body guestFn_destroy_storage).
Definition empty_transaction_storage {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 32 tab /\root_known_empty s tab.
Lemma destroy_storage_empty_frame {F}(s t:state 64 F) ret:
mapped s ->empty_transaction_storage s ->evaluate(destroy,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros M(ts & tab & Ts & (Slot & Stored) & Empty) Run.
change destroy with(Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 32)]))
(match destroy with Dec _ _ _ q=>q|_=>Skip end))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & LoadedValue & Tail & ->).
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One (ts+(n2w 32+n2w 0))%w (memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold gas_cell in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & old & z & fin & A & L & Get & Rest & ->).
change(extra.OPT_MMAP(eval entry)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply bind_same);rewrite T in A.
destruct(eval entry(Var Local(strlit "addr")))as[a|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;change(lookup_code(code s)(strlit "htab_get")[ValWord tab;a]=Some(pc,(ls,rt)))in LL;rewrite(proj1 M)in LL;pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) [ValWord tab;a]pc ls rt LL (set_locals ls(dec_clock entry))z _ (proj1 M)Get)as Data.
unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool eqn:Shape in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Get with evaluate(_,?en)=_=>assert(Eq:old=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])by
(apply(empty_get_returns_value en z tab a old(proj1 M));[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Empty|exact Get])end;subst old.
lazymatch type of Rest with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body eval]in Rest;rewrite Miss in Rest.
rewrite(evaluate_eqn(panLang.Return _))in Rest.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals cont)=(Some(panSem.Return ret),fin))in Rest.
injection Rest as _ <-;exact Data.
Qed.
End QNK.

Module Qayy.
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
Import Parameters.
Import QNK QaG Qdi QaS QcB QJ QG Qdn QaJ Qbw Qb9.
Definition empty_storage_cells(ts tab:word 64):=separating_conjunction
(word_points_to (ts+n2w 32)%w (Word tab)) (word_points_to (tab+n2w 56)%w (Word(n2w 0))).
Lemma fresh_storage_cells {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->
exists ts tab,FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\ memaddrs t(ts+n2w 32)%w /\ holds(empty_storage_cells ts tab)(memory t).
Proof.
intros M B At Run;destruct(fresh_record_geometry start s t M B At Run)as(ts & hp & Low & Step & Ts & H & A & Bound & Rows).
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member Rows)as(tab & stop & Gap & ((Dom & Val) & Size & ks & ns & ord & half & Layout & Head & Root & Rest) & Limit).
change(memory t(ts+n2w 32)%w=Word tab)in Val;change(memory t(tab+n2w 56)%w=Word(n2w 0))in Root.
exists ts,tab;split;[exact Ts|split;[exact Dom|]];split;[|exact(conj Val Root)].
intros a E1 E2;change(a=(ts+n2w 32)%w)in E1;change(a=(tab+n2w 56)%w)in E2;rewrite <-E1 in Val;rewrite <-E2 in Root;rewrite Val in Root;injection Root as Eq;rewrite Eq,Step in Gap;change(w2n ts+72<=0)in Gap;lia.
Qed.
End Qayy.

Module Qaze.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Definition withdrawal_storage_layout {F}(s:state 64 F) (log hp ts tab:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\memaddrs s(ts+n2w 32)%w /\holds(empty_storage_cells ts tab)(memory s) /\
w2n log+journal_bytes<=w2n ts /\w2n ts+72<=w2n tab /\w2n tab+88<=w2n hp.
Theorem initialized_withdrawal_journal {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
journal_output_state t bo arr idx /\exists log hp ts storage,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
heap_ptr_at t hp /\withdrawal_storage_layout t log hp ts storage.
Proof.
intros M B At U P Cut Run S;pose proof(reached_fresh_request_output start s t lower bo arr idx M B At U P Cut Run(journal_output_forget _ _ _ _ S))as Weak.
destruct S as(hp & buf & log & bs & tab & H & Sk & J & Cap & Low & Before & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct Weak as(old & key & b & bt & Oh & Ok & _ & _ & Out & _).
pose proof(proj1 Rows)as Bs.
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name QcB.fresh_tx_call=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Check;exact(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)Check _ _ Run). }
destruct journal_globals_fixed as[J0 Cap0];assert(Jt:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Stable _ J0 eq_refl);exact J).
split.
- exists stop,buf,log,bs,tab;split;[exact Q|split;[|split;[exact Jt|split;[rewrite(Stable _ Cap0 eq_refl);exact Cap|split;[exact Low|split;[exact Before|split;[exact Past|split;[exact Gap|split;[exact Out|]]]]]]]]].
+ destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _);rewrite(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name QcB.fresh_tx_call=true) _ _ Run);exact Sk.
+ apply(enlarge_block_cap t hp stop bs tab _);[exact(prefix_keeps_owned_block s t hp hp bs tab _ Frame (N.le_refl _) Rows)|lia].
- set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member New)as(storage & sz & L & ((Dom & Read) & Size & ks & ns & ord & half & _ & _ & Root & _) & Limit).
destruct(fresh_storage_cells start s t M B At Run)as(ts' & tab' & Ts' & _ & Cells).
rewrite Ts in Ts';injection Ts' as <-;pose proof(proj1(proj2 Cells))as Val;change(memory t(hp+n2w 32)%w=Word tab')in Val;change(memory t(hp+n2w 32)%w=Word storage)in Read;rewrite Read in Val;injection Val as <-.
destruct Fields as(_ & _ & (h & P0 & Fit & Hi) & _);rewrite H in P0;injection P0 as <-.
exists log,stop,hp,storage;split;[exact Jt|split;[exact Q|]];split;[exact Ts|split;[exact Dom|split;[exact Cells|lia]]].
Qed.
End Qaze.

Module QawT.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q3j Qg7 Qjb.
Import alignment.
Import QcV Qcg Qei QcF QaD.
Import QaX.
Import QgC.
Import Qar Qi1 QaJ Qb9.
Import Qbj Qb4 QaE Qe3 QSP Qdi Qdn QaS.
Definition withdrawal_regions buf log bs bo arr ts storage b n:=
journal_output_regions buf log bo arr b n \/ (b=bs /\n=80) \/(b=ts /\n=72) \/(b=storage /\n=88) \/
(b=n2w sourceBase /\n=w2n bs-sourceBase).
Lemma initial_withdrawal_group {F}(s:state 64 F)buf log bs bt bo arr ts hp:
owned_block_read_layout s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(heap_next ts(n2w 72))=w2n ts+72 ->records_in_order s ts(heap_next ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,leaf_table_slot s ts 8 rd /\leaf_table_slot s ts 16 wr /\leaf_table_slot s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
instance_group s hp(withdrawal_regions buf log bs bo arr ts storage)[address_table bt a;address_table rd d;address_table wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct Rows as(rd & endr & Rlo & Read & Rtop & wr & endw & Wlo & Write & Wtop & More).
set(r:=Build_record_table 32 20 24 8).
assert(I:List.In r (List.tl(List.tl tx_rows)))by(unfold r;cbn[tx_rows List.In List.tl];tauto).
destruct(ordered_row_member _ _ _ _ _ r I More)as(storage & ends & Slo & (Slot & Sl & _) & Stop).
destruct Read as(Rslot & Rsize & Rt);destruct Write as(Wslot & Wsize & Wt).
destruct(block_address_instance _ _ _ _ _ Block)as(a & A & AS).
pose proof Block as(_ & _ & BLow & BGap & BTop & _).
change(w2n sponge_frontier)with 2701132496 in BLow.
assert(Lr:sourceBase<=w2n rd)by(unfold sourceBase;lia);assert(Lw:sourceBase<=w2n wr)by(unfold sourceBase;lia).
destruct(initial_address_instance _ _ _ _ Rt Lr)as(d & R & _);destruct(initial_address_instance _ _ _ _ Wt Lw)as(e & W & _).
set(block:=address_table bt a)in *;set(read:=address_table rd d)in *;set(write:=address_table wr e)in *.
assert(Span:forall b n,instance_segments block b n ->w2n bt<=w2n b /\w2n b+n<=w2n ts)by(intros;apply(instance_span _ _ _ _ _ A);assumption).
assert(Sr:forall b n,instance_segments read b n ->w2n rd<=w2n b /\w2n b+n<=w2n endr)by(intros;apply(instance_span _ _ _ _ _ R);assumption).
assert(Sw:forall b n,instance_segments write b n ->w2n wr<=w2n b /\w2n b+n<=w2n endw)by(intros;apply(instance_span _ _ _ _ _ W);assumption).
assert(Bbase:sourceBase<=w2n bs)by(unfold sourceBase;lia).
assert(Sbase:w2n(n2w sourceBase:word 64)=sourceBase)by reflexivity.
assert(Ab:apart_from(withdrawal_regions buf log bs bo arr ts storage)block).
{ intros b n c k [J|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;[exact(AS _ _ _ _ J C)| | | |];destruct(Span c k C);unfold segment_apart;lia. }
assert(Ar:apart_from(withdrawal_regions buf log bs bo arr ts storage)read).
{ intros b n c k [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;
destruct(Sr c k C);unfold segment_apart;lia. }
assert(Aw:apart_from(withdrawal_regions buf log bs bo arr ts storage)write).
{ intros b n c k [[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]] C;
destruct(Sw c k C);unfold segment_apart;lia. }
assert(BR:apart_from(instance_segments block)read)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sr _ _ Y);left;lia).
assert(BW:apart_from(instance_segments block)write)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sw _ _ Y);left;lia).
assert(RW:apart_from(instance_segments read)write)by(intros b n c k X Y;destruct(Sr _ _ X);destruct(Sw _ _ Y);left;lia).
exists rd,wr,storage,a,d,e;split;[exact Rslot|split;[exact Wslot|split;[exact Slot|split;[lia|split;[lia|split;[lia|split;[lia|]]]]]]].
split;[intros q [<-|[<-|[<-|[]]]];split;first[apply(instance_grow_floor s _ hp block A);lia|apply(instance_grow_floor s _ hp read R);lia|apply(instance_grow_floor s _ hp write W);lia|assumption]|].
intros p q [<-|[<-|[<-|[]]]][<-|[<-|[<-|[]]]] Ne;first[contradiction|assumption|apply apart_instances;assumption].
Qed.
End QawT.

Module Qyg.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Record withdrawal_addresses:= {w_buf:word 64;w_log:word 64;w_bs:word 64;w_bt:word 64;w_ts:word 64;w_rd:word 64;w_wr:word 64;w_storage:word 64}.
Definition withdrawal_owned w bo arr:=withdrawal_regions(w_buf w)(w_log w)(w_bs w)bo arr(w_ts w)(w_storage w).
Definition withdrawal_tables {F}(s:state 64 F)bo arr idx w:=
exists hp a d e,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)sk_key=Some(ValWord(w_buf w)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord(w_log w)) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord(w_bs w)) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord(w_ts w)) /\
88<=w2n(w_buf w) /\w2n(w_buf w)+64<=w2n(w_log w) /\w2n(w_log w)+journal_bytes<=w2n bo /\
w2n bo+88<=w2n arr /\w2n arr+128<=w2n(w_ts w) /\w2n sponge_frontier<=w2n(w_bs w) /\
w2n(w_bs w)+80<=w2n(w_bt w) /\w2n(w_bt w)+88<=w2n(w_ts w) /\
w2n(w_ts w)+72<=w2n(w_rd w) /\w2n(w_rd w)+88<=w2n(w_wr w) /\
w2n(w_wr w)+88<=w2n(w_storage w) /\w2n(w_storage w)+88<=w2n hp /\
output_fields s bo(w2n arr+128)[(56,arr);(64,idx)] /\leaf_table_slot s (w_bs w)72(w_bt w) /\
leaf_table_slot s(w_ts w)8(w_rd w) /\leaf_table_slot s(w_ts w)16(w_wr w) /\
leaf_table_slot s(w_ts w)32(w_storage w) /\(root_known_empty s(w_storage w) /\gas_cell s(w_storage w)24=Word(n2w 0)) /\
(forall b n,journal_output_regions(w_buf w)(w_log w)bo arr b n ->segment_apart b n(w_bs w)80) /\
instance_group s hp(withdrawal_owned w bo arr)[address_table(w_bt w)a;address_table(w_rd w)d;address_table(w_wr w)e].
Theorem fresh_withdrawal_tables {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QcB.fresh_tx_call s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock s ->
evaluate(QcB.fresh_tx_call,s)=(None,t) ->journal_output_state s bo arr idx ->
exists w,withdrawal_tables t bo arr idx w.
Proof.
intros M B At U P Cut Run S;pose proof(initialized_withdrawal_journal start s t lower bo arr idx M B At U P Cut Run S)as(Post & _).
destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(prefix_keeps_owned_block s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
destruct(initial_withdrawal_group t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New)
as(rd & wr & storage & a & d & e & Sr & Sw & Ss & LR & LW & LS & Upper & Group).
destruct(fresh_storage_cells start s t M B At Run)as(ts' & tab & T0 & _ & _ & V0 & Root).
rewrite Ts in T0;injection T0 as <-;change(gas_cell t hp 32=Word tab)in V0;rewrite(proj2 Ss)in V0;injection V0 as <-.
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(ordered_row_member _ _ _ _ _ row Member New)as(tab0 & frontier & Gap0 & ((Dom & Slot) & Size & ks & ns & ord & half & Layout & Head & Empty & Rest) & Limit0).
change(gas_cell t hp 32=Word tab0)in Slot;rewrite(proj2 Ss)in Slot;injection Slot as <-.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
assert(EmptyCount:root_known_empty t storage /\gas_cell t storage 24=Word(n2w 0))by(exact(conj Root Count)).
destruct Post as(h' & k & j & b & tab & H' & Sk' & J' & Cap' & _ & _ & _ & _ & Out & _).
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
assert(Sk1:FLOOKUP(globals t)sk_key=Some(ValWord buf))by(rewrite(run_keeps_key _ _ Closed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key sk_key after_init_name QcB.fresh_tx_call=true) _ _ Run);exact Sk).
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(J1:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(run_keeps_key _ _ Fixed (_,s)(path_code _ _ (proj1 M) _ _ At)(eq_refl:keeps_key(strlit "journal") after_init_name QcB.fresh_tx_call=true) _ _ Run);exact J).
destruct Old as(Bs & Bslot & Floor & Bgap & BTend & Apart & _).
exists(Build_withdrawal_addresses buf log bs bt hp rd wr storage);exists stop,a,d,e.
cbn[w_buf w_log w_bs w_bt w_ts w_rd w_wr w_storage withdrawal_owned].
pose proof(proj2 Span)as Limit.
repeat first[exact Group|exact EmptyCount|exact Root|exact Apart|split;[assumption|]].
Qed.
End Qyg.

Module Qfl.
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
Import QdO Qam.
Import QdB Qj3 Qe8 Qjz.
Import Qap QcL.
Import QWk QXw QAM QbI QeE.
Import QWR Qi1.
Import QSH QXN.
Import Q5T QSP QG1 QXZ QiX QcB QaO Qai Qbb Qbv Qaf QG Qav Qbx.
Import QoP Qms Qaj0 Qdr QfV QY QZ.
Import Qb4 QfE QaE Qazv Qayy Qdi QaJ Qbw QaS QaG.
Import Qaze Qbj QawT QaX Qar.
Import Qyg Qcr Qe3 Qn8 Qah.
Definition withdrawal_globals:=List.map strlit ["sk_buf";"journal";"journal_cap";"bs";"ts";"bo"].
Definition withdrawal_global_frame {F}(s t:state 64 F):=forall k,List.In k withdrawal_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Example setter_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k setter_family)(functions guestAst) && keeps_key k setter_family(function_body guestFn_htab_set))withdrawal_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma set_frames_withdrawal_globals {F}(s t:state 64 F)rv:code s=guest_table ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->withdrawal_global_frame s t.
Proof. intros C Run k In;pose proof setter_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All k In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,s) C Check _ _ Run). Qed.
Definition header_segment w bo b n:=(b=w_bs w /\n=80) \/(b=w_ts w /\n=72) \/(b=bo /\n=72) \/(b=w_storage w /\n=88).
Definition header_words_frame {F}(s t:state 64 F)w bo:=forall b n a,header_segment w bo b n ->contained_word b n a ->memory t a=memory s a.
Lemma header_segment_owned w bo arr b n:header_segment w bo b n ->withdrawal_owned w bo arr b n.
Proof. intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold withdrawal_owned,withdrawal_regions,journal_output_regions,request_output_regions;auto 8. Qed.
Definition withdrawal_table_list w a d e:=[address_table(w_bt w)a;address_table(w_rd w)d;address_table(w_wr w)e].
Lemma withdrawal_tables_transfer {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->heap_ptr_at s hp ->heap_ptr_at t next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
withdrawal_global_frame s t ->memaddrs t=memaddrs s ->header_words_frame s t w bo ->
(exists a d e,instance_group t next(withdrawal_owned w bo arr)(withdrawal_table_list w a d e)) ->
withdrawal_tables t bo arr idx w.
Proof.
intros(old & aa & dd & ee & Hold & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & St & (Root & Count) & Sep & Gr) Hp Ht At Span Gl D W (a & d & e & New).
unfold heap_ptr_at in Hold,Hp;rewrite Hp in Hold;injection Hold as <-.
assert(Word:forall b n i,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->gas_cell t b i=gas_cell s b i).
{ intros b n i H Off Bound;unfold gas_cell;apply(W b n _ H);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Slot:forall b n i v,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->leaf_table_slot s b i v ->leaf_table_slot t b i v).
{ intros b n i v H Off Bound (Dom & V);split;[now rewrite D|rewrite(Word b n i H Off Bound);exact V]. }
assert(O:output_fields t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ destruct Out as(Bo & Limit & _ & Fields);split;[rewrite(Gl (strlit "bo")ltac:(cbv[withdrawal_globals List.map List.In];tauto));exact Bo|split;[exact Limit|split;[exists next;split;[exact Ht|lia]|]]].
intros i v In;destruct(Fields _ _ In)as(Sz & X);split;[exact Sz|apply(Slot bo 72 i v);[unfold header_segment;auto|destruct In as[[= <- <-]|[[= <- <-]|[]]];lia|lia|exact X]]. }
assert(B':leaf_table_slot t(w_bs w)72(w_bt w))by(apply(Slot _ 80);[unfold header_segment;auto|lia|lia|exact Bslot]).
assert(R':leaf_table_slot t(w_ts w)8(w_rd w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Rd]).
assert(W':leaf_table_slot t(w_ts w)16(w_wr w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Wr]).
assert(S':leaf_table_slot t(w_ts w)32(w_storage w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact St]).
assert(E':root_known_empty t(w_storage w))by(unfold root_known_empty;rewrite(Word _ 88 56);[exact Root|unfold header_segment;auto|lia|lia]).
assert(C':gas_cell t(w_storage w)24=panSem.Word(n2w 0))by(rewrite(Word _ 88 24);[exact Count|unfold header_segment;auto|lia|lia]).
assert(EmptyCount:root_known_empty t(w_storage w) /\gas_cell t(w_storage w)24=panSem.Word(n2w 0))by(exact(conj E' C')).
exists next,a,d,e;pose proof(proj2 Span)as Top;assert(Limit:w2n(w_storage w)+88<=w2n next)by lia.
repeat first[exact New|exact Sep|exact EmptyCount|exact E'|split;[assumption|]|split;[rewrite Gl by(cbv[withdrawal_globals sk_key List.map List.In];tauto);assumption|]].
Qed.
End Qfl.

Module Qrj.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Definition same_instance_field(r q:table_instance):=table_address r=table_address q /\table_bytes r=table_bytes q /\table_stride r=table_stride q.
Lemma replaced_binding_list pre r post a:
List.Forall2 same_instance_field(pre++r::post)(pre++replace_arrays r a::post).
Proof.
induction pre as[|h ps IH];cbn[app];constructor;try(red;repeat split;reflexivity);try assumption.
induction post as[|h ps IH];constructor;[red;repeat split;reflexivity|exact IH].
Qed.
Lemma split_bound_lists (xs ys:list table_instance):forall zs,List.Forall2 same_instance_field(xs++ys)zs ->
exists a b,zs=a++b /\List.Forall2 same_instance_field xs a /\List.Forall2 same_instance_field ys b.
Proof.
induction xs as[|h xs IH];intros zs H.
- exists [],zs;split;[reflexivity|split;[constructor|exact H]].
- inversion H as[|p q rest tail B More];subst;destruct(IH tail More)as(a & b & -> & X & Y).
exists(q::a),b;split;[reflexivity|split;[constructor;assumption|exact Y]].
Qed.
Lemma same_field_bindings {F}(s:state 64 F)base specs items:
List.Forall2(represents_block_row s base)specs items ->forall ys,List.Forall2 same_instance_field items ys ->
List.Forall2(represents_block_row s base)specs ys.
Proof.
intros H;induction H as[|r p rs ps B More IH];intros ys Eq;inversion Eq;subst;constructor.
- match goal with S:same_instance_field _ _ |- _=>destruct S as(A & L & W);unfold represents_block_row in *;rewrite <-A,<-L,<-W;exact B end.
- apply IH;assumption.
Qed.
Lemma same_field_addresses xs ys:List.Forall2 same_instance_field xs ys ->map table_address xs=map table_address ys.
Proof. induction 1 as[|p q ps qs (A & _) More IH];[reflexivity|cbn;now rewrite A,IH]. Qed.
End Qrj.

Module Qco.
Import Qb8 Qa3.
Import alignment.
Import Qbd Qbw Qaz.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qbj QaS Qcr QcU QaX.
Lemma tx_row_compatible r:List.In r tx_rows ->row_compatible r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold row_compatible,table_key_width;cbn[record_key_size record_stride];intuition (vm_compute;congruence). Qed.
Import QAe QbU Qbe.
Import Qxr Qbn Qa2 QbN.
Import Qaw.
Definition message_tables_owning {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
instance_group s hp owns((old++fresh)++warm) /\List.NoDup(map table_address((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma reserve_message_buffer {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
message_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp+24<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
message_tables_owning t bs tx msg fence first(add_interval owns hp stop).
Proof.
intros (h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Ptr Stop Al Span BG TG Dom Byte Keep.
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* destruct(extend_ordered_tables s t hp stop stop owns ((old++fresh)++warm) [] Gr Unique (fun b n O=>proj2(proj2(Bounds b n O))) ltac:(lia) Dom Byte Keep ltac:(cbn;lia))as(G & _).
rewrite app_nil_r in G;split;[exact G|split;[exact Unique|]].
intros b l [O|(-> & ->)];[specialize(Bounds b l O);lia|lia].
Qed.
End Qco.

Module Qjm.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.

Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.

Import QiN QjN.

Import Qki Qkj.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QjQ Qei Qam Qe8.
Import QcT Qdt QaD QbI.
Import QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP QY.
Import QCq Qg7 Qeh QaX Qoa.
Theorem reusable_contents_frame {F}(s t:state 64 F)hp stop tab size stride lanes a:
reusable_table_contents s hp tab size stride a ->w2n hp<=w2n stop ->table_key_width size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,array_segments tab stride a b n ->contained_word b n cell ->memory t cell=memory s cell) ->
reusable_table_contents t stop tab size stride a.
Proof.
intros(Min & Al & An & Ao & End & pos & next & live & slots & Layout & Head & Pool & Balance & Nx & Bound & Shape) Grow Width Step Dom Endian Same.
set(ks:=array_keys a)in *;set(ns:=array_nodes a)in *;set(ord:=array_order a)in *;set(cap:=array_capacity a)in *.
change(forall b n cell,table_segment tab ks ns ord cap stride b n ->contained_word b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->leaf_table_slot s tab off v ->leaf_table_slot t tab off v).
{ intros off v O [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off))).
{ intros i off Valid O;apply(Same ns ((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold contained_word;rewrite(bounded_node_field ns i (n2w off) cap ltac:(pose proof(w2n_lt ord);lia) ltac:(lia) ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(node_field_word ns i(n2w off))=memory s(node_field_word ns i(n2w off)))by(intros;eapply AnyNode;auto).
split;[exact Min|split;[exact Al|split;[exact An|split;[exact Ao|split;[change(w2n ord+(cap+1)*8<=w2n stop);lia|]]]]].
exists pos,next,live,slots;split.
- pose proof(proj1 Layout) as Range;unfold insertion_table_layout;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(pool_links_frame s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Zero & Empty & None)|(Pos & root & tag & Idx & Part & Prefix)].
{ left;split;[exact Zero|split;[|exact None]];unfold root_known_empty,gas_cell in *.
rewrite(Same tab 88 _ (or_introl(conj eq_refl eq_refl)));[exact Empty|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt ns);lia);lia]. }
right;split;[exact Pos|exists root,tag].
{ change(routed_index t tab ns ord root size pos cap live tag(fun i=>Qjo.slot_address ks i stride)).
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(rollback_tree_transfer s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In) as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord ((cap+1)*8));[exact Read|right;right;right;auto|].
unfold contained_word;rewrite(order_slot_unsigned ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64) in *.
assert(Tree0:ordered_nodes s ns bits live tag) by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(transport_key_invariants s t ns ns bits live tag Tree0 (fun i=>Qjo.slot_address ks i stride)(fun i=>Qjo.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold node_word;destruct side;rewrite Node by (assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive) as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64) by(pose proof(w2n_lt ns);lia).
destruct(row_query_segment ks i size stride lanes cap Al Step Small ltac:(lia) Fit) as(_ & Cells).
assert(A:Qjo.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qjo.slot_address,byte_offset;rewrite <-(n2w_w2n i) at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le (size*8)(dimword 64) ltac:(discriminate));lia. }
unfold key_bit,loaded_byte,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks ((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
Qed.
End Qjm.

Module Qats.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import Qb9I QbE Qas9 Qatp QaoX QapV.
Definition prepared_delete(m:repair_memory)tab leaf:=
let nodes:=load_table m tab 40 in let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in
let last:=(load_table m tab 24-n2w 1)%w in put_link(shuffled_from_input m tab nodes pos last)(tab+n2w 24)%w last.
Lemma prepared_count m tab leaf:
load_table(prepared_delete m tab leaf)tab 24=(load_table m tab 24-n2w 1)%w.
Proof. unfold prepared_delete,load_table;rewrite put_at;reflexivity. Qed.


Lemma free_preserves_count m tab nodes leaf:
(tab+n2w 24)%w<>node_field_word nodes leaf(n2w 0) ->load_table(free_leaf_memory m tab nodes leaf)tab 24=load_table m tab 24.
Proof. intro Away;unfold load_table,free_leaf_memory;rewrite put_away by frame_offsets;rewrite put_away by exact Away;reflexivity. Qed.


Lemma positive_word_predecessor(w:word 64):0<w2n w ->w2n(w-n2w 1)%w<w2n w.
Proof. intro H;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n w);lia);change(w2n w-1<w2n w);lia. Qed.
End Qats.

Module Qavu.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Lemma bounded_relink_count m tab nodes parent grand sibling cap:
nodes_separate tab nodes cap ->w2n parent<=cap ->w2n grand<=cap ->w2n sibling<=cap ->
load_table(relink_memory m tab nodes parent grand sibling)tab 24=load_table m tab 24.
Proof.
intros Sep P G S.
assert(Apart:forall i off,w2n i<=cap ->w2n off<32 ->(tab+n2w 24)%w<>node_field_word nodes i off).
{ intros i off B O;exact(header_outside_nodes tab nodes cap i off 24 Sep B O ltac:(reflexivity)). }
unfold load_table,relink_memory;rewrite put_away by frame_offsets;rewrite put_away by(apply Apart;[exact P|reflexivity]).
rewrite put_away;[rewrite put_away by(apply Apart;[exact S|reflexivity]);reflexivity|].
unfold relink_address;destruct(bool_decide(grand=n2w 0));[frame_offsets|destruct(bool_decide _);apply Apart;[exact G|reflexivity|exact G|reflexivity]].
Qed.
Definition bounded_delete_links m nodes leaf cap:=
let p:=lookup_word m nodes leaf 0 in let g:=lookup_word m nodes p 0 in
let l:=lookup_word m nodes p 8 in
let sib:=if bool_decide(l=leaf) then lookup_word m nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap.
Theorem bounded_public_delete_count m tab leaf cap:
let nodes:=load_table m tab 40 in let ready:=prepared_delete m tab leaf in
nodes_separate tab nodes cap ->w2n leaf<=cap ->
(leaf<>load_table ready tab 56 ->bounded_delete_links ready nodes leaf cap) ->
load_table(selected_delete m tab leaf)tab 24=(load_table m tab 24-n2w 1)%w.
Proof.
intros nodes ready Sep B Path.
assert(A:(tab+n2w 24)%w<>node_field_word nodes leaf(n2w 0)) by
(apply(header_outside_nodes tab nodes cap leaf(n2w 0)24 Sep B);reflexivity).
change(load_table(after_delete_links ready tab nodes leaf)tab 24=(load_table m tab 24-n2w 1)%w).
unfold after_delete_links;destruct(bool_decide(leaf=load_table ready tab 56)) eqn:R.
- rewrite free_preserves_count by exact A;unfold load_table at 1;rewrite put_away by frame_offsets;apply prepared_count.
- assert(D:leaf<>load_table ready tab 56) by(intro Eq;assert(bool_decide(leaf=load_table ready tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S);unfold after_nonroot_repair;rewrite free_preserves_count by exact A.
rewrite(bounded_relink_count _ _ _ _ _ _ cap Sep P G S);apply prepared_count.
Qed.
End Qavu.

Module QH3.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Lemma range_nodes_separated tab nodes order cap:
array_ranges tab nodes order cap ->nodes_separate tab nodes cap.
Proof. intros(A & B & C);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]. Qed.
Lemma prepared_field_view m tab leaf cap i off:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off \/
(off=16 /\lookup_word(prepared_delete m tab leaf)nodes i off=pos).
Proof.
intros nodes order pos last moved R P M I O.
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
pose proof(header_outside_nodes tab nodes cap i(n2w off)24 (range_nodes_separated _ _ _ _ R) I ltac:(lia) ltac:(lia)) as Away.
destruct(compacted_node_separate _ _ _ _ _ _ _ _ R I M P O) as(Order & Lane).
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence.
unfold shuffled_from_input;fold order moved;unfold shuffled_memory;destruct(bool_decide(pos=last));[auto|].
destruct(classical_dec(node_field_word nodes i(n2w off)=node_field_word nodes moved(n2w 16))) as[Eq|Ne].
- right;assert(H:off=16) by(destruct(N.eq_dec off 16);[auto|exfalso;exact(Lane n Eq)]);split;[exact H|rewrite Eq,put_at;reflexivity].
- rewrite put_away by exact Ne;rewrite put_away by exact Order;auto.
Qed.
Theorem prepared_path_bounds m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
w2n leaf<=cap ->bounded_delete_links m nodes leaf cap ->
bounded_delete_links(prepared_delete m tab leaf)nodes leaf cap.
Proof.
intros nodes order pos last R P M L Bound.
assert(V:forall i off,w2n i<=cap ->off<32 ->off<>16 ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off).
{ intros i off I O Ne;destruct(prepared_field_view m tab leaf cap i off R P M I O) as[E|[E _]];[exact E|contradiction]. }
unfold bounded_delete_links in *;cbv zeta in *;rewrite(V leaf 0 L ltac:(lia) ltac:(lia)).
set(p:=lookup_word m nodes leaf 0) in *;destruct Bound as(Parent & Grand & Sibling).
rewrite(V p 0 Parent ltac:(lia) ltac:(lia)),(V p 8 Parent ltac:(lia) ltac:(lia)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(lookup_word m nodes p 8=leaf));[|exact Sibling].
destruct(prepared_field_view m tab leaf cap p 16 R P M Parent ltac:(lia)) as[E|[_ E]];fold nodes in E;rewrite E;assumption.
Qed.
End QH3.

Module Qawb.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Lemma prepared_root_word m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
load_table(prepared_delete m tab leaf) tab 56=load_table m tab 56.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(order_slot order last))) in *.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)56 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity) ltac:(lia)) as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 56)%w<>order_slot order pos).
{ intro E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ O P),frame_slot_offset in E;pose proof(w2n_lt order);lia. }
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold load_table at 1;rewrite put_away by frame_offsets;unfold shuffled_from_input;fold order moved;unfold shuffled_memory;
destruct(bool_decide(pos=last));[reflexivity|rewrite put_away by exact A;rewrite put_away by exact B;reflexivity].
Qed.
Theorem indexed_selected_count {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
load_table(selected_delete(memory s)tab leaf)tab 24=(current-n2w 1)%w.
Proof.
intros(R & C & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots) L Tag Pos.
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table(memory s)tab 48=order) by(unfold load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag) as(P & _).
pose proof(positive_word_predecessor current Pos) as Last.
destruct(Slots _ Last) as(moved & Cell & LiveMoved).
assert(M:w2n(theWord(memory s(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx moved LiveMoved)).
assert(PP:w2n(lookup_word(memory s)nodes leaf 16)<=cap) by exact P.
rewrite <-K;eapply bounded_public_delete_count with(cap:=cap);rewrite ?N.
- exact(range_nodes_separated _ _ _ _ R).
- exact(Idx leaf L).
- intro Nonroot.
assert(A:load_table(prepared_delete(memory s)tab leaf)tab 56=root).
{ rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption. }
rewrite A in Nonroot;rewrite <-N;apply(prepared_path_bounds _ _ _ cap);rewrite ?N,?O,?K;try assumption.
+ exact(Idx leaf L).
+ exact(rollback_tree_links s nodes root _ cap live tag leaf Tree L Tag Nonroot).
Qed.
End Qawb.

Module Qar4.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import Qato QapV Qats QbE Qas9 Qatp QaoX Qauh Qar3 Qdt.
Definition repair_slots(m:repair_memory)tab nodes leaf:list(word 64):=
let p:=repair_parent m nodes leaf in let g:=repair_parent m nodes p in let sib:=repair_sibling m nodes leaf p in
let addr:=node_field_word nodes sib(n2w 0) in
let branch:=if bool_decide(leaf=load_table m tab 56) then [(tab+n2w 56)%w] else
[addr;relink_address(put_link m addr g)tab nodes p g;node_field_word nodes p(n2w 0);(tab+n2w 72)%w] in
node_field_word nodes leaf(n2w 0)::(tab+n2w 72)%w::branch.
Lemma repair_slots_frame m tab nodes leaf cell:~List.In cell(repair_slots m tab nodes leaf) ->
after_delete_links m tab nodes leaf cell=m cell.
Proof.
unfold repair_slots,after_delete_links;cbv zeta;destruct(bool_decide(leaf=load_table m tab 56));cbn [List.In];intro Apart.
- unfold free_leaf_memory;repeat (rewrite put_away by (intuition congruence));reflexivity.
- unfold after_nonroot_repair,free_leaf_memory,relink_memory,repair_parent,repair_sibling in *;
repeat (rewrite put_away by (intuition congruence));reflexivity.
Qed.
Definition deletion_slots(m:repair_memory)tab leaf:list(word 64):=
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let last:=(load_table m tab 24-n2w 1)%w in
let pos:=theWord(m(node_field_word nodes leaf(n2w 16))) in let moved:=theWord(m(order_slot order last)) in
let shuffle:=if bool_decide(pos=last) then [] else [order_slot order pos;node_field_word nodes moved(n2w 16)] in
(tab+n2w 24)%w::(shuffle++repair_slots(prepared_delete m tab leaf)tab nodes leaf).
Lemma deletion_slots_frame m tab leaf cell:~List.In cell(deletion_slots m tab leaf) ->selected_delete m tab leaf cell=m cell.
Proof.
set(nodes:=load_table m tab 40);set(order:=load_table m tab 48);set(last:=(load_table m tab 24-n2w 1)%w);
set(pos:=theWord(m(node_field_word nodes leaf(n2w 16))));set(moved:=theWord(m(order_slot order last))).
set(ready:=prepared_delete m tab leaf).
unfold deletion_slots;fold nodes order last pos moved ready;cbn [List.In];rewrite List.in_app_iff;intro Apart.
change(after_delete_links ready tab nodes leaf cell=m cell);rewrite repair_slots_frame by tauto.
change(put_link(shuffled_memory m nodes order pos last moved)(tab+n2w 24)%w last cell=m cell).
rewrite put_away by (intuition congruence).
unfold shuffled_memory;destruct(bool_decide(pos=last));[reflexivity|].
cbn [List.In] in Apart;repeat (rewrite put_away by (intuition congruence));reflexivity.
Qed.
End Qar4.

Module QQm.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Definition journal_cell tab nodes order cap (a:word 64):Prop:=
(exists off, (off=24 \/off=56 \/off=72) /\a=(tab+n2w off)%w) \/
(exists (i:word 64) off,w2n i<=cap /\(off=0 \/off=8 \/off=16) /\a=node_field_word nodes i(n2w off)) \/
(exists i,w2n i<=cap /\a=order_slot order i).
Lemma journal_header tab nodes order cap off:off=24 \/off=56 \/off=72 ->journal_cell tab nodes order cap (tab+n2w off)%w.
Proof. intro H;left;exists off;auto. Qed.
Lemma journal_node tab nodes order cap i off:w2n i<=cap ->off=0 \/off=8 \/off=16 ->journal_cell tab nodes order cap(node_field_word nodes i(n2w off)).
Proof. intros I O;right;left;exists i,off;auto. Qed.
Lemma bounded_repair_cells m tab nodes order leaf cap:
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
List.Forall(journal_cell tab nodes order cap)(repair_slots m tab nodes leaf).
Proof.
intros L Path;unfold repair_slots;cbv zeta.
constructor;[apply journal_node;auto|constructor;[apply journal_header;auto|]].
destruct(bool_decide(leaf=load_table m tab 56)) eqn:E.
- constructor;[apply journal_header;auto|constructor].
- assert(D:leaf<>load_table m tab 56) by(intro Eq;assert(bool_decide(leaf=load_table m tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S).
constructor;[apply journal_node;[exact S|auto]|].
constructor.
+ unfold relink_address;lazymatch goal with |- journal_cell _ _ _ _ (if ?g then _ else _)=>destruct g end;[apply journal_header;auto|].
lazymatch goal with |- journal_cell _ _ _ _ (if ?b then _ else _)=>destruct b end;apply journal_node;first[exact G|auto].
+ constructor;[apply journal_node;[exact P|auto]|constructor;[apply journal_header;auto|constructor]].
Qed.
Theorem bounded_delete_region m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(order_slot order last)))<=cap ->
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
writes_within(journal_cell tab nodes order cap)m(selected_delete m tab leaf).
Proof.
intros nodes order pos last R P M L Path.
assert(H:load_table(prepared_delete m tab leaf)tab 56=load_table m tab 56) by(exact(prepared_root_word _ _ _ cap R P M)).
assert(B:forall cell,List.In cell(deletion_slots m tab leaf) ->journal_cell tab nodes order cap cell).
{ apply List.Forall_forall;unfold deletion_slots;fold nodes order last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
constructor;[apply journal_header;auto|];apply List.Forall_app;split.
- destruct(bool_decide(pos=last));[constructor|constructor].
+ right;right;exists pos;auto.
+ constructor;[apply journal_node;[exact M|auto]|constructor].
- apply bounded_repair_cells;[exact L|rewrite H;intro D;exact(prepared_path_bounds _ _ _ cap R P M L (Path D))]. }
intros a Away;apply deletion_slots_frame;intro In;exact(Away(B a In)).
Qed.
Theorem indexed_delete_frame {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf (frame:heap_assertion):
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
disjoint_cells(cells frame)(journal_cell tab nodes order cap) ->holds frame(memory s) ->
holds frame(selected_delete(memory s)tab leaf).
Proof.
intros T L Tag Pos Sep Held;eapply(heap_frame frame (journal_cell tab nodes order cap) (memory s));[|exact Sep|exact Held].
pose proof T as(R & _ & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table(memory s)tab 48=order) by(unfold load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag) as(P & _).
destruct(Slots _ (positive_word_predecessor current Pos)) as(moved & Cell & LiveMoved).
rewrite <-N,<-O;apply bounded_delete_region;rewrite ?N,?O,?H,?K;try assumption.
- rewrite Cell;exact(Idx moved LiveMoved).
- exact(Idx leaf L).
- exact(rollback_tree_links s nodes root _ cap live tag leaf Tree L Tag).
Qed.
End QQm.

Module QawU.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Fixpoint covered_lookup_leaves (depth:nat)(m:repair_memory) nodes bits (accept:word 64->Prop) i:Prop:=
if bool_decide(i=n2w 0) then True else
if bool_decide(lookup_word m nodes i 24=bits) then accept i else
match depth with O=>False | S d=>
covered_lookup_leaves d m nodes bits accept (lookup_word m nodes i 8) /\
covered_lookup_leaves d m nodes bits accept (lookup_word m nodes i 16) end.
Lemma covered_lookup_max depth m nodes bits (accept:word 64->Prop)(visit:word 64->option nat) budget:
forall i,covered_lookup_leaves depth m nodes bits accept i ->
(forall leaf,accept leaf ->exists n,visit leaf=Some n /\(n<=budget)%nat) ->
exists n,lookup_max depth m nodes bits visit i=Some n /\(n<=budget)%nat.
Proof.
induction depth as[|d IH];intros i Cover Pay;cbn [covered_lookup_leaves] in Cover;cbn [lookup_max];
destruct(bool_decide(i=n2w 0));try(exists O;split;[reflexivity|lia]);
destruct(bool_decide(lookup_word m nodes i 24=bits));try exact(Pay i Cover);try contradiction.
destruct Cover as(L & R);destruct(IH _ L Pay) as(a & A & LA);destruct(IH _ R Pay) as(b & B & LB).
rewrite A,B;exists(Nat.max a b);split;[reflexivity|lia].
Qed.
Theorem symbolic_rollback_bound depth tab saved (Inv:repair_memory->Prop):
(forall m,Inv m ->w2n saved<w2n(load_table m tab 24) ->
covered_lookup_leaves depth m (load_table m tab 40)((load_table m tab 0)*n2w 8)%w
(fun leaf=>Inv(selected_delete m tab leaf) /\ w2n(load_table(selected_delete m tab leaf)tab 24)<w2n(load_table m tab 24))
(load_table m tab 56)) ->
forall fuel m,Inv m ->(N.to_nat(w2n(load_table m tab 24)-w2n saved)<=fuel)%nat ->
exists n,rollback_pass_bound fuel depth m tab saved=Some n /\N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intros Preserve;induction fuel as[|fuel IH];intros m Good Fit;cbn [rollback_pass_bound].
all:destruct(w2n(load_table m tab 24)<=?w2n saved) eqn:Stop;[exists O;split;[reflexivity|lia]|apply N.leb_gt in Stop].
- lia.
- destruct(covered_lookup_max depth m (load_table m tab 40)((load_table m tab 0)*n2w 8)%w _ (fun leaf=>rollback_pass_bound fuel depth (selected_delete m tab leaf) tab saved)
(N.to_nat(w2n(load_table m tab 24)-w2n saved)-1)%nat _ (Preserve m Good Stop))
as(n & Run & Bound).
+ intros leaf(New & Drop);destruct(IH (selected_delete m tab leaf) New ltac:(lia)) as(k & R & K).
exists k;split;[exact R|lia].
+ rewrite Run;exists(S n);split;[reflexivity|lia].
Qed.
End QawU.

Module Qat3.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import QawU QfT.
Lemma read_valid_lookup_field {F} (s:state 64 F) nodes i off w:
valid_field s nodes i off w ->lookup_word(memory s)nodes i off=w.
Proof. intros [H _];unfold lookup_word,node_link in *;rewrite H;reflexivity. Qed.
Theorem ordered_lookup_covered {F} (s:state 64 F) nodes bits live tag (accept:word 64->Prop):
ordered_nodes s nodes bits live tag ->
(forall i,live i ->tag i=bits ->accept i) ->
forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->
covered_lookup_leaves depth (memory s) nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;
destruct(Ordered i L) as(T & Le & Branch);cbn [covered_lookup_leaves];
destruct(bool_decide(i=n2w 0));try exact I;
rewrite(read_valid_lookup_field _ _ _ _ _ T);
destruct(bool_decide(tag i=bits)) eqn:E;try solve[exact (Pay i L (proj1 (bool_decide_spec _) E))].
all:assert(D:tag i<>bits) by(intro Eq;assert(bool_decide(tag i=bits)=true) by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D) as(l & h & A & B & LL & HH & U & V).
- destruct(Ordered l LL) as(_ & Bound & _);lia.
- rewrite(read_valid_lookup_field _ _ _ _ _ A),(read_valid_lookup_field _ _ _ _ _ B);
split;apply IH;auto;lia.
Qed.
End Qat3.

Module QaEM.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Lemma covered_boolean_lookup depth m nodes bits test i:
covered_lookup_leaves depth m nodes bits (fun leaf=>test leaf=true) i ->
check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn [covered_lookup_leaves check_lookup_tree];
destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(lookup_word m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem indexed_successful_delete {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\leaf<>n2w 0 /\memory t=selected_delete(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(selected_lookup_memory s t tab C Table Run) as(u & v & leaf & Tab & Frame & NZ & Find & Effect).
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Frame).
pose proof T as(_ & _ & [_ Bytes] & _ & [_ Nodes] & _ & [_ Root] & (Ord & Live & _) & _).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i /\tag i=bits) then true else false).
assert(Chk:check_table_leaves (N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold check_table_leaves,load_table;unfold gas_cell in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply covered_boolean_lookup;eapply(ordered_lookup_covered s nodes bits live tag (fun leaf=>test leaf=true) Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(checked_table_lookup u v tab _ _ test Tab Chk Find) as(i & V & [Z|Test]);injection V as <-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf /\tag leaf=bits)) as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem indexed_guest_delete_frame {F}(s t:state 64 F) tab nodes order root bytes current cap live tag (p:heap_assertion):
indexed_rollback_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
code s=guest_table ->has_word s(strlit "t")tab ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
disjoint_cells(cells p)(journal_cell tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(indexed_successful_delete _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run) as(i & L & Leaf & _ & ->).
exact(indexed_delete_frame s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End QaEM.

Module Qhn.
Import Qas.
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
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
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
Import Qrj.
Theorem active_record_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[account_index_table] else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\represents_block_row s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n heap_limit)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem active_tx_set {F}(s t:state 64 F) bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
gas_cell s tx(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof. exact(active_record_set s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End Qhn.

Module QaFO.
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
Import QaA QU Qba QcS Qfo QQ Qat QJ Qac Qey QN Qhl Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition journal_key_copy_call:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition copied_key_before record_tail:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq journal_key_copy_call record_tail).
Lemma copied_key_continuation_frame {F} record_tail root(start s t:state 64 F)hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "klen")bytes ->
reached root start (copied_key_before record_tail) s ->evaluate(copied_key_before record_tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start record_tail z /\evaluate(record_tail,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\locals z=locals s |+(strlit "kc",ValWord hp) /\
(globals z=globals s |+(strlit "heap_ptr",ValWord(heap_next hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s /\be z=be s /\
w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit.
Proof.
intros M Hp Fit Size At Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & fin & Args & L & Enter & Alloc & Next & Body & Frame & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st mid bytes v(proj1 M) eq_refl Alloc) as(base & Ptr & Room & Limit & -> & Mem & G)end.
change(heap_ptr_at s base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq journal_key_copy_call record_tail,en)=(Some(panSem.Return ret),fin))in Body.
destruct(returning_sequence journal_key_copy_call record_tail en fin ret eq_refl Body)as(z & Copy & Tail).
assert(Dst:has_word en(strlit "kc")hp)by(apply bind_same).
assert(N:has_word en(strlit "klen")bytes)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(Qfo.copy_call_range en z (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen")) hp (w2n bytes) C Dst ltac:(rewrite n2w_w2n;exact N)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Lz & W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm & _ & Bm & _);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz & _ & Bz & _).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End QaFO.

Module Qauj.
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
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis same_data:forall (s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.


Lemma inv_frame (s t:state 64 F):state_frame t=state_frame s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.










End ReturningInvariant.
End Qauj.

Module QU6.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG Qbm QjM QbJ Qwy Q7k QS5 QiO QY QwT.
Import QbGH QbB Qd8 Qbi QaM Qao.
Import Parameters.
Import QN QQ QU QJ Qaf Qan Qcv Qck QcK Qju Qax Qnl Qf2 Qdz Qem Qd8 Qbi Qda QcN QtA Qwy Qxm QwT QjM QbJ Qai QG QY Qab.
Import QbVN QbB Q7k QiO QaM.
Import QbGH Qcvq QaN6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qac QcZ QTB Qbp QZ.
Import extra.
Example actual_system_out_bind:system_out_bind=system_route /\system_out_bind=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. split;reflexivity. Qed.
Theorem system_incorporation_message {F}(start before:state 64 F) out:
code start=guest_table ->reached QG.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->
exists caller entry returned msg,
reached QG.entry_call start system_route caller /\has_word caller(strlit "m")msg /\
reached QG.entry_call start message_wrapper entry /\has_word entry(strlit "msg")msg /\
evaluate(message_wrapper,entry)=(Some(panSem.Return(ValWord out)),returned) /\
state_frame entry=state_frame caller /\memory before=memory returned /\clock before=clock returned /\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_ & SeqC & Bind).
destruct(recover_sole_parent _ _ _ _ _ SeqC C P0 eq_refl)as(cont & P1 & X1).
destruct(recover_sole_parent _ _ _ _ _ Bind C P1 eq_refl)as(call & P2 & X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1) as [[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(path_code _ _ C _ _ P2)as Cc.
destruct(binding_child_cases _ _ _ _ _ _ _ _ X2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _ (system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(shaped_one v (eq_sym Eq))as[msg ->].
unfold has_word in Out;cbn [set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as <-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite <-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End QU6.

Module QmM.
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
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Theorem system_message_target {F}(start last:state 64 F) msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists ptr,sourceBase<=w2n ptr /\allocated_region last msg /\gas_cell last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(system_target_origin start sys ptr C Root Target)as(key & Member & Actual).
destruct(system_static_target start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_target_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;auto.
Qed.
End QmM.

Module Qqp.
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
Import Qlc Qh5 QcI Qgg Qeo.
Lemma caller_follows_spine {F} mark goal(u:state 64 F)p s:
caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque route_site evaluate guestAst guest_table.
Lemma output_prefix_target {F}(s t:state 64 F) q msg ptr:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->gas_cell s msg 24=panSem.Word ptr ->
follows_route out_path route_body s q t ->q=route_site /\has_word t(strlit "msg")msg /\gas_cell t msg 24=panSem.Word ptr /\
exists out,has_word t(strlit "out")out /\w2n out+96<=w2n heap_limit.
Proof.
intros C Msg (hp & fp & sp & P & O & End) Gas H;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ split.
* unfold gas_cell in Gas|-*;cbn [set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in *;rewrite Mem;exact Gas.
-- left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* exists hp;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold ordered_arenas in Order;lia.
Qed.
End Qqp.

Module QAr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaU QfP Qci QgX Qa8 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkr Qio.
Import Qgg QTh QnO QaM.
Import QTp Qao Qag Qce.
Import Qbi QuQ Qeo Qaa QaL QQ QaR QJ Qeu.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwP QbM Qcu.
Import QEB QaZ Qnk.
Local Opaque create_branch collision_guard collision_stores evaluate guest_table.
Import QIX QahR Qahx Qae.
Import QadF QaG Qf3 QG QGH QbS Qak Qga QfH.
Import SourceSemantics Parameters.
Import alignment.
Import Qcz Qac Qaf Qad Qot Qav QaG.
Import ffi.
Import Qfi Qa0 QcZ QhW Qqp Qh5 Qlc QcI QiO.
Definition message_target_load:exp 64:=panLang.Load One(Op Add [Var Local(strlit "msg");Const(n2w 24)]).
Lemma system_guard_on_return {F}(s t:state 64 F) msg ptr ret:
has_word s(strlit "msg")msg ->gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(route_site,s)=(Some(panSem.Return ret),t) ->eval s route_guard=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 wrapper_route),evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If route_guard create_branch process_call) in Run.
assert(G:exists w,eval s route_guard=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body] in Run;destruct(eval s route_guard)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w & G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem ordinary_target_packet {F}(s t:state 64 F) msg ptr out:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord out)),t) ->
(forall en mid frame,reached message_wrapper s process_body en ->
evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->
returned_packet t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)as(route & last & Path & Visit & _ & R).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route) in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(ordinary_route_marks route last _ (path_code _ _ C _ _ Visit) (system_guard_on_return route last msg ptr _ Arg Read Bound R) R)
as(en & mid & base' & frame & Out' & Sub & Call & Fields);unfold has_word in Out,Out';rewrite Out in Out';injection Out' as <-.
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR;pose proof(inner_exit_after_outer _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low & End & sp & fp & X & Y & Top & Al & Safe).
destruct(Fields sp fp X Y (separate_message_fields _ _ Fit Low End) Al Safe)as(E & S & published & Fm & Ordered);injection E as <-.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ R)as(fin & Entire & Memory);rewrite Run in Entire;injection Entire as <-.
exists sp,published;split;[|auto];lazymatch goal with |- holds(saved_arena_packet ?b _ _) _=>apply(proj2(saved_arena_packet_exact t b sp published ltac:(pose proof(w2n_lt heap_limit);lia)))end.
unfold gas_cell in *;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End QAr.

Module QhJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qet Qdd QZ Qaq QY QaG QN QT QaR QgK Qd2 QbK Qbo QaF QaN Qag QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition frame_mark_cells child sp fp:heap_assertion:=
separating_conjunction(word_points_to(child+n2w 208)%w (Word sp))
(word_points_to(child+n2w 224)%w (Word fp)).
Lemma frame_mark_cells_exact {F}(s:state 64 F) child sp fp: frame_record child ->
holds(frame_mark_cells child sp fp)(memory s) <->
gas_cell s child 208=Word sp /\ gas_cell s child 224=Word fp.
Proof.
intros(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
cbn[frame_mark_cells separating_conjunction word_points_to holds cells];split;[tauto|].
intros H;split;[|exact H];intros a -> Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QhJ.

Module QaK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU QZ Qaq QY QhJ Qdd QfD Qc7 Qbz Qaj QaG QaW QgK.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition active_child {F}(s:state 64 F) child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma active_mark_separate child sp fp a i:
frame_record child ->cells(frame_mark_cells child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_ & Fit & _) [->| ->] Small Eq;change(w2n child+280<=2965299200)in Fit;
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma active_frame_read {F}(s:state 64 F) child i:
mapped s ->frame_record child ->active_child s child ->i<280 ->i mod 8=0 ->
exists w,eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(gas_cell s child i)as[w]eqn:V;exists w.
exact(frame_slot_read s child i w Ev (scalar_frame_access s child i M Fr Bound Al) V).
Qed.
Theorem refill_child_marks {F}(s t:state 64 F) child ret:
mapped s ->frame_record child ->active_child s child ->captured_frame_packet s child ->
evaluate(function_body guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
active_child t child /\captured_frame_packet t child.
Proof.
intros M Fr Ev (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 192 M Fr Ev ltac:(lia) eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ Check s t _ (proj1 M) Run);exact Ev|].
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(refill_frame_writes s t child left spill ret Ev L S Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
Theorem halt_child_marks {F}(s t:state 64 F) child err ret:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "err")err ->captured_frame_packet s child ->
evaluate(function_body guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->captured_frame_packet t child.
Proof.
intros M Fr Ev Err (sp & fp & X & Y & Bound & Al & Safe) Run.
destruct(active_frame_read s child 64 M Fr Ev ltac:(lia) eq_refl)as(left & L).
destruct(active_frame_read s child 184 M Fr Ev ltac:(lia) eq_refl)as(spent & S).
assert(H:holds(frame_mark_cells child sp fp)(memory t)).
{ apply(holds_local _ (memory s) (memory t));[|apply(proj2(frame_mark_cells_exact s child sp fp Fr));auto].
intros a In;apply(halt_frame_writes s t child spent left err ret Ev Err S L Run).
intros i I;apply(active_mark_separate child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(frame_mark_cells_exact t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
End QaK.

Module Qrc.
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
Import QlD Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Qah.
Import Qsp Qex.
Example closed_active_frame:forallb(entry_ok(strlit "ev")leaves_frame_ptr)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")leaves_frame_ptr)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")leaves_frame_ptr prologue=true /\keeps_key(strlit "cur_cont")leaves_frame_ptr prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_active_globals {F}(s t:state 64 F) r:code s=guest_table -> evaluate(prologue,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(run_keeps_key _ _ (proj1 closed_active_frame)(prologue,s) C (proj1 prologue_keeps_active) r t E)|exact(run_keeps_key _ _ (proj2 closed_active_frame)(prologue,s) C (proj2 prologue_keeps_active) r t E)].
Qed.
End Qrc.

Module Qlt.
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
Import Qrc QeR QbC Qbl Qce QBv.




Definition active_cell {F}(s:state 64 F) ev rec a (w:word_lab 64):=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma active_cell_frame {F}(s t:state 64 F) ev rec a w:memory_globals t=memory_globals s ->active_cell s ev rec a w ->active_cell t ev rec a w.
Proof. intro Eq;unfold active_cell;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma mapped_handler_cell {F}(s t:state 64 F) ev rec err ret a w:
mapped s ->empty_word s ->active_cell s ev rec a w ->w2n rec+104<=w2n ev ->handler_frame_cells ev ->
handler_outside ev rec a ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->active_cell t ev rec a w.
Proof.
intros M [empty Empty] (Ev & Rec & Tag) Sep (Room & Access) Outside Err Run.
pose proof(proj1 M) as C.
assert(Dom:forall i,List.In i [64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(gas_cell s ev 64) as [reg] eqn:R;destruct(gas_cell s ev 192) as [spill] eqn:S;destruct(gas_cell s ev 184) as [spent] eqn:P.
pose proof(frame_slot_read s ev 64 reg Ev (Dom 64 ltac:(cbn;auto)) R) as Left.
pose proof(frame_slot_read s ev 192 spill Ev (Dom 192 ltac:(cbn;auto)) S) as Debt.
pose proof(handler_writes_only s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P (Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto)) Run) as Safe.
destruct(handler_stops_pc s t ev rec ret C Ev Rec Run) as (Et & Ct & Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End Qlt.

Module QhQ.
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
Definition mark_offsets (a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End QhQ.

Module QfA.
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
Import Qex QeN Qac QpW Qdl Qbz QbD.
Import Qauf QO0 QPa Qee.
Import Qa1m.
Import Qbm3 QaXm QBv Qaq.
Import Q2K QhQ Qet.



Import QhW Qpb Qdd QY.
Definition quiet_system_message {F}(s:state 64 F) child:=exists msg addr,
gas_cell s child 112=panSem.Word msg /\gas_cell s msg 136=panSem.Word(n2w 0) /\
gas_cell s msg 104=panSem.Word addr /\
(addr=n2w 0 \/installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)).


Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qaq QZ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF Qbf QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
End QfA.

Module Qaqs.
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

Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Theorem frame_new_publishes_message {F} (s t:state 64 F) msg ret:mapped s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\scratch_order (w2n child) (globals t) /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Mark Map).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next) as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Mark' Mu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Next') as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code v) in Look;rewrite(proj1 Mv),scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(mapped_preserved _ _ _ _ Alloc Mv) as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a) in Alloc end.
destruct(scratch_sized_return (n2w 280) alloc_entry _ _ (proj1 Mv) eq_refl Alloc) as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=scratch_base(n2w 280)p) in *.
assert(Order:scratch_order (w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a) in Rest end.
assert(Base:has_word en (strlit "e") child) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:handler_frame_cells child).
{ apply constructor_cells.
+ exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) en last'' child ret Mz Base Rest).
+ exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(constructor_tail_order (w2n child) en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(constructor_returns_message en last'' child msg ret Mz Order Base K (proj1 Cells) Rest).
Qed.
Theorem frame_open_publishes_message {F} (s t:state 64 F) parent kind msg ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ handler_frame_cells child /\gas_cell t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite frame_slot_offset by (pose proof(proj1 Cells);lia);lia].
Qed.
End Qaqs.

Module QT9.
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
Import QT QN QU Qat QaU Qkk QSV QHK QQ QcD Qag Qce QdV Qmc Qaj Qaq QaI Qh0 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QZ QLJ QaC QY.
Import Qhj Qbp Qdf.
Import QbM QU4 QQN.
Definition saved_table_slot {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma table_field_tail {F} keys off rhs p: off<>n2w 136 ->scalar_field keys rhs ->@saved_table_slot F keys p ->
@saved_table_slot F keys (Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;rewrite (proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.

Lemma returned_table_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@saved_table_slot F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_table_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@saved_table_slot F (k::keys) p ->@saved_table_slot F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_table_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition table_binding:=QQN.pointer_suffix 2 after_logged_frame.
Definition after_table_store:=match table_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem saved_deletion_handle {F}:@saved_table_slot F [strlit "msg"] after_table_store.
Proof.
do 2(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
apply(bind_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|].
apply(assign_table_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4(apply table_field_tail;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
Theorem saved_deletion_count {F}:@saved_suffix F 96 after_table_store.
Proof.
do 2(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply(saved_suffix_bind (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_call_safe F _)).
apply saved_suffix_store;[split;vm_compute;congruence|].
apply saved_suffix_count;[discriminate|].
do 4(apply saved_suffix_store;[split;vm_compute;congruence|]).
apply saved_suffix_return.
Qed.
End QT9.

Module QdR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QzT QT9 QQ QY QaC Qaj Qat Qfv Qaq Qex QaI QbE.
Import extra.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition account_snapshot:=match after_table_store with Seq _ (Seq _ p)=>p|_=>Skip end.
Definition storage_snapshot_code:=match account_snapshot with DecCall _ _ _ _ (Seq _ p)=>p|_=>Skip end.

Lemma loaded_local_handle {F}(s:state 64 F) key msg off v:
has_word s key msg ->
eval s(panLang.Load One(QU.increment key(n2w off)))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof.
intros M;cbn [eval];rewrite(increment_eval _ _ _ _ M).
cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold load_table;rewrite Read;reflexivity.
Qed.

Lemma loaded_message_handle {F}(s:state 64 F) msg off v:
has_word s(strlit "msg")msg ->
eval s(panLang.Load One(source_slot off))=Some v ->
v=ValWord(load_table(memory s)msg off).
Proof. apply loaded_local_handle. Qed.

Lemma count_snapshot_value {F}(s z:state 64 F) tab p ls sh ret:
code s=guest_table ->
lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->
ret=ValWord(load_table(memory s)tab 24) /\ memory z=memory s /\globals z=globals s /\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
change (function_body guestFn_htab_count) with (panLang.Return(table_arg 24)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls (dec_clock s)]=>set(entry:=set_locals ls (dec_clock s)) in Run end.
assert(T:has_word entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(inaccessible_slot entry _ _ (increment_eval entry _ _ (n2w 24) T) No)as Absent.
change(eval entry(table_arg 24)=None)in Absent;change(eval entry(table_arg 24)=Some v)in V;congruence. }
pose proof(loaded_local_handle entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;repeat split;assumption ||reflexivity.
Qed.

Theorem account_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 152+n2w 24)%w /\exists u last:state 64 F,gas_cell u e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
(forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\
mapped u /\globals u=globals s /\has_word u(strlit "msg")msg /\has_word u(strlit "e")e /\
evaluate(storage_snapshot_code,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Count & Next & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ v (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(mapped_preserved _ _ _ _ Write);exact(mapped_preserved _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold has_word;rewrite L;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold has_word;rewrite L;exact Ptr|auto].
Qed.

Import Qeu Qau Qc6.
Definition after_access_snapshots:=match storage_snapshot_code with Seq _ (Seq _ q)=>q|_=>Skip end.
Theorem storage_count_published {F}(s t:state 64 F)e msg ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(storage_snapshot_code,s)=(Some(panSem.Return ret),t) ->
memaddrs s(load_table(memory s)msg 160+n2w 24)%w /\exists u,gas_cell u e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\
has_word u(strlit "e")e /\globals u=globals s /\
evaluate(after_access_snapshots,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(storage_snapshot_code)with
(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)])
(Seq(Store(destination_slot 272)(Var Local(strlit "acc_n")))after_access_snapshots))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(seq_return_after p q s t ret (frame_statement_exit p eq_refl) Run)as(v & Call & Next) end.
destruct(assignment_call _ _ _ _ _ Call)as(vs & b & ls & sh & w & mid & Args & Look & Count & ->).
cbn [extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(loaded_message_handle s msg _ _ M Read)in Look.
destruct(count_snapshot_value s mid _ _ _ _ w (proj1 Map) Look Count)as(-> & Mem & G & Dom).
destruct(return_after_store _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:has_word entry(strlit "e")e)by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ Ptr) (eq_refl:eval entry (Var Local(strlit "acc_n"))=Some(ValWord _)) Write)as(_ & Field & Keep).
destruct(store_keeps_bindings _ _ _ _ Write)as(L & G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold has_word;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.

Import QbM Qh0.
Lemma frame_scalar_store {F}(s t:state 64 F)e off rhs:
has_word s(strlit "e")e ->empty_word s ->scalar_field [] rhs ->
evaluate(Store(destination_slot off)rhs,s)=(None,t) ->
has_word t(strlit "e")e /\ empty_word t /\
(forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(stored_value _ _ _ _ Put)as(v & V).
destruct(scalar_field_value [] s rhs v ltac:(intros k Bad;inversion Bad) Empty Scalar V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Put)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
split;[unfold has_word;rewrite L;exact E|split;[unfold empty_word;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma after_snapshot_frame {F}(s t:state 64 F)e a ret:
has_word s(strlit "e")e ->empty_word s ->
a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->
evaluate(after_access_snapshots,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & P & R).
destruct(frame_scalar_store _ _ e 120 (Var Global(strlit "evm_empty")) E Empty eq_refl P)as(Eu & Hu & Ku).
destruct(return_after_store _ _ _ _ _ _ R)as(v & Q & T).
destruct(frame_scalar_store _ _ e 144 (Var Global(strlit "evm_empty")) Eu Hu eq_refl Q)as(Ev & Hv & Kv).
destruct(return_after_store _ _ _ _ _ _ T)as(z & W & End).
destruct(frame_scalar_store _ _ e 216 (panLang.Const(n2w 0)) Ev Hv Logic.I W)as(_ & _ & Kz).
apply return_local_state in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.

Import QhC.
Theorem published_snapshot_counts {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(msg+n2w 160)%w<>(e+n2w 264)%w ->
(load_table(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
(forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w) /\
gas_cell t e 264=panSem.Word(load_table(memory s)(load_table(memory s)msg 152)24) /\
gas_cell t e 272=panSem.Word(load_table(memory s)(load_table(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->
a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(account_count_published s t e msg ret Map E Msg Run)
as(D1 & u & last & Acc & K1 & Mu & Gu & Ms & Eu & R1 & Mem).
destruct(storage_count_published u last e msg ret Mu Eu Ms R1)
as(D2 & v & Stor & K2 & Ev & Gv & R2).
assert(EmptyV:empty_word v)by(unfold empty_word in *;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(after_snapshot_frame v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:load_table(memory u)msg 160=load_table(memory s)msg 160)by(unfold load_table;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i [->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite <-Handle;change(memaddrs t ((load_table(memory u) msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold gas_cell in *;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold load_table at 1;rewrite K1 by exact St;reflexivity.
Qed.

Import QaG.
Definition outside_snapshot (e a:word 64):=forall off,List.In off [168;176;264;272;120;144;216] ->
a<>(e+n2w off)%w.
Lemma copy_access_handle {F}(s t:state 64 F)e msg dst src:
has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(Store(destination_slot dst)(panLang.Load One(source_slot src)),s)=(None,t) ->
gas_cell t e dst=panSem.Word(load_table(memory s)msg src) /\
(forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(stored_value _ _ _ _ Run)as(v & V).
rewrite(loaded_message_handle s msg src v Msg V)in V.
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ E) V Run)as(_ & Eq & Keep);auto.
Qed.
Lemma load_cell_word {F}(s:state 64 F) tab off:gas_cell s tab off=panSem.Word(load_table(memory s)tab off).
Proof. unfold load_table,gas_cell;destruct(memory s _);reflexivity. Qed.
Definition copied_access_handles {F}(s:state 64 F) msg(t:state 64 F)e:=
load_table(memory t)e 168=load_table(memory s)msg 152 /\
load_table(memory t)e 176=load_table(memory s)msg 160.
Theorem constructor_snapshot_tables {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
(forall i,i=152 \/ i=160 ->
outside_snapshot e(msg+n2w i)%w /\
outside_snapshot e(load_table(memory s)msg i+n2w 24)%w) ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot e a) ->holds frame(memory s) ->holds frame(memory t)) /\
copied_access_handles s msg t e /\ saved_table t e 168 264 /\ saved_table t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change after_table_store with
(Seq(Store(destination_slot 168)(panLang.Load One(source_slot 152)))
(Seq(Store(destination_slot 176)(panLang.Load One(source_slot 160)))account_snapshot)) in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & U & R).
destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Tail).
destruct(store_keeps_bindings _ _ _ _ U)as(Lu & Gu).
destruct(store_keeps_bindings _ _ _ _ V)as(Lv & Gv).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite Lu;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg U)as(A & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu V)as(B & K2).
assert(Pre:forall a,outside_snapshot e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/ i=160 ->load_table(memory v)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160 (or_intror eq_refl)).
assert(Ev:has_word v(strlit "e")e)by(unfold has_word;rewrite Lv;exact Eu).
assert(Mv:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Lv;exact Mu).
assert(SM:load_table(memory u)msg 160=load_table(memory s)msg 160).
{ unfold load_table;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(published_snapshot_counts v t e msg ret (mapped_preserved _ _ _ _ V(mapped_preserved _ _ _ _ U Map))
ltac:(unfold empty_word;rewrite Gv,Gu;exact Empty) Ev Mv
ltac:(apply(proj1 S160);cbn;tauto)
ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto) Tail)as(Accessible & C & D & Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->
load_table(memory t)(load_table(memory s)msg i)24=load_table(memory v)(load_table(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold load_table at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(load_table(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite <-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame (memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold copied_access_handles;split;unfold load_table at 1.
- rewrite Keep,K2 by frame_offsets;unfold gas_cell in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold gas_cell in B;rewrite B;reflexivity. }
split.
- exists(load_table(memory s)msg 152),(load_table(memory v)(load_table(memory s)msg 152)24),(load_table(memory t)(load_table(memory s)msg 152)24).
split;[unfold gas_cell;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(load_table(memory s)msg 160),(load_table(memory v)(load_table(memory s)msg 160)24),(load_table(memory t)(load_table(memory s)msg 160)24).
split;[unfold gas_cell;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply load_cell_word|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.

Lemma snapshot_suffix_footprint {F}(s t:state 64 F)e msg ret:
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
forall a,outside_snapshot e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & First & Rest).
destruct(return_after_store _ _ _ _ _ _ Rest)as(v & Second & Tail).
destruct(store_keeps_bindings _ _ _ _ First)as(L & G).
destruct(store_keeps_bindings _ _ _ _ Second)as(L' & G').
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite L;exact E).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite L;exact Msg).
destruct(copy_access_handle s u e msg 168 152 E Msg First)as(_ & K1).
destruct(copy_access_handle u v e msg 176 160 Eu Mu Second)as(_ & K2).
destruct(account_count_published v t e msg ret (mapped_preserved _ _ _ _ Second(mapped_preserved _ _ _ _ First Map))
ltac:(unfold has_word;rewrite L';exact Eu) ltac:(unfold has_word;rewrite L';exact Mu) Tail)
as(_ & q & last & _ & K3 & Mq & Gq & Mmsg & Eq & Body & End).
destruct(storage_count_published q last e msg ret Mq Eq Mmsg Body)as(_ & z & _ & K4 & Ez & Gz & Done).
assert(EmptyZ:empty_word z)by(unfold empty_word;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(after_snapshot_frame z last e a ret Ez EmptyZ),K4,K3,K2,K1 by (exact Done || (apply Out;cbn;tauto));reflexivity.
Qed.
End QdR.

Module QcN5.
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
Import QzT QqQ.
Import Qaap QbyH Qbd8.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem frame_bitmap_low_cells {F} (s t:state 64 F) e msg fp sp len gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
gas_cell u e 80=panSem.Word bm /\ has_word u (strlit "e") e /\ has_word u (strlit "msg") msg /\
w2n fp<=w2n bm /\ w2n bm+bitmap_bytes len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;unfold gas_cell in Len;rewrite Len in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert (Transfer:forall i,i<80 -> gas_cell u e i=gas_cell s e i).
{ intros i Small;unfold gas_cell;rewrite Other;[change (memory z (e+n2w i)%w=memory s (e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia|].
intro Eq;apply (f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (MapU:mapped s -> mapped u) by (intro Map;apply (mapped_preserved _ _ _ _ Put);exact (mapped_preserved _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite frame_slot_offset in Above by lia;lia]. }
exists u,last,bm;repeat first [assumption|reflexivity|split];try solve [unfold has_word;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End QcN5.

Module QcN6.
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
Import QT QN QU Qat QaU Qkk QSV QHK QQ QcD Qag Qce QdV Qmc Qaj Qaq QaI Qh0 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QZ QLJ QaC QY.
Import Qhj Qbp Qdf.
Import QbM.
Definition low_frame_effect {F} f args:=forall (s t:state 64 F) vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->empty_word s ->w2n a<w2n fp ->
extra.OPT_MMAP(eval s) args=Some vs ->lookup_code(code s) f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma low_constructor_effect {F} (s t:state 64 F) fp sp e bytes a v:
w2n sp<=w2n e ->w2n a<w2n fp ->scratch_constructor_post s t fp sp bytes v ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->empty_word s ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp (w & Empty);destruct Post as(base & low & R & Order & Alloc & End & Gl & Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma low_list_effect {F} : @low_frame_effect F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp Empty).
Qed.
Lemma low_table_effect {F} : @low_frame_effect F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (low_constructor_effect entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp Empty).
Qed.

Lemma low_count_effect {F} args:@low_frame_effect F (strlit "htab_count") args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One))) by (vm_compute;reflexivity).
pose proof(Lookup) as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(returned_expression _ _ _ _ Run) as R;destruct(read_one_scalar _ _ _ R) as ([w] & ->).
rewrite evaluate_eqn in Run;cbn [function_body guestFn_htab_count body evaluate_body] in Run;cbv [function_body guestFn_htab_count body] in R;rewrite R in Run.
destruct(_<=?_) in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition low_tail_preserves_message {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma low_field_tail {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@low_tail_preserves_message F keys p ->
@low_tail_preserves_message F keys (Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp & _ & _ & Ord & Below);destruct Sep as(Room & Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.

Lemma low_returned_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@low_frame_effect F f args ->@low_tail_preserves_message F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma low_bind_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma low_assign_field_tail {F} keys k f args p:k<>strlit "e" ->@low_frame_effect F f args ->
@low_tail_preserves_message F (k::keys) p ->@low_tail_preserves_message F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(low_returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem low_frame_tail_outside {F}:@low_tail_preserves_message F [strlit "msg"] after_bitmap.
Proof.
apply(low_bind_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@low_list_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@low_table_effect F)).
do 3 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(low_bind_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
apply low_field_tail;[vm_compute;reflexivity|cbn;auto|].
apply(low_assign_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@low_count_effect F _)).
do 4 (apply low_field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End QcN6.

Module Qcwm.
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
Import asm.
Import panLang.
Import QT QN QU QY QLJ QSV Qkk QQ QZ Qaq Qk3 QzT.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QciN.
Import QbM QQM QcN5 QcN6 Qay Q5b QbW.
Theorem frame_new_preserves_heap {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->guest_arenas s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(frame_new_keeps_arenas s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0 & f0 & s0 & (_ & F0 & _) & (_ & _ & Floor0 & _)).
change(FLOOKUP(globals s) frame_key=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as <-.
destruct Final as(h1 & f1 & s1 & (_ & F1 & _) & (_ & _ & Floor1 & _)).
destruct(frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:gas_cell u msg 120=panSem.Word len) by (unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len).
destruct(initialized_frame_fields u last e msg lo hi len gas bank ret (MapU Map) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)as(_ & _ & _ & _ & spare & LastFloor & _).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as <-.
destruct(frame_bitmap_low_cells u last e msg lo hi len gas bank ret (proj1(MapU Map)) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)
as (v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e) by (exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v) by (unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals [strlit "msg"] v) by (intros k [<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(low_frame_tail_outside v endstate lo e a ret (MapV(MapU Map)) Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia) Tail),Far',Far by lia;reflexivity.
Qed.
End Qcwm.

Module Qjr.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaL QJ Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.
Lemma caller_path_exit_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\state_frame t=state_frame last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite H0;destruct(bool_decide _) eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End) as (t & Tail & Mem).
destruct H0 as (vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qjr.

Module Qv1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _) _ =>match fixed_offset(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark [strlit "msg"](function_body guestFn_frame_new)=Some after_table_store.
Proof. vm_compute;reflexivity. Qed.
Lemma publication_child_word {F}(s t:state 64 F)ret:
evaluate(after_table_store,s)=(Some(panSem.Return ret),t) ->
exists child,has_word s(strlit "e")child /\ret=ValWord child.
Proof.
intro Run;destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & _).
change(evaluate(Store(destination_slot 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn [evaluate_body]in Put.
unfold destination_slot,QU.increment in Put;cbn [eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(returns_binding_sound (strlit "e") after_table_store eq_refl s t child ret E Run)].
Qed.

Local Transparent guest_table.
Theorem installed_frame_new_snapshots input ctxt s0 k s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists u child,reached QG.entry_call start after_table_store u /\ret=ValWord child /\
has_word u(strlit "e")child /\has_word u(strlit "msg")msg /\
(forall a,outside_snapshot child a ->memory t a=memory u a) /\
((forall i,i=152 \/i=160 ->outside_snapshot child(msg+n2w i)%w /\
outside_snapshot child(load_table(memory u)msg i+n2w 24)%w) ->
(forall frame:heap_assertion,(forall a,cells frame a ->outside_snapshot child a) ->holds frame(memory u) ->holds frame(memory t)) /\
copied_access_handles u msg t child /\saved_table t child 168 264 /\ saved_table t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(checked_prefix_path _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)
as(u & last & Path & At & Slots & Run).
destruct(publication_child_word u last ret Run)as(e & E & Ret).
assert(Mu:has_word u(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=guest_table) by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ u (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Run)as(z & End & Same);rewrite Whole in End;injection End as <-.
assert(Mem:memory t=memory last)by exact(f_equal (@memory 64 _) Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal (@memaddrs 64 _) Same).
split;[rewrite Mem;exact(snapshot_suffix_footprint u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Run)|].
intro Sep.
destruct(constructor_snapshot_tables u last e msg ret (path_mapped _ _ _ _ Map At) Empty E Mu Sep Run)as(Frame & Handles & A & B).
split;[rewrite Mem;exact Frame|split;[unfold copied_access_handles in *;rewrite Mem;exact Handles|split;apply(transfer_saved_table last t);assumption]].
Qed.

Import Parameters.
Import QZ Qay Qaf QQM QY.
Lemma outside_child_record e a:w2n e+280<=dimword 64 ->
(w2n a<w2n e \/w2n e+280<=w2n a) ->outside_snapshot e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(frame_slot_offset e off ltac:(lia))in Sep;lia.
Qed.

Theorem older_message_snapshots input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(function_body guestFn_frame_new)s ->
has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start At Msg (_ & Fp & Sp) (_ & _ & Floor & Order & Upper & _) Older Room Run FitCode Tables.
destruct(installed_frame_new_snapshots input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=guest_table)by exact(path_code _ _ C _ _ At).
destruct(frame_new_record s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(installed_frame_words input ctxt s0 k _ _ s (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
pose proof(frame_new_payload_memory s t msg fp sp _ _ _ ret (path_mapped _ _ _ _ Map At) Empty Msg Fp Sp Order Older Room
(load_cell_word s msg 120) FitCode (load_cell_word s msg 40)(load_cell_word s msg 48) Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite frame_slot_offset by lia;lia).
assert(Stable:forall i,i<=160 ->load_table(memory u)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;rewrite <-(Suffix _ (outside_child_record e (msg+n2w i)%w ltac:(lia) (or_intror (MsgAbove i I)))).
rewrite Preserved by(rewrite frame_slot_offset by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->outside_snapshot e(msg+n2w i)%w /\outside_snapshot e(load_table(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply outside_child_record;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite frame_slot_offset by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold copied_access_handles in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End Qv1.

Module QvR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QzT QT9 QdR Qfv QQ QaL QJ Qac Qjr Qaq Qaj QbS QG Qab QaG QbE Qak QlB.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import Qv1 Qhe Qk3 Qc6 QY Qdk Qat QaU QgW Qkk QJC QZ Qaq QgV Qay QaI QhC QaC Qbp Qa8 QQM QaB.
Theorem continuation_record_writes {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
(forall a,w2n a<w2n rec \/ w2n rec+104<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (destruct Above;[left|right];lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.

Lemma record_frames_snapshot {F}(s t:state 64 F)(e rec tab:word 64) field saved:
w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->
field<280 ->saved<280 ->w2n tab+32<=scratchStart ->
load_table(memory s)e field=tab ->saved_table s e field saved ->memaddrs t=memaddrs s ->
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->
load_table(memory t)e field=tab /\ saved_table t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle (ptr & n & current & P & N & Count & Dom & Le) Domain Keep.
assert(Ptr:ptr=tab)by(unfold load_table in Handle;unfold gas_cell in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->gas_cell t e i=gas_cell s e i).
{ intros i I;unfold gas_cell;apply Keep;right;rewrite frame_slot_offset by lia;lia. }
assert(C:gas_cell t tab 24=gas_cell s tab 24).
{ unfold gas_cell;apply Keep;left;rewrite frame_slot_offset by
(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold load_table;change(theWord(gas_cell t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.

Import Q5b QbM Qaf Qd7 Qdf QcN QY QbW QbS Qc6.
Local Transparent guest_table.
Theorem older_opened_snapshots input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(function_body guestFn_frame_open)s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(load_table(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(load_table(memory s)msg i)+32<=scratchStart) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
copied_access_handles s msg t child /\saved_table t child 168 264 /\saved_table t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(installed_frame_words input ctxt s0 k _ _ _ (strlit "ev") D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:continuation_word s)by exact(installed_frame_words input ctxt s0 k _ _ _ (strlit "cur_cont") D Site ltac:(cbn;auto)).
destruct(frame_open_link s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=returning_binding_consumes_clock _ _ _ _ _ _ _ _ Body).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn [extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists [ValWord msg];split;[exact Args|split;[exact Look|cbn [set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP guest_table(strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn [set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(older_message_snapshots input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(frame_new_cells_and_order entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:has_word v(strlit "child")e)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=returns_binding_sound _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:guest_arenas v)by exact(frame_new_keeps_arenas entry u _ Ms (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered)))) New Logic.I).
assert(Pv:continuation_word v)by exact(continuation_word_preserved _ entry u _ Prev New).
assert(P:has_word v(strlit "parent")parent /\has_word v(strlit "kind")kind /\has_word v(strlit "msg")msg)
by(unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(continuation_record_writes v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(frame_open_tail_record_floor v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(load_table(memory v)e 168=load_table(memory s)msg 152)in Addr.
change(load_table(memory v)e 176=load_table(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(record_frames_snapshot v z e rec _ 168 264 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_introl eq_refl)) Addr A Dom Keep)as(Addr' & A').
destruct(record_frames_snapshot v z e rec _ 176 272 (proj1 Cells) Gap Floor ltac:(lia) ltac:(lia) (Tabs _ (or_intror eq_refl)) Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.

Import Qag QaF QaN.
End QvR.

Module Qax4.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Definition bypass_child (p sibling child:word 64):=if bool_decide(child=p) then sibling else child.
Definition bypass_live (live:word 64->Prop) p leaf i:=live i /\i<>p /\i<>leaf.
Definition branch_backlinks (m:repair_memory) nodes bits (live:word 64->Prop)(tag:word 64->word 64):=
forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word m nodes (lookup_word m nodes i off) 0=i.
Theorem ordered_after_bypass {F}(s:state 64 F) (after:repair_memory) nodes bits live tag parent sibling leaf:
ordered_nodes s nodes bits live tag ->
branch_backlinks(memory s)nodes bits live tag ->lookup_word(memory s)nodes leaf 0=parent ->
bypass_live live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) ->
(forall i,live i ->lookup_word after nodes i 24=tag i) ->
(forall i off,bypass_live live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->
lookup_word after nodes i off=bypass_child parent sibling (lookup_word(memory s)nodes i off)) ->
ordered_nodes (set_memory after s)nodes bits(bypass_live live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L & NP & NL);pose proof(Ordered i L) as(T & Bound & Branch).
assert(Valid:forall j off value,valid_field s nodes i off j ->lookup_word after nodes i off=value ->
valid_field(set_memory after s)nodes i off value).
{ intros j off v [_ Dom] Eq;split;[|exact Dom];unfold node_link;change(after(node_field_word nodes i(n2w off))=Word v).
rewrite <-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T (Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal) as(l & h & LL & HH & VL & VH & SL & SH).
assert(Next:forall j off,valid_field s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->
valid_field(set_memory after s)nodes i off(bypass_child parent sibling j) /\
bypass_live live parent leaf(bypass_child parent sibling j) /\w2n(tag i)<w2n(tag(bypass_child parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(read_valid_lookup_field _ _ _ _ _ Slot) as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off (conj L(conj NP NL)) Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf) by(intro Eq;pose proof(Parents i off L Internal Lane) as P;rewrite Read,Eq,Back in P;congruence).
unfold bypass_child;destruct(bool_decide(j=parent)) eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent) by(intro X;assert(bool_decide(j=parent)=true) by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL (or_introl eq_refl) VL SL) as(A & B & C).
destruct(Next h 16 HH (or_intror eq_refl) VH SH) as(D & E & G).
exists(bypass_child parent sibling l),(bypass_child parent sibling h);auto 7.
Qed.
End Qax4.

Module QbQu.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Lemma order_away_header tab nodes order cap (j:word 64) off:
array_ranges tab nodes order cap ->w2n j<=cap ->off<88 ->order_slot order j<>(tab+n2w off)%w.
Proof. intros(A & B & C) J O E;apply(f_equal w2n) in E;rewrite(order_slot_unsigned _ _ _ C J),frame_slot_offset in E;pose proof(w2n_lt order);lia. Qed.
Lemma order_away_node tab nodes order cap (i j:word 64) off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->
order_slot order j<>node_field_word nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(compacted_node_separate _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma bounded_repair_keeps_order m tab nodes order leaf cap j:
array_ranges tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
after_delete_links m tab nodes leaf(order_slot order j)=m(order_slot order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->order_slot order j<>(tab+n2w off)%w) by(exact(fun off=>order_away_header _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->order_slot order j<>node_field_word nodes i(n2w off))
by(intros i off I O;exact(order_away_node _ _ _ _ _ _ _ R I J O)).
unfold after_delete_links;destruct(bool_decide(leaf=load_table m tab 56)) eqn:E.
- unfold free_leaf_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply N;lia);rewrite put_away by(apply H;lia);reflexivity.
- assert(D:leaf<>load_table m tab 56) by(intro Eq;assert(bool_decide(leaf=load_table m tab 56)=true) by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D) as(P & G & S);unfold after_nonroot_repair,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia]).
rewrite put_away;[rewrite put_away by(apply N;[exact S|lia]);reflexivity|].
unfold relink_address;lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem compacted_order_contents m tab leaf cap j:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in
let pos:=lookup_word m nodes leaf 16 in let last:=(load_table m tab 24-n2w 1)%w in
let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->
w2n leaf<=cap ->(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
selected_delete m tab leaf(order_slot order j)=
if bool_decide(pos=last) then m(order_slot order j) else
if bool_decide(j=pos) then Word moved else m(order_slot order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=prepared_delete m tab leaf).
assert(Head:load_table ready tab 56=load_table m tab 56) by(exact(prepared_root_word _ _ _ cap R P M)).
lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab nodes leaf(order_slot order j)=rhs) end.
rewrite(bounded_repair_keeps_order ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(prepared_path_bounds _ _ _ cap R P M L (Path Ne)))).
unfold ready,prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
rewrite put_away by(exact(order_away_header tab nodes order cap j 24 R J ltac:(lia))).
unfold shuffled_from_input;fold order moved;unfold shuffled_memory;destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away by(exact(order_away_node tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos)) eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply put_away;intro Same;apply(f_equal w2n) in Same;destruct R as(_ & _ & OR).
rewrite(order_slot_unsigned _ _ _ OR J),(order_slot_unsigned _ _ _ OR P) in Same.
assert(Eq:j=pos) by(apply w2n_11;lia);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End QbQu.

Module Qbet.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Lemma node_lane_injective nodes cap (i j:word 64) x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n) in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n) by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
rewrite(bounded_node_field nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)),
(bounded_node_field nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition child_lane off:=off=8 \/off=16.
Theorem repaired_child_word m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->child_lane off ->
let changed:=if bool_decide(g=n2w 0) then false else
if bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p) then
bool_decide(i=g) && bool_decide(off=8) else bool_decide(i=g) && bool_decide(off=16) in
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
if changed then sib else lookup_word m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T & Safe & R).
assert(O:off<32) by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32) by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros field B Eq;exact(header_outside_nodes tab nodes cap i(n2w off)field (conj T(conj Safe R)) I Off B (eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w 0))
by(intros j J Eq;destruct(node_lane_injective nodes cap i j off 0 Safe I J O ltac:(lia) Eq);unfold child_lane in Lane;lia).
assert(Left:theWord(put_link m(node_field_word nodes sib(n2w 0))g(node_field_word nodes g(n2w 8)))=theWord(m(node_field_word nodes g(n2w 8)))).
{ rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap g sib 8 0 Safe G S ltac:(lia) ltac:(lia) Eq);lia]. }
unfold lookup_word,free_leaf_memory,relink_memory;rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact L);
rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact P).
unfold changed,relink_address;destruct(bool_decide(g=n2w 0)).
- rewrite put_away by(apply H;lia);rewrite put_away by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(node_field_word nodes g(n2w 8)))=p)).
all:lazymatch goal with |- context[bool_decide(?a = ?b) && bool_decide(?o = ?x)]=>destruct(bool_decide(a=b)) eqn:Ei;destruct(bool_decide(o=x)) eqn:Eo end.
all:cbn [andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite put_away;[rewrite put_away by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _ = node_field_word ?ns ?gr (n2w ?x) =>destruct(node_lane_injective nodes cap i g off x Safe I G O ltac:(lia) Eq) as[Di Do] end;
assert(bool_decide(i=g)=true) by(apply bool_decide_spec;assumption);
match type of Do with ?o = ?x =>assert(bool_decide(off=x)=true) by(apply bool_decide_spec;assumption) end;congruence.
Qed.
End Qbet.

Module Qab0.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Definition indexed_order_entries (m:repair_memory) nodes order (current:word 64) (live:word 64->Prop) (tag:word 64->word 64) bits:=
forall j,w2n j<w2n current ->exists i,m(order_slot order j)=Word i /\live i /\tag i=bits /\lookup_word m nodes i 16=j.
Theorem compacted_order_survivors m tab leaf cap current live tag bits (parent:word 64):
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->
array_ranges tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->
(forall i,live i ->w2n i<=cap) ->tag parent<>bits ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
forall j,w2n j<w2n(current-n2w 1)%w ->exists k,
selected_delete m tab leaf(order_slot order j)=Word k /\live k /\tag k=bits /\k<>parent /\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w) in *.
assert(Small:w2n last<w2n current) by exact(positive_word_predecessor current Positive).
destruct(Entries last Small) as(moved & Last & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Old & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last)) eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+ intro Eq;subst old;contradiction.
+ intro Eq;subst old;change(pos=j) in OP;assert(j=last) by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last) in MP;assert(j=last) by congruence;rewrite H in J;lia.
+ exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos) by(symmetry;exact OP);assert(bool_decide(j=pos)=true) by(apply bool_decide_spec;assumption);congruence.
Qed.
End Qab0.

Module QbpE.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Import Qbet Qab0.
Lemma prepared_other_field m tab leaf cap i off:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
(i<>moved \/off<>16) ->lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(range_nodes_separated _ _ _ _ R) as Sep.
assert(Width:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
pose proof(header_outside_nodes tab nodes cap i(n2w off)24 Sep I Width ltac:(lia)) as Head.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite put_away;[rewrite put_away by(exact(proj1(compacted_node_separate _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(node_lane_injective nodes cap i moved off 16 (proj1(proj2 Sep)) I M O ltac:(lia) Eq);tauto.
Qed.
Theorem prepared_internal_children m tab leaf cap current bits live tag i:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits ->
(forall j,live j ->w2n j<=cap) ->indexed_order_entries m nodes order current live tag bits ->
forall off,child_lane off ->
lookup_word(prepared_delete m tab leaf)nodes i off=lookup_word m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _ (positive_word_predecessor current Positive)) as(moved & Cell & L & Tag & _).
apply(prepared_other_field m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End QbpE.

Module QbvR.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Import Qbet.
Definition splice_changed (m:repair_memory) nodes p g i off:=
if bool_decide(g=n2w 0) then false else
if bool_decide(lookup_word m nodes g 8=p) then bool_decide(i=g) && bool_decide(off=8)
else bool_decide(i=g) && bool_decide(off=16).
Lemma splice_changed_spec m nodes p g i off:
child_lane off ->i<>n2w 0 ->
(lookup_word m nodes i off=p ->i=g) ->
(g<>n2w 0 ->lookup_word m nodes g 8<>lookup_word m nodes g 16 /\
(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)) ->
splice_changed m nodes p g i off=bool_decide(lookup_word m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold splice_changed;destruct(bool_decide(g=n2w 0)) eqn:G.
- symmetry;destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0) by(intro Eq;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live) as(Dist & Edge).
destruct(bool_decide(i=g)) eqn:I.
+ apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];
destruct(bool_decide(lookup_word m nodes g 8=p)) eqn:A;
destruct(bool_decide(lookup_word m nodes g 16=p)) eqn:B;try reflexivity;
try (apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true) by(apply bool_decide_spec;exact H) end;congruence.
+ destruct(bool_decide(lookup_word m nodes i off=p)) eqn:Found.
* apply bool_decide_spec in Found;assert(bool_decide(i=g)=true) by(apply bool_decide_spec;auto);congruence.
* destruct(bool_decide(lookup_word m nodes g 8=p));reflexivity.
Qed.
End QbvR.

Module QbvS.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Lemma tag_outside_journal tab nodes order cap i:
array_ranges tab nodes order cap ->w2n i<=cap ->
~journal_cell tab nodes order cap(node_field_word nodes i(n2w 24)).
Proof.
intros R I [(off & F & E)|[(j & off & J & F & E)|(j & J & E)]].
- apply (header_outside_nodes tab nodes cap i(n2w 24)off(range_nodes_separated _ _ _ _ R) I ltac:(reflexivity) ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T & N & O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
apply(f_equal w2n) in E;rewrite(bounded_node_field nodes i(n2w 24)cap Safe I ltac:(reflexivity)) in E.
assert(S:w2n(n2w off:word 64)<24) by(destruct F as[->|[->| ->]];reflexivity).
rewrite(bounded_node_field nodes j(n2w off)cap Safe J ltac:(lia)) in E;change(w2n(n2w 24:word 64)) with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j)) as[Less|[Same|More]];lia.
- exact(proj1(compacted_node_separate _ _ _ _ i i j 24 R I I J ltac:(lia)) E).
Qed.
Theorem indexed_delete_tag {F}(s:state 64 F) tab nodes order root bytes current cap live tag leaf i:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->
selected_delete(memory s)tab leaf(node_field_word nodes i(n2w 24))=memory s(node_field_word nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=node_field_word nodes i(n2w 24)).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf
(word_points_to a(memory s a)) Table L T Positive).
- intros b Eq W;change(b=a) in Eq;subst b;exact(tag_outside_journal _ _ _ _ _ (proj1 Table) I W).
- reflexivity.
Qed.
End QbvS.

Module QavM.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Record journal_parent_links(m:repair_memory) nodes root bits (live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;
journal_root_parent:lookup_word m nodes root 0=n2w 0;
journal_children_back:branch_backlinks m nodes bits live tag;
journal_children_distinct:forall i,live i ->tag i<>bits ->lookup_word m nodes i 8<>lookup_word m nodes i 16;
journal_parent_edge:forall i,live i ->i<>root -> let p:=lookup_word m nodes i 0 in
live p /\tag p<>bits /\(lookup_word m nodes p 8=i \/lookup_word m nodes p 16=i)
}.
Lemma journal_sibling_role {F}(s:state 64 F) nodes root bits live tag leaf:
ordered_nodes s nodes bits live tag ->
journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->
let p:=lookup_word(memory s)nodes leaf 0 in let sibling:=repair_sibling(memory s)nodes leaf p in
live p /\tag p<>bits /\bypass_live live p leaf sibling /\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot) as(P & Internal & Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P) as(_ & _ & Kids);destruct(Kids Internal) as(l & h & A & B & LL & HH & SL & SH).
pose proof(read_valid_lookup_field _ _ _ _ _ A) as Left;pose proof(read_valid_lookup_field _ _ _ _ _ B) as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,repair_sibling;change(theWord(memory s(node_field_word nodes p(n2w 8)))) with(lookup_word(memory s)nodes p 8);
change(theWord(memory s(node_field_word nodes p(n2w 16)))) with(lookup_word(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf) by(intro X;assert(bool_decide(l=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End QavM.

Module QauB.
Import Base Classical.
Import words.
Import panSem.
Import QavM QfT Qat3 Q1B QFP QdA Qax4.
Open Scope N_scope.

Theorem relocated_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->off<32 -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End QauB.

Module QbGX.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Import Qbet.
Lemma unchanged_repair_field m tab nodes p g sib leaf cap i off:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) ->
(g=n2w 0 \/i<>g \/(off<>8 /\off<>16)) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i off=
lookup_word(put_link m(node_field_word nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep)) as Safe.
assert(W:w2n(n2w off:word 64)<32) by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64) with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->node_field_word nodes i(n2w off)<>(tab+n2w field)%w)
by(intros f F Eq;exact(header_outside_nodes tab nodes cap i(n2w off) f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->
node_field_word nodes i(n2w off)<>node_field_word nodes j(n2w y))
by(intros j y J Y Ne Eq;destruct(node_lane_injective nodes cap i j off y Safe I J O Y Eq);tauto).
unfold lookup_word,free_leaf_memory,relink_memory.
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact L|lia|exact NL]).
rewrite put_away by(apply H;lia);rewrite put_away by(apply N;[exact P|lia|exact NP]).
rewrite put_away;[reflexivity|];unfold relink_address;destruct(bool_decide(g=n2w 0)) eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0) by(intro X;assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem repaired_parent m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
i<>p ->i<>leaf ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 0=
if bool_decide(i=sib) then g else lookup_word m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold lookup_word;destruct(bool_decide(i=sib)) eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 0 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq) as[D _];
assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem repaired_leaf_position m tab nodes p g sib leaf cap i:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
(g=n2w 0 \/i<>g) ->
lookup_word(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)nodes i 16=lookup_word m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(unchanged_repair_field _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia) ltac:(right;discriminate) ltac:(right;discriminate)ltac:(tauto)).
unfold lookup_word;rewrite put_away;[reflexivity|intro Eq;destruct(node_lane_injective nodes cap i sib 16 0 (proj1(proj2 Sep)) I S ltac:(lia)ltac:(lia) Eq);lia].
Qed.
End QbGX.

Module QbC1.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu.
Import Qbet.
Theorem repaired_root m tab nodes p g sib leaf cap:
nodes_separate tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(relink_memory m tab nodes p g sib)tab nodes leaf)tab 56=
if bool_decide(g=n2w 0) then sib else load_table m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 ->
(tab+n2w 56)%w<>node_field_word nodes i off)
by(intros i off I O;exact(header_outside_nodes tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold load_table,free_leaf_memory,relink_memory.
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact L|reflexivity]);
rewrite put_away by frame_offsets;rewrite put_away by(apply A;[exact P|reflexivity]).
unfold relink_address;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with |- context[put_link _ (if ?e then _ else _) _ _]=>destruct e end;
rewrite put_away by(apply A;[exact G|reflexivity]);rewrite put_away by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem freed_root m tab nodes leaf cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
load_table(free_leaf_memory(put_link m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold load_table,free_leaf_memory;rewrite put_away by frame_offsets;
rewrite put_away by(exact(header_outside_nodes tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity) ltac:(lia)));
rewrite put_at;reflexivity. Qed.
End QbC1.

Module Qbzg.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM.
Definition bypass_root (root p sibling:word 64):=if bool_decide(root=p) then sibling else root.
Definition reroute_parent (sibling grand i old:word 64):=if bool_decide(i=sibling) then grand else old.
Lemma bypass_same p sibling:bypass_child p sibling p=sibling.
Proof. unfold bypass_child;destruct(bool_decide(p=p)) eqn:E;[reflexivity|assert(bool_decide(p=p)=true) by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma bypass_other p sibling c:c<>p ->bypass_child p sibling c=c.
Proof. intro D;unfold bypass_child;destruct(bool_decide(c=p)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem bypass_parent_links m after nodes root bits live tag leaf p sib g:
journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->
lookup_word m nodes leaf 0=p ->lookup_word m nodes p 0=g ->
bypass_live live p leaf sib ->lookup_word m nodes sib 0=p ->
((lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)) ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) ->
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)) ->
journal_parent_links after nodes (bypass_root root p sib) bits (bypass_live live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR) as(P & PI & AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL & SP & SD).
assert(Grole:p<>root ->bypass_live live p leaf g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne) as(GL & GI & E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);
destruct Pair as[(A & B')|(A & B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word m nodes i off<>leaf /\lookup_word m nodes i off<>sib).
{ intros i off(V & Ne & _) Internal Lane;pose proof(Back i off V Internal Lane) as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
let c:=lookup_word m nodes i off in
bypass_live live p leaf(bypass_child p sib c) /\ lookup_word after nodes(bypass_child p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane) as(NL & NS).
pose proof(Back i off(proj1 Keep)Internal Lane) as B;fold c in B,NL,NS.
destruct(classical_dec(c=p)) as[Eq|D].
- rewrite Eq,bypass_same in *;split;[exact Sib|rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:S].
+ congruence.
+ assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence.
- rewrite bypass_other by exact D;assert(K:bypass_live live p leaf c) by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold reroute_parent;destruct(bool_decide(c=sib)) eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold bypass_root;destruct(bool_decide(root=p)) eqn:E.
+ apply bool_decide_spec in E;rewrite(Par sib Sib);unfold reroute_parent;destruct(bool_decide(sib=sib)) eqn:D;[congruence|assert(bool_decide(sib=sib)=true) by(apply bool_decide_spec;reflexivity);congruence].
+ assert(K:bypass_live live p leaf root) by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold reroute_parent;destruct(bool_decide(root=sib)) eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl)) as(_ & A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl)) as(_ & B).
pose proof(Dist i(proj1 K)Internal);unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=p)) eqn:X;destruct(bool_decide(lookup_word m nodes i 16=p)) eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V & NP & NL);rewrite(Par i K);unfold reroute_parent.
destruct(bool_decide(i=sib)) eqn:E.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;unfold bypass_root in NotRoot;assert(bool_decide(root=p)=true) as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D) as(GK & GI & GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite bypass_same;auto.
+ assert(NS:i<>sib) by(intro X;assert(bool_decide(i=sib)=true) by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold bypass_root in NotRoot;destruct(bool_decide(root=p)) eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR) as(Q & QI & Edge);set(q:=lookup_word m nodes i 0) in *.
assert(QP:q<>p) by(intro X;rewrite X in Edge;destruct Pair as[(A & B)|(A & B)];destruct Edge;congruence).
assert(QK:bypass_live live p leaf q) by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply bypass_other;exact NP.
Qed.
End Qbzg.

Module QbQv.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Theorem indexed_nonroot_effect {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
let g:=lookup_word m nodes p 0 in let after:=selected_delete m tab leaf in
load_table after tab 56=bypass_root root p sib /\
(forall i,bypass_live live p leaf i ->lookup_word after nodes i 0=reroute_parent sib g i(lookup_word m nodes i 0)) /\
(forall i,live i ->tag i=bits ->lookup_word after nodes i 16=lookup_word(prepared_delete m tab leaf)nodes i 16) /\
(forall i off,bypass_live live p leaf i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child p sib(lookup_word m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(K:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L Nonroot) as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=lookup_word m nodes p 0).
set(ready:=prepared_delete m tab leaf).
destruct(Leaves leaf L Leaf) as(PB & _);change(w2n(lookup_word m nodes leaf 16)<=cap) in PB.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite Cell;exact(Idx _ ML)).
assert(Head:load_table ready tab 56=root) by(rewrite <-H;apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->lookup_word ready nodes i 0=lookup_word m nodes i 0).
{ intros i I;rewrite <-N;apply(prepared_other_field _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->child_lane off ->lookup_word ready nodes i off=lookup_word m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(prepared_internal_children _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:repair_sibling ready nodes leaf p=sib).
{ unfold sib,repair_sibling;change(theWord(ready(node_field_word nodes p(n2w 8)))) with(lookup_word ready nodes p 8);
change(theWord(ready(node_field_word nodes p(n2w 16)))) with(lookup_word ready nodes p 16);
rewrite(Kid _ 8 P IP (or_introl eq_refl)),(Kid _ 16 P IP (or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(lookup_word m nodes g 8=p \/lookup_word m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap) by(destruct(classical_dec(g=n2w 0)) as[->|D];[apply N.le_0_l|exact(Idx _ (proj1(Grole D)))]).
assert(Final:selected_delete m tab leaf=free_leaf_memory(relink_memory ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(after_delete_links ready tab (load_table m tab 40) leaf=rhs) end;rewrite N;unfold after_delete_links;rewrite Head.
destruct(bool_decide(leaf=root)) eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold after_nonroot_repair;fold (lookup_word ready nodes leaf 0);rewrite(Pr leaf (Idx _ L));
fold p;fold (lookup_word ready nodes p 0);rewrite(Pr p (Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(free_leaf_memory(relink_memory ready tab nodes p g (repair_sibling ready nodes leaf p))tab nodes leaf=rhs) end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(repaired_root _ _ _ _ _ _ _ cap (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L)),Head.
unfold bypass_root;destruct(bool_decide(root=p)) eqn:B;destruct(bool_decide(g=n2w 0)) eqn:E;try reflexivity.
+ apply bool_decide_spec in B;assert(Q:g=n2w 0) by(unfold g;rewrite <-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true) by(apply bool_decide_spec;exact Q);congruence.
+ apply bool_decide_spec in E;assert(D:p<>root) by(intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D) as(GV & _);exfalso;apply(NZ g GV);exact E.
- split.
+ intros i(V & NP & NL);rewrite Final,(repaired_parent _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib))(Idx _ L)(Idx _ V) NP NL),(Pr i (Idx _ V));reflexivity.
+ split.
* intros i V It;rewrite Final;apply(repaired_leaf_position _ _ _ _ _ _ _ cap i (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n) as(_ & GI & _);congruence].
* intros i off(V & _ & _) Internal Lane;rewrite Final.
rewrite(repaired_child_word ready tab nodes p g sib leaf cap i off (range_nodes_separated _ _ _ _ R) (Idx _ P) GB (Idx _ (proj1 Sib)) (Idx _ L) (Idx _ V) Lane).
change((if splice_changed ready nodes p g i off then sib else lookup_word ready nodes i off)=bypass_child p sib (lookup_word m nodes i off));rewrite(splice_changed_spec ready nodes p g i off Lane (NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane) as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G) as(GV & GI & Edge);rewrite(Kid g 8 GV GI (or_introl eq_refl)),(Kid g 16 GV GI (or_intror eq_refl));auto.
Qed.
Theorem indexed_nonroot_splice {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in let sib:=repair_sibling m nodes leaf p in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
ordered_nodes(set_memory(selected_delete m tab leaf)s) nodes bits (bypass_live live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Order & _ & Bounds & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Order Links L D) as(_ & _ & S & Strict).
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & _ & Kids).
apply(ordered_after_bypass s _ nodes bits live tag p sib leaf Order (journal_children_back _ _ _ _ _ _ Links) eq_refl S Strict).
- intros i V;unfold lookup_word,m;rewrite(indexed_delete_tag s tab nodes order root bytes current cap live tag leaf i T L Tag Pos (Bounds i V)).
exact(read_valid_lookup_field _ _ _ _ _ (proj1(Order i V))).
- exact Kids.
Qed.
End QbQv.

Module Qagz.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import QbQu Qa8.
Lemma stable_journal_header tab nodes order cap f:
array_ranges tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 ->
~journal_cell tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C [(off & D & E)|[(j & off & J & D & E)|(j & J & E)]].
- destruct D as[->|[->| ->]];apply offset_equal in E;try congruence;change(dimword 64) with 18446744073709551616;lia.
- exact(header_outside_nodes tab nodes cap j(n2w off) f (range_nodes_separated _ _ _ _ R) J ltac:(destruct D as[->|[->| ->]];reflexivity) F E).
- exact(order_away_header tab nodes order cap j f R J F (eq_sym E)).
Qed.
Theorem indexed_delete_stable_header {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
f<88 ->f<>24 ->f<>56 ->f<>72 ->
selected_delete(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(indexed_delete_frame s tab nodes order root bytes current cap live tag leaf (word_points_to a(memory s a)) T L Tag Pos).
- intros b Eq Inside;change(b=a) in Eq;subst b;exact(stable_journal_header tab nodes order cap f (proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End Qagz.

Module Qckd.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.

Import Qbet Qab0.
Import QbpE QbQu.
Lemma prepared_moved_position m tab leaf cap:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
let last:=(load_table m tab 24-n2w 1)%w in let moved:=theWord(m(order_slot order last)) in
array_ranges tab nodes order cap ->w2n moved<=cap ->pos<>last ->
lookup_word(prepared_delete m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(header_outside_nodes tab nodes cap moved(n2w 16)24 (range_nodes_separated _ _ _ _ R) M ltac:(reflexivity)ltac:(lia)) as H.
unfold prepared_delete;fold nodes last;change(theWord(m(node_field_word nodes leaf(n2w 16)))) with pos.
unfold lookup_word;rewrite put_away by congruence;unfold shuffled_from_input;fold order moved;unfold shuffled_memory.
destruct(bool_decide(pos=last)) eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem compacted_order_inverse m tab leaf current cap live tag bits j k:
let nodes:=load_table m tab 40 in let order:=load_table m tab 48 in let pos:=lookup_word m nodes leaf 16 in
load_table m tab 24=current ->0<w2n current ->w2n current<=cap ->array_ranges tab nodes order cap ->
w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->
indexed_order_entries m nodes order current live tag bits ->
(leaf<>load_table m tab 56 ->bounded_delete_links m nodes leaf cap) ->
w2n j<w2n(current-n2w 1)%w ->selected_delete m tab leaf(order_slot order j)=Word k ->
lookup_word(prepared_delete m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w) in *.
pose proof(positive_word_predecessor current Pos) as Last;fold last in Last.
destruct(Entries last Last) as(moved & End & ML & MT & MP).
destruct(Entries j ltac:(lia)) as(old & Pre & OL & OT & OP).
assert(M:w2n(theWord(m(order_slot order(load_table m tab 24-n2w 1)%w)))<=cap) by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved) by(intro E;rewrite E,MP in OP;rewrite <-OP in J;lia).
pose proof(compacted_order_contents m tab leaf cap j R P M ltac:(lia) L Path) as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:lookup_word(prepared_delete m tab leaf) nodes old 16=j).
{ rewrite <-OP;unfold nodes;apply(prepared_other_field _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last)) eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos)) eqn:At.
+ apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(prepared_moved_position m tab leaf cap R M) as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true) by(apply bool_decide_spec;exact E);congruence.
+ rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End Qckd.

Module Qcwn.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QbQv.
Theorem indexed_nonroot_parents {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
journal_parent_links(selected_delete m tab leaf)nodes(load_table(selected_delete m tab leaf)tab 56)
bits(bypass_live live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(R & Par & _ & Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=repair_sibling m nodes leaf p);set(g:=lookup_word m nodes p 0).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & Root & _) & _).
destruct(journal_sibling_role s nodes root bits live tag leaf Ord Links L D) as(P & PI & S & _).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D) as(_ & _ & E);fold p in E.
assert(Pair:(lookup_word m nodes p 8=leaf /\lookup_word m nodes p 16=sib) \/
(lookup_word m nodes p 8=sib /\lookup_word m nodes p 16=leaf)).
{ unfold sib,repair_sibling;change(theWord(m(node_field_word nodes p(n2w 8)))) with(lookup_word m nodes p 8).
destruct(bool_decide(lookup_word m nodes p 8=leaf)) eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:lookup_word m nodes p 8<>leaf) by(intro X;assert(bool_decide(lookup_word m nodes p 8=leaf)=true) by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(bypass_parent_links m (selected_delete m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite <-A;apply Back;first[assumption|right;reflexivity]|rewrite <-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V) as(_ & _ & Next);destruct(Next Int) as(l & h & A & B & LL & HH & _).
unfold m;destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A)|rewrite(read_valid_lookup_field _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End Qcwn.

Module Qcwo.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QbQv.
Import Qckd.
Theorem nonroot_surviving_ordinals {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=lookup_word m nodes leaf 0 in
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->indexed_order_entries m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
indexed_order_entries(selected_delete m tab leaf) nodes order (current-n2w 1)%w (bypass_live live p leaf) tag bits /\
forall i,bypass_live live p leaf i ->tag i=bits ->w2n(lookup_word(selected_delete m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & _).
pose proof Tree as(_ & _ & Idx & Leaves).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag)) as P;change(w2n(lookup_word m nodes leaf 16)<=cap) in P.
pose proof(rollback_tree_links s nodes root bits cap live tag leaf Tree L Tag D) as Path;change(bounded_delete_links m nodes leaf cap) in Path.
destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D) as(_ & _ & LeafPos & _);fold m bits in LeafPos.
destruct(Entries _ (positive_word_predecessor current Pos)) as(moved & End & ML & MT & MP).
assert(M:w2n(theWord(m(order_slot order(current-n2w 1)%w)))<=cap) by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D) as(_ & PI & _);fold p in PI.
split.
- intros j J.
pose proof(compacted_order_survivors m tab leaf cap current live tag bits p) as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R (Idx _ L) P Idx PI Entries (fun _=>Path) j J) as(k & Read & Alive & Terminal & NP & NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(compacted_order_inverse m tab leaf current cap live tag bits j k) as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R (Idx _ L) P Idx Entries (fun _=>Path) J Read).
- intros i(V & _ & _) It;rewrite(LeafPos i V It).
pose proof(prepared_field_view m tab leaf cap i 16) as Field;rewrite N,O,C in Field.
destruct(Field R P M (Idx _ V) ltac:(lia)) as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End Qcwo.

Module QPA.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QbQv.
Import Qagz Qckd Qcwn Qcwo.
Definition linked_journal_table {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=
indexed_rollback_table s tab nodes order root bytes current cap live tag /\
journal_parent_links(memory s) nodes root (bytes*n2w 8)%w live tag /\
indexed_order_entries(memory s)nodes order current live tag (bytes*n2w 8)%w.
Theorem delete_linked_nonroot {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let p:=lookup_word m nodes leaf 0 in let after:=selected_delete m tab leaf in
linked_journal_table s tab nodes order root bytes current cap live tag ->0<w2n current ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->
linked_journal_table(set_memory after s)tab nodes order(load_table after tab 56)bytes(current-n2w 1)%w cap(bypass_live live p leaf)tag.
Proof.
intros m p after(T & Links & Entries) Pos L Leaf D;set(bits:=(bytes*n2w 8)%w) in *.
pose proof T as(R & Size & Bytes & Count & Nodes & OrderSlot & Root & Tree & _).
pose proof Tree as(Ord & RootLive & Idx & _).
pose proof(indexed_nonroot_parents s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as Parents.
destruct(nonroot_surviving_ordinals s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(Items & Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->
leaf_table_slot s tab off v ->leaf_table_slot(set_memory after s)tab off v).
{ intros off v Small A B C [Dom Old];split;[exact Dom|].
change(selected_delete(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(indexed_delete_stable_header s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':leaf_table_slot(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(indexed_selected_count s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':leaf_table_slot(set_memory after s)tab 56(load_table after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(positive_word_predecessor current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(indexed_nonroot_splice s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+ destruct(indexed_nonroot_effect s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D) as(New & _).
fold m after p in New;rewrite New;unfold bypass_root;destruct(bool_decide(root=p)) eqn:Same.
* exact(proj1(proj2(proj2(journal_sibling_role s nodes root bits live tag leaf Ord Links L D)))).
* split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true) by(apply bool_decide_spec;exact X);congruence|congruence]].
+ split;[intros i(V & _);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot) as(Q & Internal & Edge).
set(q:=lookup_word after nodes i 0) in *.
split;[exact Q|split;[exact Internal|]].
change(w2n(lookup_word after nodes q 0)<=cap).
destruct(classical_dec(q=load_table after tab 56)) as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _ (proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J) as(i & Read & V & _);exists i;auto.
Qed.
End QPA.

Module Qcwp.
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
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import Parameters SourceSemantics.
Import Qvc Qa6D Qa7K QsI Qad Qh9 QQ QZ.
Import QbaQ QbaR Qi6 Qdt QaD.
Import Qhj.
Import QcV Qjp Qa49 QjT.
Import QcF.
Import QlF QJg QjW QVr QfT QsT.
Import QYM QPA QavM QauB Q1B Qab0.
Definition staged_journal {F} (s:state 64 F) tab nodes order root bytes pos nl cap live tag :=
staged_leaf_index s tab nodes order root bytes pos nl cap live tag /\
journal_parent_links(memory s)nodes root (bytes*n2w 8)%w live tag /\
forall j,w2n j<w2n(pos+n2w 1)%w -> exists i,memory s(order_slot order j)=Word i /\
((live i /\ tag i=(bytes*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)nodes i 16=j.
End Qcwp.

Module Qddh.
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
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import Parameters SourceSemantics.
Import Qvc Qa6D Qa7K QsI Qad Qh9 QQ QZ.
Import QbaQ QbaR Qi6 Qdt QaD.
Import Qhj.
Import QcV Qjp Qa49 QjT.
Import QcF.
Import Qbf6 Qbpw QYM QSs QSi.
Import Base Classical.
Import words.
Import panSem.
Import QavM QfT Qat3 Q1B QFP QdA Qax4.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->(off=0 \/ off=8 \/ off=16) -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/ off=8 \/ off=16) ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/ off=8 \/ off=16) by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem growing_journal_allocator {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(journal_parent_links(memory s)old root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory s)old i 16=j)) ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,insertion_table_layout t tab heap nodes ord count size stride (2*cap) /\
staged_leaf_index t tab nodes ord root(n2w size)pos nl (2*cap) live tag /\insertion_parent live tag(recorded_edge t nodes)root d p n /\ journal_parent_links(memory t)nodes root (n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory t(order_slot ord j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ lookup_word(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End [Greater Bound] BL Fit Large (Links & Inverse) Run.
destruct Lay as (R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as (Lo & NR & OR).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 N) (proj2 O) T Head Hp Lim Al AO End Greater Fit Large Run) as (nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
destruct(relocate_staged_leaf s t tab old order nn oo root(n2w size)pos nl cap live tag p n d (mapped_preserved _ _ _ _ Run M) ltac:(lia) AN R2 Dom Root Copy OC BL P Stage Par) as (Stage2 & Par2).
assert(Slots:growth_leaf_slots s tab size count).
{ split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n heap_limit) with 2952790016 in Lim.
destruct(grown_node_table_layout s t tab heap idx size stride count cap ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Slots (conj Greater Bound) ltac:(lia) Width ltac:(change(dimword 64) with 18446744073709551616;nia) Run)
as (nodes & ord & stop & Layout & _).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(unused_allocation_header s t tab heap idx cap stride ret (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_ & Tree & _);destruct Tree as(Ordered & Top & Bounds & _).
apply(copied_journal_parents s (memory t) old nodes root (n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V [->|[->| ->]];first [exact(Copy i 0 (Bounds i V) eq_refl)|exact(Copy i 1 (Bounds i V) eq_refl)|exact(Copy i 2 (Bounds i V) eq_refl)].
- intros j J;destruct(Inverse j J) as(i & Entry & Leaf & Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap) by(destruct Leaf as[(V & _)| ->];[destruct Stage as(_ & (_ & _ & B & _) & _);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl) as Lane;change(memory t(node_field_word nodes i(n2w 16))=memory s(node_field_word old i(n2w 16))) in Lane;unfold lookup_word;rewrite Lane;exact Ordinal.
Qed.
End Qddh.

Module Qddi.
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
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import Parameters SourceSemantics.
Import Qvc Qa6D Qa7K QsI Qad Qh9 QQ QZ.
Import QbaQ QbaR Qi6 Qdt QaD.
Import Qhj.
Import QcV Qjp Qa49 QjT.
Import QcF.
Import Qbf6 Qbpw QYM QSs QSi.
Import QF3 QacL Qbvv QVr.
Import Q1B Qb9o Qcwp Qddh QauB.
Theorem growing_linked_internal_ready {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\ staged_journal t tab nodes ord root(n2w size)pos nl (2*cap) live tag.
Proof.
intros count M Base Layout (Stage & Links & Inverse) Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_journal_allocator entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large (conj Links Inverse) Call) as (-> & nodes & ord & Layout2 & Stage2 & Parent & Links2 & Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
destruct(initialized_split_after_alloc pre fin tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as (Ret & Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(staged_journal fin tab nodes ord root(n2w size)pos nl (2*cap) live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_frame pre fin tab nodes ord idx (2*cap) d ret Ranges BI (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Ns Tail) as(_ & _ & Header & Other & Order).
pose proof Stage2 as(_ & (Ordered & Top & B & _) & _).
assert(Field:forall i off,live i ->off<32 ->memory fin(node_field_word nodes i(n2w off))=memory pre(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(relocated_journal_parents pre (memory fin) nodes nodes root (n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count) in J;destruct(Inv2 j J) as(i & E & Leaf & Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold lookup_word;destruct Leaf as[(V & _)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia) ltac:(congruence) ltac:(lia));exact Slot.
Qed.
End Qddi.

Module Qddj.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3 Qat3 QawU.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qbzg QEC QUG.
Theorem insert_parent_links m after nodes root bits live tag n p ni nl d:
journal_parent_links m nodes root bits live tag ->live root ->live n ->lookup_word m nodes n 0=p ->
~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
(forall i off,live i ->tag i<>bits ->child_lane off ->live(lookup_word m nodes i off)) ->
(forall i,live i ->lookup_word after nodes i 0=reroute_parent n ni i(lookup_word m nodes i 0)) ->
lookup_word after nodes ni 0=p ->lookup_word after nodes nl 0=ni ->
(forall i off,live i ->tag i<>bits ->child_lane off ->
lookup_word after nodes i off=bypass_child n ni(lookup_word m nodes i off)) ->
((lookup_word after nodes ni 8=n /\lookup_word after nodes ni 16=nl) \/
(lookup_word after nodes ni 8=nl /\lookup_word after nodes ni 16=n)) ->
journal_parent_links after nodes (splice_root p ni root)bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(V:forall i,live i ->live' i) by(unfold live',inserted_live;auto).
assert(OT:forall i,live i ->tag' i=tag i) by(intros i L;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(TL:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0 <->n=root).
{ split;[intros Z;destruct(classical_dec(n=root)) as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite <-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:lookup_word after nodes n 0=ni) by(rewrite(OldP n N);unfold reroute_parent;destruct(bool_decide(n=n)) eqn:E;[reflexivity|assert(bool_decide(n=n)=true) by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->lookup_word after nodes i 0=lookup_word m nodes i 0)
by(intros i L D;rewrite(OldP i L);unfold reroute_parent;destruct(bool_decide(i=n)) eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i [L|[->| ->]];auto.
- unfold splice_root;destruct(decide(p=n2w 0)) as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off [L|[->| ->]] Int Lane.
+ rewrite(OT i L) in Int;rewrite(Edge i off L Int Lane);set(c:=lookup_word m nodes i off).
assert(LC:live c) by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane) as B;fold c in B.
destruct(classical_dec(c=n)) as[Eq|D];[rewrite Eq,bypass_same,NewP;congruence|rewrite bypass_other by exact D;rewrite Other by assumption;exact B].
+ destruct Branch as[(A & B)|(A & B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+ contradiction.
- intros i [L|[->| ->]] Int.
+ rewrite(OT i L) in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold bypass_child;destruct(bool_decide(lookup_word m nodes i 8=n)) eqn:A;destruct(bool_decide(lookup_word m nodes i 16=n)) eqn:B;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+ destruct Branch as[(A & B)|(A & B)];congruence.
+ contradiction.
- intros i [L|[->| ->]] Nonroot.
+ destruct(classical_dec(i=n)) as[->|D].
* rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A & _)|(_ & B)];auto]].
* rewrite Other by assumption.
assert(IR:i<>root) by(intro X;unfold splice_root in Nonroot;destruct(decide(p=n2w 0)) as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR) as(Q & QI & E);set(q:=lookup_word m nodes i 0) in *.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_other;exact D.
+ rewrite NewP;assert(D:p<>n2w 0) by(intro Eq;unfold splice_root in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root) by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR) as(Q & QI & E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply bypass_same.
+ rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_ & B)|(A & _)];auto]].
Qed.
End Qddj.

Module Qddk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qba QU Qfv Qad QdA QpD QfT Qat3 Q1B QBV Qci0 QciZ QcL3 QWv QhP QavM Qbet Qddj Qbzg Qax4 QEC QUG Qrs.
Open Scope N_scope.

Lemma published_child left right n ni off :
left<>right -> (left=n \/ right=n) ->child_lane off ->
(if decide(off=publish_offset left n) then ni else if decide(off=8) then left else right)
=bypass_child n ni (if decide(off=8) then left else right).
Proof.
intros Dist Side [->| ->];unfold publish_offset,bypass_child;
repeat destruct(decide _);repeat destruct(bool_decide _) eqn:H;try reflexivity;
repeat match goal with H:bool_decide _=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>assert(~P) by(intro E;apply (proj2(bool_decide_spec P)) in E;congruence);clear H end;
intuition congruence.
Qed.

Theorem installed_journal_parent_links {F}(s t:state 64 F) tab nodes order cap root bits live tag n p ni nl d ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->
journal_parent_links(memory s) nodes root bits live tag ->ordered_nodes s nodes bits live tag ->
live root -> live n ->lookup_word(memory s)nodes n 0=p ->
(forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl -> ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
has_word s(strlit "t")tab -> eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
journal_parent_links(memory t) nodes (splice_root p ni root) bits (inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as [NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/ live p).
{ destruct(classical_dec(n=root)) as[->|Other];[left;congruence|right;rewrite <-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap) by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p) by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence) ltac:(congruence) IP T Read I L Sub P Run)
as(A & B & C & Branch & _).
assert(Convert:forall i off v,node_link t nodes i off v -> lookup_word(memory t)nodes i off=v)
by(intros i off v E;unfold node_link,lookup_word in *;rewrite E;reflexivity).
apply(insert_parent_links (memory s) (memory t) nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int [->| ->];destruct(Tree i V) as(_ & _ & Children);
destruct(Children Int) as(l & h & Left & Right & LL & HH & _);
first[rewrite(read_valid_lookup_field _ _ _ _ _ Left);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ Right);exact HH].
- intros i V;unfold reroute_parent;destruct(bool_decide(i=n)) eqn:Eq.
+ apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+ assert(Ne:i<>n) by(intro E;apply(proj2(bool_decide_spec _)) in E;congruence).
unfold lookup_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bound i V) ltac:(congruence) ltac:(congruence) Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p)) as[->|Other].
+ assert(Nonzero:=NZ p V).
assert(NR:n<>root) by(intro E;subst n;congruence).
destruct(Up n N NR) as(_ & _ & Edge);rewrite Parent in Edge.
destruct(Tree p V) as(_ & _ & Kids);destruct(Kids Int) as(l & h & Left & Right & _).
pose proof(read_valid_lookup_field _ _ _ _ _ Left) as Lo;pose proof(read_valid_lookup_field _ _ _ _ _ Right) as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int) as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence) Nonzero T Read I L Sub P Left Run) off Lane) as Write.
pose proof(published_child l h n ni off Ne Edge Lane) as Eq.
assert(At:lookup_word(memory s)nodes p off=if decide(off=8) then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold lookup_word at 1;rewrite Write.
destruct(decide(off=publish_offset l n));[exact Eq|rewrite <-At in Eq|-*;exact Eq].
+ assert(Small:off<32) by(destruct Lane;subst;lia).
assert(Nonzero:off<>0) by(destruct Lane;subst;lia).
assert(Diff:lookup_word(memory s)nodes i off<>n) by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite bypass_other by exact Diff;unfold lookup_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP (Bound i V) Small Nonzero (or_intror(conj (fun E:i=ni=>FI (eq_rect i live V ni E)) Other)) T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X & Y)|(X & Y)];[right|left];split;apply Convert;assumption.
Qed.
End Qddk.

Module QcN7.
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
Import QUG QEC QSs QSi Qci0.
Import Qddk QZs QPA QavM Qab0 Q1B Qat3.
Theorem general_splice_linked {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ lookup_word(memory s)nodes i 16=j) ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as (Ordered & Top & Bound & _);pose proof Ordered as OrderInfo.
pose proof Lay as (Range & BI & Size & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
pose proof Links as [NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits) by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:lookup_word(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V & Cut & [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold lookup_word,node_link in *;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold lookup_word,node_link in *;rewrite Right in B;exact B. }
split.
- apply(general_splice_indexed s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);
try assumption. intros j J;destruct(Entries j J) as(i & Cell & V & Pos);exists i;tauto.
- split.
+ exact(installed_journal_parent_links s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+ assert(Cases:p=n2w 0 \/ (live p /\ tag p<>bits)).
{ destruct Par as[(Z & _)|(V & Cut & _)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap) by(destruct Cases as[->|(V & _)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J) as(i & Cell & Kind & Pos).
assert(Live:inserted_live live ni nl i) by(unfold inserted_live;tauto).
assert(Tag:inserted_tag tag ni nl d bits i=bits)
by(unfold inserted_tag;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap) by(destruct Kind as[(V & _)| ->];auto).
assert(Other:i<>ni /\ i<>p).
{ destruct Kind as[(V & It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV & PT)];split;intuition congruence. }
exists i;rewrite(relink_order_frame s t tab nodes order cap ni nl n p ret j Range BI BL (Bound n N) BP ltac:(lia) T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold lookup_word in *;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL (Bound n N) BP BoundI eq_refl ltac:(discriminate) (or_intror Other) T Read I L Sub P Run);exact Pos.
Qed.
End QcN7.

Module Qddl.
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
Import QUx.
Import Qc6.
Import QU Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY.
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qi6.
Import QsI.
Import QaOO QhP QTR Quv.
Import QdA QaTn QaAC.
Import QhC QaUs.
Import QaRo.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QTR QaAC QUx Qc6 Qfo.
Import Parameters SourceSemantics.
Import Qvc Qa6D Qa7K QsI Qad Qh9 QQ QZ.
Import QbaQ QbaR Qi6 Qdt QaD.
Import Qhj.
Import QcV Qjp Qa49 QjT.
Import QcF.
Import Qbf6 Qbpw QYM QSs QSi.
Import QF3 QacL Qbvv QVr.
Import QpD QC2 Qcjj QZs QEC QUG.
Import Qcwp Qddi QcN7 QPA.
Theorem growing_linked_splice {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_journal s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,linked_journal_table t tab nodes ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof (proj1 Stage) as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growing_linked_internal_ready entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call) as (-> & moved & ord & (Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16) & (_ & Links & Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exists moved,ord;change(linked_journal_table fin tab moved ord(splice_root p idx root)(n2w size)count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)).
apply(general_splice_linked pre fin tab moved ord heap size stride (2*cap) root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia) ltac:(intro E;rewrite E in Bound;lia) IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(node_word z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- exact Tail.
Qed.
End Qddl.

Module Qcwq.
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
Import Q1B QauB Qcwp Qddl QPA QhP.
Theorem last_fresh_pair_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->growth_fits cap stride ->allocated_growth_fits cap stride ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists moved ord,linked_journal_table t tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits).
Proof.
intros ni count bits Lay ((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items) Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
assert(Full:staged_journal pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(relocated_journal_parents s (memory pre) nodes nodes root bits live tag Links (proj1 Tree) (proj1(proj2 Tree)) Field)|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
+ destruct(Items j Prior) as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold lookup_word;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold lookup_word,node_link in *;change(memory pre) with (memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre) by exact(mapped_preserved _ _ _ _ Call M).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
change(exists moved ord,linked_journal_table fin tab moved ord(splice_root p ni root)(n2w size)count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)).
exact(growing_linked_splice pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim AN AO End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End Qcwq.

Module QaYS.
Import Base Classical.
Import words.
Import panSem.
Import QPA Qh9 QaD Qat3 QfT QCq QEC QUG Qjo Q1B.
Open Scope N_scope.




Definition routed_linked {F} (s:state 64 F) tab keys nodes order root size stride pos cap live tag :=
routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
linked_journal_table s tab nodes order root(n2w size)pos cap live tag.
End QaYS.

Module QaTu.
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
Import QeQ QacM.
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
Import Qac2 Q4F Qjo Qjx QUn QCq.
Import QcV Qi6.
Import QbPS Qe9 QwK.
Import QbPT.
Import Qcwq QaYS QPA QhP.
Definition linked_ready {F} (s:state 64 F) tab keys nodes order size stride cap pos next :=
fresh_layout s tab keys nodes order pos size stride cap next /\ exists root live tag,
routed_linked s tab keys nodes order root size stride pos cap live tag /\ forall i,live i ->0<w2n i<w2n next.
End QaTu.

Module Qa89.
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
Import QuY QaTu QaYS QjE.
Definition linked_access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
End Qa89.

Module Qb2A.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.
Import QJQ QJg QJW Qqc QJ2 Qtz QFd.
Import Parameters.
Import Qft Qeb Qpd QH1.
Import QfT QJL Qrs.
Import QbLb QiW QhP Q1Y.
Import QFn Qh9 Q1t Qa8Y QaFi Qkw.
Import QBV QbyP QPA QavM Qab0 Q1B Qat3.
Lemma update_existing_linked {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
linked_journal_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
linked_journal_table t tab nodes order root bytes count cap live tag.
Proof.
intros (Index & Links & Items) Li Tag T I V Run.
split;[exact(update_existing_indexed s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as ((Lo & NR & OR) & Cap & Len & Count & Ns & Ord & Root & (Tree & Top & Bound & _) & _).
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as(_ & Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->
lookup_word(memory t)nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Small Diff;unfold lookup_word;rewrite Mem;[reflexivity|].
intro Eq;destruct(node_address_unique nodes order cap i idx off 8 NR (Bound i L) (Bound idx Li) Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8) by discriminate.
assert(Sixteen:16<>8) by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+ exact NZ.
+ rewrite(Field root 0 Top eq_refl (or_introl Zero));exact RP.
+ intros i off L Int Lane;assert(Small:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Small (or_intror Int)).
destruct(Tree i L) as(_ & _ & Kids);destruct(Kids Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl (or_introl Zero));exact(Back i off L Int Lane).
+ intros i L Int;rewrite(Field i 8 L eq_refl (or_intror Int)),(Field i 16 L eq_refl (or_intror Int));exact(Dist i L Int).
+ intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl (or_introl Zero)).
destruct(Parent i L Ne) as(P & Internal & Edge);rewrite(Field _ 8 P eq_refl (or_intror Internal)),(Field _ 16 P eq_refl (or_intror Internal));auto.
- intros j Below;destruct(Items j Below) as(i & Entry & L & It & Pos).
exists i;rewrite(Field i 16 L eq_refl (or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),(bounded_node_field nodes idx(n2w 8) cap Fit (Bound idx Li) ltac:(reflexivity)) in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8) in Eq;pose proof(Bound idx Li);lia.
Qed.
End Qb2A.

Module Qa9a.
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
Import QeQ.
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
Import QCq Qjo QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.

Import QjO Q8W Qac3 QwK Qe9.
Import QaYS QaTu Qb2A QPA.
Definition growing_linked_result {F}(t:state 64 F) tab heap keys nodes order size stride cap pos next:=
linked_ready t tab keys nodes order size stride cap pos next \/exists ns ord,
linked_ready t tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\table_array_storage t tab (2*cap).
Import QcU.
End Qa9a.

Module Qba1.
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
Import QeQ QacM.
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
Import Qac2 Q4F Qjo Qjx QUn QCq.
Import QcV Qi6.
Import QbPS Qe9 QwK.
Import QbPT.
Import Qcwq QaYS QPA QhP.
Import Qjz QaTu Qa9a Qb2A Q8B QcU.
Theorem resident_linked_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal) as Index.
destruct(resident_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(last_fresh_pair_journal s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_ & NR & _);lia) Hp Lim An Ao End (proj1 Fits)(proj2 Fits) Pos LZ NZ Free Sub Par Strict M T Bit V N P Run) as(ns1 & od1 & J).
pose proof(proj1 J) as(_ & _ & _ & _ & [_ NP] & [_ OP] & _).
rewrite NPtr in NP;injection NP as <-;rewrite OPtr in OP;injection OP as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import Q5H QXJ Qjx Q0Y QrN Qac QNA QGG QSg QVP.
Import Qact Q4F QCq Q2m Qjo QUn.
Import QwK Qac3.
Import Qcji QjO QbPT Qe9.
Import QaTu QPA.

Theorem searched_resident_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index) as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,linked_ready fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(resident_linked_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(linked_journal_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Import Q5H QXJ Qjx Q0Y QrN QNA QGG QSg QVP.
Import QCq Qjo QB4 QFn Qac Q8B.
Import Q6L QIS QkN QpI Qdt QVG.
Import QUn.

Import QjO Q8W Qac3 QwK Qe9.
Import QaYS QaTu Qb2A QPA.

Theorem resident_linked_comparison {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];split.
2:{ change(linked_journal_table(state_frame t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
apply(update_existing_linked pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,has_word;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_resident_journal pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem resident_linked_set {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
linked_ready s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->resident_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & [Routed Link] & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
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
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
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
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(growing_linked_result last tab heap keys nodes order size stride cap pos next).
apply(resident_linked_comparison st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(linked_journal_table(state_frame st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qba1.

Module QaYT.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QaG QjW Qh9 QPA QavM Qab0 QhP Qat3 QbpE QfT Qgr QY QaD Qat Qaj QZ QbE Qax4 Qbet QiW QdA Qdt Q1B.
Open Scope N_scope.

Definition journal_reads tab nodes order cap (a:word 64) :=
(exists off,off<64 /\ a=(tab+n2w off)%w) \/
(exists (i:word 64) off,w2n i<=cap /\ off<32 /\ a=node_field_word nodes i (n2w off)) \/
(exists i,w2n i<=cap /\ a=order_slot order i).

Theorem linked_table_local {F} (s:state 64 F) m tab nodes order root bytes current cap live tag :
linked_journal_table s tab nodes order root bytes current cap live tag ->
(forall a,journal_reads tab nodes order cap a -> m a=memory s a) ->
linked_journal_table (set_memory m s) tab nodes order root bytes current cap live tag.
Proof.
intros (Table & Parents & Entries) Same.
destruct Table as(Ranges & Size & Bytes & Count & Nodes & Order & Root & Tree & Slots).
pose proof Tree as(Ord & RootLive & Bound & _).
assert(Header:forall off x,off<64 ->leaf_table_slot s tab off x ->
leaf_table_slot(set_memory m s)tab off x).
{ intros off x Fit (Dom & Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->
m(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->lookup_word m nodes i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(order_slot order j)=memory s(order_slot order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+ apply(rollback_tree_transfer s (set_memory m s) nodes nodes root (bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+ intros j J;destruct(Slots j J) as(i & Read & L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+ change(journal_parent_links m nodes root (bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
* exact NZ.
* rewrite(Field root 0 RootLive eq_refl);exact Top.
* intros i off L Int Lane.
assert(Fit:off<32) by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
* intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
* intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+ change(indexed_order_entries m nodes order current live tag (bytes*n2w 8)%w).
intros j J;destruct(Entries j J) as(i & Cell & L & Tag & Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End QaYT.

Module QbQw.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qa5e.
Import Qbr4 Qhm QbmV Qbr2.


Import Q93 QaBn QbcE Qbei QaiE.
Import QFP Qa82 Qauh QaoX QbE.
Import Qar3.
Import Qar4 Qbej.
Fixpoint framed_rollback_run(passes depth:nat)(m:repair_memory) tab (saved:word 64) (owned:word 64->bool):bool:=
if w2n(load_table m tab 24)<=?w2n saved then true else
match passes with O=>false |S rest=>check_table_leaves depth m tab(fun leaf=>
List.forallb owned(deletion_slots m tab leaf) && framed_rollback_run rest depth(selected_delete m tab leaf)tab saved owned) end.
Lemma truncate_never_breaks {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(falls_through_sound truncate_body eq_refl _ _ _ Run). Qed.
Lemma selected_rollback_edge {F}(s u finish:state 64 F) tab r:
mapped s ->has_word s(strlit "t")tab ->enters_loop truncate_guard s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(truncate_loop,s)=(r,finish) ->r<>Some TimeOut ->
exists (findst z:state 64 F) leaf,locals u=locals s /\memory findst=memory s /\has_word findst(strlit "t")tab /\leaf<>n2w 0 /\
evaluate(function_body guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\
memory u=selected_delete(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(actual_reached_deletion truncate_body (dec_clock s) (dec_clock s) u (reached_root _ _) (proj1 M) Body) as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1))) as[E|E];[exact E|exfalso];specialize(Fail E).
apply(terminating_while_changes_state truncate_guard truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal (@memory 64 F) Fr) as Me;change(memory entry=memory s) in Me.
pose proof(f_equal (@code 64 F) Fr) as Ce;change(code entry=code s) in Ce.
destruct(selected_lookup_memory entry last tab (eq_trans Ce(proj1 M))(Arg tab T) Del) as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal (@memory 64 F) Ff:memory findst=memory entry) as Mf.
pose proof(f_equal (@memory 64 F) End) as Out;change(memory u=memory last) in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem framed_truncate_loop {F} passes depth(s t:state 64 F)tab saved owned:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(truncate_loop,s)=(None,t) ->
forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While truncate_guard truncate_body,s)=(None,t)) in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
destruct(eval s truncate_guard) as[[[v]| | ]|] eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0))) eqn:Take in Run;try solve[injection Run as <-;reflexivity];
assert(NZ:v<>n2w 0) by(intro D;subst;discriminate Take);cbn [framed_rollback_run] in Check;rewrite(enabled_count _ _ _ _ T N G NZ) in Check;try discriminate Check.
destruct(clock s=?0) eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s)) as[[exit|]u] eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(truncate_never_breaks _ _ Body)|exact(truncate_never_continues _ _ Body)]. }
assert(On:enters_loop truncate_guard s=true) by(unfold enters_loop;rewrite G;cbn [ValWord];rewrite Take,C;reflexivity).
destruct(selected_rollback_edge s u t tab None Map T On Body Loop ltac:(discriminate)) as(st & z & leaf & Loc & Mem & Tb & Nonzero & Lookup & Image).
rewrite <-Mem in Check;destruct(checked_table_lookup _ _ _ _ depth _ Tb Check Lookup) as(i & E & Paid);injection E as <-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite <-Image in Next.
transitivity(memory u cell).
- apply(IH u (mapped_preserved _ _ _ _ Body Map));[unfold has_word;rewrite Loc;exact T|unfold has_word;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply deletion_slots_frame;intro In;apply List.forallb_forall with(x:=cell) in Slots;congruence || exact In.
Qed.
End QbQw.

Module QbWa.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qa5e.
Import Qbr4 Qhm QbmV Qbr2.


Import Q93 QaBn QbcE Qbei QaiE.
Import QFP Qa82 Qauh QaoX QbE.
Import Qar3.
Import Qar4 Qbej.
Import Q1B QbQw Qa7N Qana Qau.
Lemma check_lookup_weaken depth mem nodes bits (P Q:word 64->bool):
(forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->
check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn [check_lookup_tree] in *;destruct(bool_decide(i=n2w 0));try reflexivity;
destruct(bool_decide(lookup_word mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma framed_run_bound passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->
check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn [framed_rollback_run] in Good;cbn [check_rollback_run];
destruct(w2n(load_table m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold check_table_leaves in *;eapply check_lookup_weaken;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma while_no_local_return {F} g p (s t:state 64 F) value:
falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s)) as[[r|]u] eqn:B.
- destruct r;try discriminate E;pose proof(falls_through_sound p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as K;cbn [clock dec_clock set_clock] in K;exact(IH(clock u) ltac:(lia) u eq_refl E).
Qed.
Theorem framed_rollback_function {F} (s t:state 64 F) tab saved passes depth owned ret k:
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->
evaluate(function_body guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_truncate)s=Some k ->
k<=rollback_function_quote passes /\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(replayed_rollback_function s t tab saved depth _ k passes M T N (framed_run_bound _ _ _ _ _ _ Check) Run ltac:(discriminate) Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & fin & _ & Tail & ->).
set(entry:=set_var(strlit "stride")v s) in *.
destruct(seq_return_after truncate_loop (panLang.Return(panLang.Const(n2w 0))) entry fin ret
(fun a b w=>while_no_local_return truncate_guard truncate_body a b w eq_refl) Tail) as(u & Loop & End).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
exact(framed_truncate_loop passes depth entry u tab saved owned M (bind_other s (strlit "stride") v (strlit "t") tab ltac:(discriminate) T)
(bind_other s (strlit "stride") v (strlit "n") saved ltac:(discriminate) N) Check Loop).
Qed.
End QbWa.

Module Qcke.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb QbC1.
Theorem removed_journal_root {F}(s:state 64 F)tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->
load_table(selected_delete(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_ & Live & Idx & Leaves) & Slots).
set(m:=memory s).
assert(N:load_table m tab 40=nodes) by(unfold m,load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(O:load_table m tab 48=order) by(unfold m,load_table,gas_cell in *;rewrite Ord;reflexivity).
assert(C:load_table m tab 24=current) by(unfold m,load_table,gas_cell in *;rewrite Count;reflexivity).
assert(H:load_table m tab 56=root) by(unfold m,load_table,gas_cell in *;rewrite Root;reflexivity).
destruct(Slots _ (positive_word_predecessor current Pos)) as(i & Entry & LI).
assert(New:load_table(prepared_delete m tab root)tab 56=root).
{ transitivity(load_table m tab 56);[|exact H];apply(prepared_root_word _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(load_table(after_delete_links(prepared_delete m tab root)tab(load_table m tab 40)root)tab 56=n2w 0).
rewrite N;unfold after_delete_links;rewrite New;destruct(bool_decide(root=root)) eqn:E.
- exact(freed_root _ tab nodes root cap (range_nodes_separated _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true) by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End Qcke.

Module QYi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qfv QcE QbQw Qbej QbWa QkN QbE Qaj QhP QaoX QaG QPA Qcke QaEM QQm Qat3 Qar3 Q1B Qh9 Qax4 QaU QaI Qat QT QN QuP QbA Qau Qba Qbm1 QmE QY.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_region {F} tab bytes nodes order cap (m:word_heap) :=
load_table m tab 56=n2w 0 \/
exists (s:state 64 F) root current live tag, memory s=m /\
linked_journal_table s tab nodes order root bytes current cap live tag.
End QYi.

Module Qbzh.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QJ QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QbQv.
Import Qagz Qckd Qcwn Qcwo.
Import QPA Qcke Qat3 QawU.
Definition journal_memory {F} tab bytes (m:repair_memory):Prop:=
load_table m tab 56=n2w 0 \/ exists (s:state 64 F) nodes order root current cap live tag,
memory s=m /\ linked_journal_table s tab nodes order root bytes current cap live tag.
Lemma empty_covered depth m nodes bits accept:
covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn [covered_lookup_leaves];exact I. Qed.
Theorem linked_journal_pass_bound {F} tab bytes saved m:
@journal_memory F tab bytes m ->
exists n,rollback_pass_bound (N.to_nat(w2n(load_table m tab 24)-w2n saved))
(N.to_nat(w2n(bytes*n2w 8)%w)) m tab saved=Some n /\
N.of_nat n<=w2n(load_table m tab 24)-w2n saved.
Proof.
intro Initial;eapply(symbolic_rollback_bound _ tab saved (@journal_memory F tab bytes));[|exact Initial|lia].
intros u [Empty|(s & nodes & order & root & current & cap & live & tag & <- & Linked)] Need.
- rewrite Empty;apply empty_covered.
- pose proof Linked as(T & Parents & Entries);pose proof T as(_ & _ & [_ Bytes] & [_ Count] & [_ Nodes] & _ & [_ Root] & (Order & L & _) & _).
assert(B:load_table(memory s)tab 0=bytes) by(unfold load_table,gas_cell in *;rewrite Bytes;reflexivity).
assert(C:load_table(memory s)tab 24=current) by(unfold load_table,gas_cell in *;rewrite Count;reflexivity).
assert(N:load_table(memory s)tab 40=nodes) by(unfold load_table,gas_cell in *;rewrite Nodes;reflexivity).
assert(R:load_table(memory s)tab 56=root) by(unfold load_table,gas_cell in *;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current) by lia.
eapply(ordered_lookup_covered s nodes (bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+ destruct(classical_dec(i=root)) as[Eq|D].
* left;subst i;exact(removed_journal_root s tab nodes order root bytes current cap live tag T Tag Pos).
* right;set(after:=selected_delete(memory s)tab i);exists(set_memory after s),nodes,order,(load_table after tab 56),(current-n2w 1)%w,cap,(bypass_live live(lookup_word(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(delete_linked_nonroot s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+ rewrite(indexed_selected_count s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(positive_word_predecessor current Pos).
Qed.
End Qbzh.

Module QbGY.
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
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import QkN Qgz QY QaC Qcu.
Import asm.
Import QGC QoY QaI QhC.
Import QG0 Qgr.
Import QdA.
Import Qba.
Import QID.
Import QDM QQ QcE QbA QaF QaN QfP.
Import QuP QHn.
Import Qalx.
Import Qiw QaiE Q93 Qci Qlb.
Import Qape QFP Qapp QhP.
Import Qam9.
Import QapH.
Import QapV QasQ Qaqb Qar2 QaD Qdt Qkw QapG QaM.
Import Qas9 QbE.
Import Qatp.
Import QaoX.
Import Qana.
Import Qats Q1B.
Import Qato Qrs.
Import QiW Qad Qavu.
Import QH3 Qh9 QfT QZ.
Import Qawb Qar4 QaG.
Import QQm.
Import Qauh Qar3.
Import Qax4 QbpE QbvR QbvS Qbet.
Import QavM Qab0.
Import QbGX QbC1 Qbzg.
Import QbQv.
Import Qagz Qckd Qcwn Qcwo.
Import QPA Qcke Qat3 QawU.
Import Qbzh Qa7N Q1Y Qaa QJ.
Lemma empty_pass_estimate depth m tab saved:
load_table m tab 56=n2w 0 ->
exists n,rollback_pass_bound 1 depth m tab saved=Some n /\(n<=1)%nat.
Proof.
intro Empty;cbn [rollback_pass_bound];destruct(w2n(load_table m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End QbGY.

Module QvN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbm1 Qa1 Qfv QYi QaYT Qbzh QbGY QQm QbE QaG.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition journal_assertion (F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=journal_reads tab nodes order cap; holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same [Empty|(s & root & count & live & tag & <- & T)].
- left;unfold load_table in *;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(linked_table_local s other tab nodes order root bytes count cap live tag T Same).
Defined.
End QvN.

Module Qckf.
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

Import Qab Qa89.
Import QdA QvN QaYT QaG QYi QiW QbE QeY QaTu QaYS.

Definition start_storage_warming:=match after_addresses with Seq _ (DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
End Qckf.

Module QcN8.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ QsC Qkv.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import QT QU QN Qat QaF QaN Qq8 Qkb QgE QQ QdD Qm4 Qfv QY Qaj.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qad QfS Qae QaC QaI QaU Qau QaB Qfo Qkw Qa8 Qba QaZ Qaq QcS Qhl Qa9.
Import Qjp QgX QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QqY QdA Qdt.
Import QaD.
Import QlF QsI.
Import QcF QCy QF3.
Import Qa1 Qgz.
Import Q1i QfT QbyN.
Import Q3e Qrs.
Import Qoi.
Lemma marked_parent_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret value:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
memory s(node_field_word nodes idx(n2w 0))=value -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 0) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 0));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem leaf_copy_parent {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (panLang.Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(stored_scalar u z _ _ _ _ (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8) as(_ & _ & Keep).
rewrite Keep by (apply node_offsets_diff;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(stored_word one u _ (panLang.Const(n2w 0)) _ _ (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0))). }
destruct(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16) as(_ & _ & Other).
change(memory fin(node_field_word nodes idx(n2w 0))=Word(n2w 0)).
eapply(marked_parent_survives endst fin tab nodes idx bytes pos order cap ret (Word(n2w 0)) Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem constructed_leaf_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact (leaf_copy_parent u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.

Import QsT Q0A.
Theorem in_capacity_leaf_parent {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
node_link t nodes next 0 (n2w 0).
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:leaf_array_layout pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as (R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
pose proof(constructed_leaf_parent pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
exact Result.
Qed.
End QcN8.

Module Qckg.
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
Import Qad QfS QZ Qae QaC QaI QaU Qau Qaj QaB QN QT Qfo Qkw Qa8 Qba QaZ Qaq Qhl Qa9.
Import Qjp QgX Qkb QcV Qi6.
Import Qhj.
Import QjT QpD.
Import QdA Qdt.
Import QaD QqY.
Import QlF QsI.
Import QcF.
Import QGM.
Import QCy QpI QcS Qcg QkN Qac.

Import Qrs QsT Qpd QcN8 QbVI QPA Q1B QavM Qab0 QhP.
Lemma publish_parent {F} (s t:state 64 F) tab nodes order cap idx ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> has_word s(strlit "t")tab -> has_word s(strlit "nl")idx ->
node_link s nodes idx 0 (n2w 0) -> evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->node_link t nodes idx 0 (n2w 0).
Proof.
intros (Lo & NR & OR) Ix T I Parent Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate].
change(node_link u nodes idx 0 (n2w 0));unfold node_link;rewrite Other;[exact Parent|].
intro Eq;apply(header_outside_nodes tab nodes cap idx (n2w 0) 56);[unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma first_insert_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
pose proof(in_capacity_leaf_parent entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
exact(publish_parent pre u tab nodes order cap idx ret (proj1 Layout) Ix (bind_other s (strlit "nl") (ValWord idx) (strlit "t") tab ltac:(discriminate) T) (bind_same _ _ _) Parent Tail).
Qed.
Theorem empty_table_set_parent {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> node_link t nodes idx 0 (n2w 0).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
exact(first_insert_parent st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R).
Qed.

Theorem singleton_linked {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap -> ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
node_link s nodes (n2w 1) 0 (n2w 0) ->
linked_journal_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+ intros i ->;discriminate.
+ unfold lookup_word,node_link in *;rewrite Parent;reflexivity.
+ intros i off L D;contradiction.
+ intros i L D;contradiction.
+ intros i L D;contradiction.
- destruct Ready as(_ & _ & _ & _ & Entry & Back).
intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
rewrite <-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold lookup_word,node_link in *;rewrite Back;reflexivity]].
Qed.
End Qckg.

Module Qcwr.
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

Import Qab Qa89.
Import QdA QvN QaYT QaG QYi QiW QbE QeY QaTu QaYS.

Import QbVI Qckf Qckg QbVJ Qb1Z.
Definition storage_iteration:=match start_storage_warming with Seq _ (Seq (While _ p) _)=>p|_=>panLang.Skip end.
Definition storage_key:=match storage_iteration with Seq(Call _ _ [_;k;_]) _=>k|_=>Const(n2w 0) end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";storage_key;Const(n2w 1)].



Definition storage_rows {F}(s:state 64 F) tab cap keys nodes order pos next:=
linked_ready s tab keys nodes order 52 56 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,storage_rows s tab cap keys nodes order pos next.

Local Opaque storage_key.
End Qcwr.

Module Qcws.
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
Import QuY QaP.
Import QYN QhO QjE.

Import Qab Qa89.
Import QdA QvN QaYT QaG QYi QiW QbE QeY QaTu QaYS.

Import Qa1 Qckf Qcwr Qgr.
Definition storage_table_state {F}(s:state 64 F) tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\root_known_empty s tab /\backed_arrays s keys nodes order 16) \/storage_layout s tab.
End Qcws.

Module Qbnb.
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
Import QuY QaP.
Import QYN QhO QjE.

Import Qab Qa89.
Import QdA QvN QaYT QaG QYi QiW QbE QeY QaTu QaYS.

Import Qckf Qcwr Qgr.
Import Qcws.
Definition storage_guard:=Cmp Less(Var Local warm_index)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard storage_iteration.
Definition after_storage_warming:=match start_storage_warming with Seq _ (Seq _ b)=>b|_=>panLang.Skip end.
End Qbnb.

Module Qddm.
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

Import Qab Qa89.
Import QdA QvN QaYT QaG QYi QiW QbE QeY QaTu QaYS.

Import Qbnb Qckf Qcws Qcwr Q7l QHT.
Definition prefix_snapshot (hp:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End Qddm.

Module Qwt.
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
Import QuY QaYS QjE.
Import Qa89 Qa9a QaTu Qba1 Qjz QbI QeE QjO.
Import QaYT QaG QvN QYi QiW.
Import Qab QvM Qa1.
Import QbE Qddm QcV Qcws.
Definition destination_tables {F}(s:state 64 F) (aa ak hp:word 64):=
exists ks ns ord cap pos next sn so sc,
linked_access_table s aa cap ks ns ord pos next /\w2n ord+(cap+1)*8<=w2n ak /\
array_ranges ak sn so sc /\w2n so+(sc+1)*8<=w2n hp /\holds(journal_assertion F ak(n2w 52)sn so sc)(memory s).
End Qwt.

Module Qi7.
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

Import Qc6 QQM Qk3 QQ Qkk QJC QzT.
Import Qca Qhe Qd7 QbM.
Import QQN QbW Qat QaB.
Import Qaqs Q5b.
Import QdR Qad QcN5 QcN6 Qcwm QvR Qah QbE Qwt.
Definition opening_calls (name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";
strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")opening_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")opening_calls(function_body guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem opening_heap_frame {F}(s t:state 64 F)parent kind msg hp fp sp ret:
mapped s ->empty_word s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
w2n(load_table(memory s)msg 120)+63<dimword 64 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
heap_ptr_at t hp /\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:guest_arenas s)by(exists hp,fp,sp;auto).
pose proof(run_keeps_key _ _ opening_heap_table (function_body guestFn_frame_open,s) (proj1 Map) opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp & Fp & Sp);destruct Order as(_ & Limit & InitialFloor & Ord & _).
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child /\scratchStart<=w2n child /\handler_frame_cells child).
{
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct (frame_new_publishes_message entry u msg val Map eq_refl New) as (child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:guest_arenas v) by exact(frame_new_keeps_arenas entry u _ Map Arenas New Logic.I).
destruct(frame_open_tail_record_floor v z child parent kind msg ret Cv Av Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(continuation_record_writes v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New))as(ptr2 & Cur2 & Gap & Written);try exact Ch;try exact Tail;try solve[unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
rewrite Cur in Cur2;injection Cur2 as <-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(frame_new_preserves_heap entry u msg fp sp (load_table(memory s)msg 120)(load_table(memory s)msg 40)(load_table(memory s)msg 48) (ValWord child) Map Arenas Empty eq_refl Fp Sp Ord Sep Room
(load_cell_word s msg 120)
Fit (load_cell_word s msg 40)
(load_cell_word s msg 48) New a Below).
}
exact(conj Ht Post).
Qed.
End Qi7.

Module Qk0.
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
Import QG QT QN QJ Qaf Qab QQ Qak Qav QbS QeW Qvi QVj Qrw Qai QbJ Qay Qio Qwo Qdd QeO QSN Qjl QbM QY Qbm Qcz QyM QU QZ QaR Qbp QkT Qex.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qaq Qhe.
Import Qet QbE Qi7 QdR.
Definition empty_message {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart /\w2n te+200<=w2n msg /\
gas_cell s msg 8=panSem.Word te /\gas_cell s te 152=panSem.Word(n2w 0).
Theorem opened_root_heap_words input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg,has_word x(strlit "msg")msg ->w2n msg+176<=scratchStart ->
gas_cell t child 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
set(en:=set_locals ls(dec_clock x)) in *.
assert(Visit:reached QG.entry_call start frame_open_body en).
{ eapply reached_child;[exact Site|unfold root_open;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(opening_uses_clock en t _ Run)as Strict.
pose proof(opening_entry_arenas start en (lower+1) M B U P Visit ltac:(lia))as Arena.
assert(Binds:has_word en(strlit "kind")(n2w 0) /\exists msg,has_word x(strlit "msg")msg /\has_word en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn [extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(path_code _ _ C _ _ Site),open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one v (eq_sym Shape))as[other ->].
unfold en,has_word;cbn [set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold has_word in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "evm_empty") D Visit ltac:(cbn;auto))as Empty.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "cur_cont") D Visit ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body en (strlit "ev") D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(load_cell_word en msg 120)as L.
pose proof(returned_frame_open_length en t parent msg fp sp len _ Me Ev Msg Fp Sp Order (or_introl Gap) Room L Run)as Fit.
destruct(frame_open_disjoint_memory en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap) Room L Fit (load_cell_word en msg 40)(load_cell_word en msg 48) Run)as(ch & _ & Ret & _ & _ & Field & _).
injection Ret as <-.
destruct(opening_heap_frame en t parent(n2w 0)msg hp fp sp _ Me Empty (conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap) Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exact(conj Field Keep).
Qed.
Theorem opened_system_environment_heap input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named (Sized & OrderEnv & Link & Zero).
destruct(opened_root_heap_words input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field & Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Link|rewrite frame_slot_offset by(pose proof(w2n_lt msg);unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem opened_system_environment input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start root_open x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls rt ->
evaluate(frame_open_body,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,has_word x(strlit "msg")msg ->empty_message x msg te ->
gas_cell t child 112=panSem.Word msg /\empty_message t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(opened_system_environment_heap input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field & Env & _);auto.
Qed.
End Qk0.

Module QIE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaj QaC QaI QaB QbQ QaU QfP Qci QgX Qa8 QY.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qat Qau Qa5 Qcy.
Import Qkr Qio.
Import Qgg QTh QnO QaM.
Import QTp Qao Qag Qce.
Import Qbi QuQ Qeo Qaa QaL QQ QaR QJ Qeu.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import QwP QbM Qcu.
Import Qbp Qaq.
Import Qcz QyM QcN QhW Qaf Qet Qdd Qaa Qak Qai QbJ QaR QeW Qio QeO Qac.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qk0 Qpb Qqp QkT Qa0 QcI QY.


Lemma process_message_open_prefix {F}(s b:state 64 F)msg:
caller_path(child_binding(strlit "frame_open"))root_open b process_body s ->has_word s(strlit "msg")msg ->
has_word b(strlit "msg")msg /\memory b=memory s.
Proof.
intros Path Msg;pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps.
change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail]
(Seq depth_guard_command guarded_open)s root_open b)in Steps.
destruct Steps as(x & u & [= <-] & Guard & x1 & v & [= <-] & Skip & x2 & w & [= <-] & Parent & x3 & z & [= <-] & Cont & _ & <-).
inversion Guard;subst;match goal with E:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in E;subst end.
unfold guarded_open in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold parent_bind in Parent;inversion Parent;subst;unfold parent_cont_bind in Cont;inversion Cont;subst.
split;[unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End QIE.

Module QFG.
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
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Import Qad Qahy QajX QsL QbS Qav Qak.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Theorem system_message_authorization input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->
exists te,sourceBase<=w2n te /\w2n te+200<=w2n msg /\w2n msg+176<=scratchStart /\
gas_cell last msg 8=panSem.Word te /\gas_cell last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(reached_system_first_read_target start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
assert(Last:has_word last(strlit "target")ptr).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (path_code _ _ C _ _ Root) Route);exact Target. }
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & Low & Top & Al & Zero & Next & Gap).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(new_message_heap_prefix st _ _ (proj1 Map) B)as(base & Old & Ret & Keep);
change(heap_ptr_at en base)in Old;unfold heap_ptr_at in Old,Next;rewrite Next in Old;injection Old as <-;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & Eqm & Region);rewrite Ret in Eqm;injection Eqm as <-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")(heap_next te(n2w 200))) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=heap_next te(n2w 200))in *.
assert(Tb:has_word entry(strlit "te")te)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp & fp & sp & Ptr & Order' & Bound);destruct Order' as(_ & Hi & _);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite frame_slot_offset by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:environment_fact te slot (panSem.Word(n2w 0)) false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(installed_environment_fields te slot (panSem.Word(n2w 0)) entry last m Fact Rest)as(_ & Ml & _ & _ & Field & _ & Clean).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exists te;auto 6.
Qed.
End QFG.

Module Qtt.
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
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.
Import Q7F.
Import Qpq.
Import QC9 QZf.
Import QmU QhQ QaK.
Import QJD Qdb QaMp.
Definition delegation_site (p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition auth_guard:=Cmp NotEqual (header_load(strlit "te")152)(Const(n2w 0)).
Definition auth_work:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If auth_guard auth_work Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(excluded_entry delegation_site nested_prepare)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma zero_authorization_test {F}(s:state 64 F) te w:
has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
eval s auth_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold auth_guard in Test;cbn [eval]in Test.
destruct(eval s(header_load(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(local_field_pointer s _ _ val R)as(p & P & Read);unfold has_word in P,Te;rewrite Te in P;injection P as <-.
rewrite V in Read;injection Read as <-;now injection Test.
Qed.
Lemma zero_authorization_excludes {F}(s t:state 64 F)te site:
code s=guest_table ->has_word s(strlit "te")te ->gas_cell s te 152=panSem.Word(n2w 0) ->
reached depth_authorizations s site t ->delegation_site site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ auth_guard=Some(ValWord ?w) |- _=>rewrite(zero_authorization_test _ te w Te V H)in Tail end.
exact(excluded_reach _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition dispatch_after_authorizations:=match after_message_read with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:after_message_read=Dec(strlit "te") One (header_load(strlit "msg")8)
(Seq depth_authorizations dispatch_after_authorizations).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site delegation_site nested_prepare dispatch_after_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma empty_depth_no_delegation {F}(en t:state 64 F) ev msg te site:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site t ->delegation_site site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(reach_first _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[reflexivity|];inversion Edge;subst.
- exact(excluded_reach _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[reflexivity|];unfold depth_message_decl in E;inversion E;subst.
match goal with H:eval en _=Some _ |- _=>rewrite(frame_slot_read en ev 112 msg Ev De Msg)in H;injection H as <- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(Bind:has_word ms(strlit "msg")msg)by(unfold ms,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(header_load(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold header_load in H;cbn[eval]in H;rewrite(increment_eval ms _ _ (n2w 8) Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(gas_cell en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(reach_first _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _ |- _=>pose proof(Read _ H)as -> end.
destruct(reach_first _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[reflexivity|];inversion Step';subst.
+ refine(zero_authorization_excludes (set_var(strlit "te")(ValWord te)ms) t te site C _ Zero Rest);unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ refine(excluded_reach _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C) end.
Qed.
End Qtt.

Module QUW.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Local Opaque guestAst.
Theorem system_packet_before_incorporation input ctxt s0 k before out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
opened_tail_preserves_marks start lower ->
reached QG.entry_call start system_incorporate_then_mark before ->has_word before(strlit "out")out ->lower<=clock before ->
returned_packet before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
destruct(system_incorporation_message start before out C Parent Out)as(call & en & ret & msg & Site & Msg & Enter & In & Run & Frame & Mem & T & Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(system_message_target start call msg (lower+1) M B Site U P ltac:(lia) Msg)as(ptr & Low & Region & Value).
assert(R:allocated_region en msg /\ gas_cell en msg 24=panSem.Word ptr).
{ change(allocated_region(state_frame en)msg /\gas_cell(state_frame en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R & V).
assert(Packet:returned_packet ret out).
{ refine(ordinary_target_packet en ret msg ptr out (path_code _ _ C _ _ Enter) In R V Low Run _).
intros x mid frame At Call Cut;pose proof(reached_trans _ _ _ _ _ _ Enter At)as Root.
destruct(wrapper_frame_record start x mid process_body frame lower M B U P (or_introl eq_refl) Root Call ltac:(lia))as(Floor & Fit & _).
destruct(opened_process_returns_marks input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp & fp & X & Y & Bound & Al & Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp & fp & H & Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End QUW.

Module QXk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qet QhJ Qpb Qdd Qac QY QaG QN QT QJ Qaf QeX QkN Qar4 QbmV Qag Qd2 QgK Qar3 QaW QU Qao.
Open Scope N_scope.


Definition restore_body:=function_body guestFn_state_restore.






Local Opaque evaluate guest_table restore_body.
End QXk.

Module Qpo.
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
Import Qlc Qh5 QcI Qgg Qeo.
Local Opaque route_site evaluate guestAst guest_table.
Import Qqp.
Lemma output_prefix_heap {F}(s t:state 64 F)q hp fp sp:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->follows_route out_path route_body s q t ->
let next:=heap_next hp(n2w 96) in arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp+96<=w2n next /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite route_prefix_shape in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold obtain_output in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(alloc_array_call _ _ _ _ (dec_clock s) _ hp fp sp _ C P O L Body) as(-> & Room & New & Order & Mem) end.
change(w2n hp+96<=w2n(heap_next hp(n2w 96))) in Room.
unfold after_output in Clear;inversion Clear;subst.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7) C).
lazymatch goal with E:evaluate(output_clear,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp)) by(unfold loc;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(dynamic_clear_range st u (loc "out")(Const(n2w 96)) hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp(n2w 96)));lia) E) as (Loc & Glob & Clean) end.
unfold frame_local in Decl;inversion Decl;subst;split;[unfold arena_pointers;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End Qpo.

Module QOO.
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
Import Qlc Qdk Qh0 Qdf.
Import QaI Qh5 QcI QaC QcD QdY Qk7 Qja QeY.
Import QoU.
Import QaO Qn9 Qve Qm1 Qm0 Qnv Qhp Qbq Qrw Qai QbJ Qr0 Qaa Qab QbH.
Import Qad Qahy QajX QsL QbS Qav Qak.
Import SourceSemantics.
Local Opaque guestAst guest_table evaluate.
Import Qcvo QcMG Qfb Qcvp.
Import QX6 Qeg.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context (slot:N)(slot_range:56<=slot<=80).
Definition value_fact (early:bool)(s:state 64 F):=mapped s /\has_word s(strlit "m")msg /\allocated_region s msg /\
gas_cell s msg slot=gas_cell entry msg slot /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition value_phase early ds p:=forall s last,value_fact early s ->follows_route ds p s system_route last ->gas_cell last msg slot=gas_cell entry msg slot.
Lemma value_store early off e ds b:
(early=true /\ off+8<=slot /\List.In e system_scalar_rhs \/slot<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->
value_phase early ds b ->value_phase early (seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last (Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(store_keeps_bindings _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply mapped_preserved;eassumption|split;[unfold has_word;now rewrite L|split;[eapply region_globals;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold gas_cell.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(bounded_store_effect _ _ s u None _ 8 (increment_eval s _ msg(n2w off) M)
ltac:(rewrite frame_slot_offset by lia;lia) ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia) Run)as(_ & Keep).
apply Keep;right;rewrite !frame_slot_offset by lia;lia.
+ apply(store_above s u _ _ (msg+n2w off)%w(w2n msg+off) Map (increment_eval _ _ _ _ M) ltac:(rewrite frame_slot_offset by lia;lia) Run);rewrite frame_slot_offset by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma value_table early key args b ds:key<>strlit "m" ->b<>function_body guestFn_htab_new ->
value_phase false ds b ->value_phase early (binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last (Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(new_table_effect _ _ _ _ _ _ _ (msg+n2w slot)%w L Map B)) as Frame;
pose proof(mapped_preserved _ _ _ _ B Map) as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia)) as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold gas_cell;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma value_skip early ds b:Skip<>b ->value_phase early ds b ->value_phase early (seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem constructed_value_footprint:scalar_inputs entry ->value_phase true system_field_steps system_fields.
Proof.
intro Width;repeat first [apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[system_scalar_rhs List.In];tauto]]]|discriminate|exact Width|]|
apply value_table;[discriminate|discriminate|]|apply value_skip;[discriminate|]].
intros s last (_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem system_value_after_fields {F}(entry last:state 64 F) slot (slot_range:56<=slot<=80) msg te target data len be sender c n:
mapped entry ->has_word entry(strlit "m")msg ->allocated_region entry msg ->
has_word entry(strlit "te")te ->has_word entry(strlit "target")target ->
has_word entry(strlit "data")data ->has_word entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry system_route last ->
gas_cell last msg slot=gas_cell entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(constructed_value_footprint entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold has_word in *;cbn[system_scalar_rhs List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
Lemma fresh_value_region {F}(s t:state 64 F) ret j:j<22 ->code s=guest_table ->guest_arenas s ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\allocated_region t m /\gas_cell t m (8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(constructed_region s t ret C Arena Run)as(m & -> & R).
destruct(new_message_heap_prefix s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(fresh_message_words s t hp _ C H ltac:(unfold ordered_arenas in Ord;tauto) Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem reached_system_value_word input ctxt s0 k last msg lower j:7<=j<=10 ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start system_route last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->gas_cell last msg (8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(reached_constructor_inputs _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(constructed_system_environment input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start Qn9.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,global_word s0 key ->global_word u key).
{ intros key H;apply(reached_global_word _ _ _ _ _ Ru);exact H. }
assert(Be:global_word u(strlit "be"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:global_word u(strlit "vm_system_address"))by(apply Glob;eapply(install_word _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_value_region st _ _ j ltac:(lia) (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
rewrite(system_value_after_fields entry last (8*j) ltac:(lia) m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QOO.

Module QO3.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Local Opaque guestAst.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK Qan QaK QUW Qcn Qag QXk QhQ Qlt Qbf Qex Qet Qd2 Qac QbS Qns Qfa.
Import QNf QX6.
Import QOg QaJ Qbw QaD Qad Qay QKs Qpo QZ.
Import alignment.
Import QOO QajG QcZ.
Definition system_dispatch_inputs {F}(s:state 64 F)msg :=
(exists ptr,sourceBase<=w2n ptr /\gas_cell s msg 24=panSem.Word ptr /\gas_cell s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->gas_cell s msg (8*j)=panSem.Word(n2w 0).
End QO3.

Module QAf.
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
Import Qox Qbm QgN QEU Qc6 Qab.
Import QFQ.
Import QPx QcD Q1Z Qjv Q3R QeR Qt5 Qbl Qce Q8Z QbC Qaq QaC QaI Qk9 Qd2 Qca.
Import QhI QHg Q2z Qid Qax Qbc QaM Qbq.
Import QZ QnJ Q5b.
Import asm.
Import panLang.
Import Qfa QP9 QLm.
Import Parameters.
Import QlB.
Import Quc Qns Qpl Qaa.
Import QCe QCf.
Import QI4 Qbv QqD Qs4 QbS QhR Qak Qav.
Import SourceSemantics Parameters.
Import Q7F.
Import Qpq.
Import QC9 QZf.
Import QmU QhQ QaK.
Import QJD Qdb QaMp.
Import Qtt.
Lemma empty_authorization_return {F}(en s t:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s auth_guard)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run auth_guard auth_work Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached depth_prepare en auth_work s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached depth_prepare en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(empty_depth_no_delegation en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Import Qac.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition preserves_frame_on_return p:=forall s t, reached depth_prepare en p s ->
evaluate(p,s)=(None,t) ->state_frame t=state_frame s.
Fixpoint frame_path(p:prog 64):Prop:=
if excludes_site dispatch_mark nested_prepare p then True else match p with
|Dec _ _ _ b=>frame_path b
|Seq a b=>frame_path a /\frame_path b /\
(excludes_site dispatch_mark nested_prepare b=false ->preserves_frame_on_return a)
|Call(Some(None,None)) f _=>nested_prepare f=true
|_=>False end.
Local Opaque guest_table evaluate.
Lemma frame_path_sound p:frame_path p ->forall s site t,code s=guest_table ->
reached depth_prepare en p s ->reached p s site t ->dispatch_mark site=true ->state_frame t=state_frame s.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn [frame_path] in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(reach_first _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(child_code _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check) as Off end.
pose proof(excluded_reach _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma frame_skip_prefix:preserves_frame_on_return Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma installed_frame_path:preserves_frame_on_return depth_authorizations ->frame_path depth_prepare.
Proof.
intro Auth;change (True /\ (True /\ (True /\ ((nested_prepare (strlit "prepare_dispatch")=true) /\ True /\ (true=false ->preserves_frame_on_return (Call (Some (None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->preserves_frame_on_return Skip)) /\ (false=false ->preserves_frame_on_return depth_authorizations)) /\ (false=false ->preserves_frame_on_return Skip)).
repeat split;intros;try discriminate;try exact Auth;apply frame_skip_prefix.
Qed.
End Paths.
Theorem empty_dispatch_caller_frame {F}(en st:state 64 F) ev msg te site args:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en site st ->calls_here site(strlit "prepare_dispatch")args ->
state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:dispatch_mark site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Auth:preserves_frame_on_return en depth_authorizations).
{ intros s t P E;rewrite(empty_authorization_return en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(frame_path_sound en depth_prepare (installed_frame_path en Auth) en site st C (reached_root _ _) At Mark).
Qed.
Import QbY QaV QaEL.
Definition dispatch_entry_mark(p:prog 64):=match p with
|Dec k One _ (Seq (If _ (DecCall _ _ f _ _) _) _)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition dispatch_named(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:origins_checked dispatch_entry_mark no_origin dispatch_named.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:dispatch_entry_mark dispatch_body=true.
Proof. reflexivity. Qed.
Theorem empty_dispatch_entry_frame {F}(en st:state 64 F) ev msg te:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
gas_cell en msg 8=panSem.Word te ->gas_cell en te 152=panSem.Word(n2w 0) ->
reached depth_prepare en dispatch_body st ->state_frame st=state_frame en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D & Parents).
destruct(reached_incoming _ _ _ D Parents depth_prepare en st dispatch_body C eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold dispatch_named in Name;apply bool_decide_spec in Name;subst f.
exact(empty_dispatch_caller_frame en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End QAf.

Module Q3T.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Local Opaque guestAst.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK Qan QaK QUW Qcn Qag QXk QhQ Qlt Qbf Qex Qet Qd2 Qac QbS Qns Qfa.
Import QNf QX6.
Import QOg QaJ Qbw QaD Qad Qay QKs Qpo QZ.
Import alignment.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import lemmas.
Import asm.
Import panLang.
Definition dispatch_value_load:exp 64:=panLang.Load (Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).


Lemma system_dispatch_creation_guard {F}(s:state 64 F)msg w:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s route_guard=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg ((ptr & Low & Cell & Recipient) & _) G.
change(eval s(Cmp Equal message_target_load(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & Read);unfold has_word in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma system_dispatch_value_load {F}(s:state 64 F)msg v:
has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->eval s dispatch_value_load=Some v ->v=zero256.
Proof.
intros Msg (_ & Values) Read;unfold dispatch_value_load in Read;cbn[eval]in Read;rewrite(increment_eval _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite <-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold gas_cell in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as <-.
Qed.
Theorem system_dispatch_value_test {F}(s t:state 64 F)msg pc ls sh vs ret:
code s=guest_table ->has_word s(strlit "msg")msg ->system_dispatch_inputs s msg ->
extra.OPT_MMAP(eval s)[dispatch_value_load]=Some vs ->lookup_code guest_table(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s dispatch_value_load)as[x|]eqn:E;try discriminate A.
rewrite(system_dispatch_value_load s msg x M V E)in A;injection A as <-;exact(iszero_call pc ls sh (dec_clock s) t ret C L Run).
Qed.
End Q3T.

Module QGO.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Local Opaque guestAst.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK Qan QaK QUW Qcn Qag QXk QhQ Qlt Qbf Qex Qet Qd2 Qac QbS Qns Qfa.
Import QNf QX6.
Import QOg QaJ Qbw QaD Qad Qay QKs Qpo QZ.
Import alignment.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import lemmas.
Import asm.
Import panLang.
Import Q3T QiO Qbp Qao Qbc Qax Qan Qc7.
Definition recipient_code_site := match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ r)))=>r|_=>Skip end.
Definition recipient_load:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition create_arm:=match dispatch_tail with Seq (If _ a _) _=>a|_=>Skip end.
Definition live_arm:=match dispatch_tail with Seq _ (Dec _ _ _ (DecCall _ _ _ _ (Seq (If _ a _) _)))=>a|_=>Skip end.
Definition live_guard:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:dispatch_tail=Seq(If route_guard create_arm Skip)
(Dec(strlit "recipient")One recipient_load(DecCall(strlit "vz")One(strlit "u256_is_zero")[dispatch_value_load]
(Seq(If live_guard live_arm Skip)recipient_code_site))).
Proof. reflexivity. Qed.
Local Opaque recipient_code_site live_arm create_arm route_guard dispatch_tail.
Local Lemma past_skipped_branch {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->calls_here q f args ->
reached (Seq(If g arm Skip)rest)s q u ->reached rest s q u /\
reached (Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & _)|(p & st & Edge & Tail)];[contradiction|].
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(b & t & Branch & Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(reach_first _ _ _ _ Sub)as[(<- & _)|(? & ? & Bad & _)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as <-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End QGO.

Module QFa.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbB Qbi Qaf QU Qai QbJ QjM QiO QS5 QY QaG Qf3 Qio QeP QHe Qga Qdj QTB QbZ.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import finite_map.
Import panLang.
Import Qh2 Qfd Qcs QcH Qie Qae QZ Qad QTS Qaa QcA.
Import SourceSemantics.
Import QhW Qwo QqZ Qkr QaR Qcz QuQ QeX Qac Qak Qav Qaq.
Import QU6 QmM QAr Qpb Qh5 Qdd QeO.
Local Opaque guestAst.
Import Qab Qdd Qqm.
Import QfA Qk0 QIE QFG Qtt Qbz Qca Qk9 QbK Qan QaK QUW Qcn Qag QXk QhQ Qlt Qbf Qex Qet Qd2 Qac QbS Qns Qfa.
Import QNf QX6.
Import QOg QaJ Qbw QaD Qad Qay QKs Qpo QZ.
Import alignment.
Import QOO.
Import QO3 QAf Qfa QAr QTz Qeu.
Import lemmas.
Import asm.
Import panLang.
Import Q3T QiO Qbp Qao Qbc Qax Qan Qc7.
Import QaU Qat QGO QlX Qhp.
Local Opaque guestAst guest_table evaluate.
Import QfB.
Import QaL QOZ Qac.
Definition code_resume_tail:=local_tail recipient_code_site.
Definition delegation_guard_tail:=match code_resume_tail with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition result_field i:=RField i (Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:code_resume_tail=Dec(strlit "code")One(result_field 0)(Dec(strlit "code_n")One(result_field 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[result_field 0;result_field 1]delegation_guard_tail)).
Proof. reflexivity. Qed.
Lemma returning_declaration_frame {F} name sh e p root(start s t:state 64 F)ret:
reached root start (Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,reached root start p (set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma delegation_test_frame {F} : @Qac.preserves_observation F _ (fun x=>x)(function_body guestFn_get_delegated_code_address).
Proof.
apply(read_only_observation (fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP guest_table(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@obs_decl F (strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (function_body guestFn_is_valid_delegation) One Fn _).
exact(@Qac.read_only_observation F _ (fun x=>x)(fun _=>false) no_observed_calls (function_body guestFn_is_valid_delegation) eq_refl).
Qed.
Theorem returning_delegation_guard {F} root(start s t:state 64 F)msg ret:
code s=guest_table ->reached root start code_resume_tail s ->has_word s(strlit "msg")msg ->
evaluate(code_resume_tail,s)=(Some(panSem.Return ret),t) ->
exists u z,reached root start delegation_guard_tail u /\has_word u(strlit "msg")msg /\state_frame u=state_frame s /\evaluate(delegation_guard_tail,u)=(Some(panSem.Return ret),z) /\state_frame t=state_frame z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(returning_declaration_frame _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP guest_table(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(delegation_test_frame callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End QFa.

Module Quy.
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
Definition journal_address (off:N):exp 64:=if off=?0 then Var Local(strlit "r") else increment(strlit "r")(n2w off).
Definition journal_store_list (fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e) q=>Seq(Store(journal_address off)e)q)tail fields.
Definition journal_fields:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition journal_record_cells (slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma journal_address_eval {F}(s:state 64 F) slot off:has_word s(strlit "r") slot ->
eval s(journal_address off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold journal_address;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(increment_eval _ _ _ _ W)]. Qed.
Lemma returning_journal_stores {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) -> w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (u:state 64 F) off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->
reached root start(journal_store_list fields tail)s ->evaluate(journal_store_list fields tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[journal_store_list fold_right]in Run,At.
destruct(returning_sequence (Store(journal_address off)e) _ s t ret eq_refl Run)as(u & Write & Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals u=locals s /\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH u (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write)) Tail)as(z & Next & Ev & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.
End Quy.
