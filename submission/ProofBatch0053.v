From Candidate Require Import ProofBatch0047 ProofBatch0042 ProofBatch0049 ProofBatch0004 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0038 ProofBatch0026 ProofBatch0034 ProofBatch0043 ProofBatch0046 ProofBatch0006 ProofBatch0015 ProofBatch0005 ProofBatch0037 ProofBatch0036 ProofBatch0013 ProofBatch0024 ProofBatch0023 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0022 ProofBatch0016 ProofBatch0019 ProofBatch0030 ProofBatch0012 ProofBatch0028 ProofBatch0044 ProofBatch0045 ProofBatch0007 ProofBatch0033 ProofBatch0051 ProofBatch0027 ProofBatch0008 ProofBatch0010 ProofBatch0017 ProofBatch0003 ProofBatch0031 ProofBatch0011 ProofBatch0025 ProofBatch0032 ProofBatch0041 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.

Module Qhv.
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
Import Qhf Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QbWG QbJb QbR Qas7 Qg9 QJF QcL Qai Qw7 QjC QnT Qjm.
Theorem Yjcx input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start YrY t /\reached YrY t(Yh guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\YaL t hp fp sp /\YbK hp fp sp /\Ycw t hdr.
Proof.
intros D start Sys Cut Prior Saved;destruct(YdAG input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yaq s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[exact(Yad _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtI,_)=(None,_),B:evaluate(YpV,_)=(None,_) |- _=>destruct(Ya5c _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab)end.
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa Tab)))))).
Qed.
End Qhv.

Module QaQY.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8.
Import QbI QY QaI.

Import QaB Qak Qah QyO Qgt.
Import Qsj.
Import Qcq.
Import QaO QdR.
Import Qco Qaq.
Record field_allocation:= { field_spec:record_table;field_start:word 64;field_limit:word 64 }.
Fixpoint allocated_fields {F}(s:state 64 F)base(lo hi:word 64)plan:Prop:=
match plan with
|[]=>w2n lo<=w2n hi
|f::more=>w2n lo<=w2n(field_start f) /\YzJ s base(field_start f)(field_limit f)(field_spec f) /\
w2n(field_limit f)<=w2n hi /\allocated_fields s base(field_limit f)hi more end.
End QaQY.

Module QaQl.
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
Import QaB Qbb QT Qat QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeeK:prog 64:=Seq(YbB7 "bal_key_buf"(panLang.Const(n2w 64)))
(Seq(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))).
Lemma YhQG {F}(s t:state 64 F)hp ret:
code s=Yi ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YeeK,s)=(Some(panSem.Return ret),t) ->
let stop:=Yaa hp(n2w 64)in Yo t stop /\w2n hp+64<=w2n stop<=w2n Yy /\
aligned 3 stop /\memory t=memory s /\FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord hp).
Proof.
intros C H Lim Run;unfold YeeK in Run;destruct(YaB(YbB7 "bal_key_buf" _)_ s t ret eq_refl Run)as(u & A & Tail).
destruct(YaB(Assign Global(strlit "bal_index")(panLang.Const(n2w 0)))_ u t ret eq_refl Tail)as(z & Assign & End).
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as <-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
unfold YbB7 in A;rewrite evaluate_eqn in A;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND]in A.
destruct(lookup_code(code s)(strlit "alloc")[ValWord(n2w 64)])as[[p[ls rt]]|]eqn:L;[|discriminate A].
destruct(clock s=?0)eqn:Zero;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[[r|]fin]eqn:Body;[destruct r|];try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YdK en fin(n2w 64)v C eq_refl Body)as(h & Hp & Room & Bound & -> & Mem & Gl).
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
assert(HP:Yo fin(Yaa hp(n2w 64)))by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
split;[change(FLOOKUP((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w 64))));rewrite !FLOOKUP_UPDATE;exact HP|].
split;[exact(conj(Room Lim)Bound)|split;[unfold Yaa;apply aligned_align|split;[exact Mem|]]].
change(FLOOKUP((globals fin |+ (strlit "bal_key_buf",ValWord hp)) |+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_key_buf")=Some(ValWord hp));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QaQl.

Module QaRJ.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QeQ Qco.


Import QaQY QaO QdR QaT QbI QkP Qaw.
Import QkA Qlm.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Definition YdxB name size half:prog 64:=
Call(Some(Some(Global,name),None))(strlit "htab_new")(YGh size half).
Lemma YiWt {F}(s t:state 64 F)name hp size stride half:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
name<>strlit "heap_ptr" ->YaSd size stride half=true ->
evaluate(YdxB name size half,s)=(None,t) ->
FLOOKUP(globals t)name=Some(ValWord hp) /\(exists stop,Yyf t hp stop size stride) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Low Lim Al Diff Ok Run.
unfold YdxB in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YGh extra.OPT_MMAP eval]in Run.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(builder_new_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 M),Decl in Run.
cbn[length map combine option.OPTION_BIND]in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Zero;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(_,?st)]=>set(en:=st)in Run end.
destruct(evaluate(builder_new_body,en))as[[r|]fin]eqn:Body;[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
injection Run as <-.
destruct(Y4k en fin hp size stride half v M H Low Lim Al Ok eq_refl eq_refl Body)as(-> & stop & Ptr & A & Bounds & Tab).
split;[cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|split].
- exists stop;split.
+ unfold Yo;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Ptr].
+ split;[exact A|split;[exact Bounds|]].
eapply Ydtt;[exact Tab|apply N.le_refl|reflexivity|intros;reflexivity].
- intros a B;exact(Ybfa en fin hp _ a M H Lim B Body).
Qed.
End QaRJ.

Module QeB.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QeQ Qco.


Import QaQY QaO QdR QaT QbI QkP Qaw.
Import QkA Qlm.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbb QaB QaX QhD.
Import QaQl QaRJ Qah Qgt.
Record builder_table:= {builder_name:mlstring;builder_size:N;builder_stride:N}.
Fixpoint builder_steps(rows:list builder_table):prog 64:=match rows with[]=>YeeK|r::rs=>
Seq(YdxB(builder_name r)(builder_size r)32)(builder_steps rs)end.
Definition Yvp:=[Build_builder_table(strlit "bal_accounts")20 24;Build_builder_table(strlit "bal_idx_accts")28 32;Build_builder_table(strlit "bal_idx_stor")60 64].


Fixpoint check_builder_rows(rows:list builder_table):bool:=match rows with[]=>true|r::rs=>
negb(bool_decide(builder_name r=strlit "heap_ptr")) &&YaSd(builder_size r)(builder_stride r)32 &&
forallb(entry_ok(builder_name r)YQr)(functions guestAst) &&
keeps_key(builder_name r)YQr(builder_steps rs) &&check_builder_rows rs end.
Example builder_rows_checked:check_builder_rows Yvp=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint initialized_builder_tables {F}(s:state 64 F)(lo buf:word 64)(rows:list builder_table):Prop:=
match rows with[]=>w2n lo<=w2n buf|r::rs=>exists stop,FLOOKUP(globals s)(builder_name r)=Some(ValWord lo) /\
w2n lo+88<=w2n stop /\YyJ s stop lo(builder_size r)(builder_stride r)YzC /\
initialized_builder_tables s stop buf rs end.
Theorem YhRp {F} rows(s t:state 64 F)hp ret:
check_builder_rows rows=true ->mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
evaluate(builder_steps rows,s)=(Some(panSem.Return ret),t) ->
exists buf stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n Yy /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables t hp buf rows /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
revert s hp;induction rows as[|row rs IH];intros s hp Checked M H Low Lim Al Run.
- destruct(YhQG s t hp ret(proj1 M)H Lim Run)as(P & End & A & Mem & Buf).
exists hp,(Yaa hp(n2w 64));split;[exact P|split;[exact A|split;[lia|split;[exact Al|split;[exact End|split;[exact Buf|split;[change(w2n hp<=w2n hp);lia|intros;now rewrite Mem]]]]]]].
- cbn[check_builder_rows]in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as([[[No Ok]Closed]Keeps] & More);apply Bool.negb_true_iff in No;assert(Ne:builder_name row<>strlit "heap_ptr")by(intro Bad;apply(proj2(bool_decide_spec _))in Bad;congruence).
destruct(YaB(YdxB(builder_name row)(builder_size row)32)(builder_steps rs)s t ret eq_refl Run)as(u & E & Tail).
destruct(YiWt s u _ hp _(builder_stride row)32 M H Low Lim Al Ne Ok E)as(G & (hi & Ptr & A & Room & Created) & Old).
destruct(IH u hi More(YP _ _ _ _ E M)Ptr ltac:(lia)ltac:(lia)A Tail)as(buf & stop & Stop & Align & Heap & BufAl & End & Buf & Layout & Frame).
exists buf,stop;split;[exact Stop|split;[exact Align|split;[lia|split;[exact BufAl|split;[exact End|split;[exact Buf|split]]]]]].
+ exists hi;split;[rewrite(Yao _ _ Closed(builder_steps rs,u) (proj1(YP _ _ _ _ E M))Keeps _ _ Tail);exact G|split;[lia|split;[|exact Layout]]].
exact(Ydtt u t hi hi hp _ _ _ Created(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ Tail))Frame).
+ intros a Below;rewrite Frame by lia;exact(Old a Below).
Qed.
Theorem Ydk4 {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->aligned 3 hp ->
evaluate(Yh guestFn_bal_init,s)=(Some(panSem.Return ret),t) ->
exists buf stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n Yy /\
FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf) /\initialized_builder_tables t hp buf Yvp /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof. apply(YhRp Yvp s t hp ret builder_rows_checked). Qed.
End QeB.

Module Qb2.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QaZ Q6N.
Import Qgt Qbb Qf5 Qg3 QeB Qg9 Qb0 Qgs Qaw QaKw QfP QcL Qai Qw7 QjC QnT Qjm.
Definition YaW:=YbD5 "process_unchecked_system_transaction" Yw4.
Definition YP3:prog 64:=panLang.Call(Some(None,None))(strlit "bal_init")[].
Example bal_site_shape:Yw4=Seq YP3(Seq panLang.Skip YaW).
Proof. reflexivity. Qed.
Lemma Yap4 {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yw4 s ->lower<=clock s ->Y7 s.
Proof. intros M B Prior Saved At Cut;eapply(YkX(Ylj "bal_init")start s Yw4 lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YbOA {F}(s t:state 64 F)hdr bo:
mapped s ->Y7 s ->YL0 s hdr bo ->evaluate(YP3,s)=(None,t) ->YL0 t hdr bo.
Proof.
intros M(hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Tab)Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ydk4 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yao _ YQr _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
apply(Yqm s(set_locals(locals s)mid)hdr hdr Tab(N.le_refl _));[apply Keys;auto|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ B;apply Mem;lia].
Qed.
End Qb2.

Module Qhl.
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
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QbWG QbJb QbR Qg9 QJF QcL Qai Qw7 QjC QnT Qjm.
Import QO4 Qdr QaDg QAb QZ Qae Qas7 QaI.
Import alignment.
Lemma YdJM {F} (s t:state 64 F)bo:
code s=Yi ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->aligned 3 bo ->w2n bo+88<=dimword 64 ->
evaluate(YpV,s)=(None,t) ->
Yj t bo 64=panSem.Word(n2w 0).
Proof.
intros C Ptr A Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
destruct(Y2T s mid 88 bo p ls sh ret ltac:(vm_compute;reflexivity)eq_refl C Look A Room Body)as(G & _).
unfold lookup_code in Look;rewrite C,YX1 in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbBu 88 st mid bo ret ltac:(vm_compute;reflexivity)eq_refl eq_refl eq_refl A Room Body)as Words end.
exact(Words 8 ltac:(vm_compute;reflexivity)).
Qed.


Theorem YcUh input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t hdr bo hp fp sp,reached QG.entry_call start YrY t /\reached YrY t(Yh guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\YaL t hp fp sp /\YbK hp fp sp /\Ycw t hdr /\Yaj t bo 64(n2w 0).
Proof.
intros D start Sys Cut Prior Saved;destruct(YdAG input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en & hdr & Visit & Next & Floor & T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
change(reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yaq s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[exact(Yad _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtI,_)=(None,_),B:evaluate(YpV,_)=(None,_) |- _=>destruct(Ya5c _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yaa bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtI,s)=(None,?allocated),Clear:evaluate(YpV,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(YdJM allocated t bo(proj1(YP _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yaj t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y5E;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
eexists _,hdr,bo,_,fp,sp;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab Word))))))).
Qed.
End Qhl.

Module QapB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaM QJ Qat QN Qaf QdV QaB Qn4 Qir Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import asm.
Import QamH Qev Qgh Qae QCd QaS Qad Qao Qaf.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(Ymp opt).
Example account_heap_checked:Ycc5(strlit "get_account")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi Ycc5.
End QapB.

Module Q3m.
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
Import Qh6 QkA QkP Qc1 QdD Qaf Qaw.
Import QGp QcF.
Lemma YcgE {F}(s t:state 64 F)base bs tab:
YDP s base bs tab ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory s a) ->YDP t base bs tab.
Proof.
intros(Bs & Slot & B & Gap & TEnd & Shape)Global Dom Byte Same.
split;[rewrite Global;exact Bs|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia]].
- split;[exact B|split;[exact Gap|split;[exact TEnd|]]].
destruct Shape as[Empty|(ks & ns & ord & half & pos & next & Ready & Count & Twice & Min & Ak & An & Ao & End)].
+ left;apply(YMd s t base base tab _ _ _ Empty(N.le_refl _)Dom).
intros off O;unfold Yj;rewrite Same;[reflexivity|rewrite Yq by(pose proof(w2n_lt base);lia);lia|rewrite Yq by(pose proof(w2n_lt base);lia);lia].
+ right;exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(YaHm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkQ;lia)Dom Byte).
intros seg len a Member(Low & High).
pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)base Lay End seg len Member)as Fits.
apply Same;[|lia].
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
destruct Member as[(-> & _)|[(-> & _)|[(-> & _)|(-> & _)]]];lia.
Qed.
End Q3m.

Module Q16.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import QGp.
Import QkA.
Lemma YfvK {F}(s:state 64 F)hp next bs tab:YDP s hp bs tab ->w2n hp<=w2n next ->YDP s next bs tab.
Proof.
intros(B & Slot & Low & Gap & Fit & [Empty|Live])H;split;try exact B;split;try exact Slot;split;try exact Low;split;try exact Gap;split;try lia.
- left;apply(Ydtt s s hp next tab 20 24 YzC Empty H eq_refl);auto.
- right;destruct Live as(ks & ns & ord & half & pos & n & Ready & Lim & Count & Min & Ak & An & Ao & Bound).
exists ks,ns,ord,half,pos,n;split;[exact Ready|split;[exact Lim|split;[exact Count|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|lia]]]]]]].
Qed.
End Q16.

Module Qaqj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QoD QGp Q3m Q16 QeY QdK.
Theorem YguG {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp limit bs tab,Yo z hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YDP z limit bs tab ->
exists stop,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\YDP t limit bs tab.
Proof.
intros Map Run;rewrite Yvf in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp limit bs tab Hp Hi Bound Layout.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(YP _ _ _ _ Get Map).
destruct(Yp8 _(Ytr(w2n hp))_(YapD(w2n hp))YfY eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
change(YDP u limit bs tab).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
apply(YcgE b u limit bs tab Layout);[|exact Dom|exact Byte|intros a _ Below;apply(Yavp b u hp M Hp Hi Call);lia].
exact(Yao _ _(proj1 QeY.block_pointer_after_init) (YfY,b)(proj1 M)eq_refl _ _ Call).
- exists hp;split;[exact Hp|split;[lia|exact Layout]].
Qed.
End Qaqj.

Module Qaqk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QoD QGp Q3m Q16 QeY QdK.
Import Qth.
Theorem YguH {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,Yo z hp ->w2n hp<=w2n Yy ->
exists stop,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals z)(strlit "ts") /\memaddrs t=memaddrs z /\be t=be z /\(forall a,w2n a+8<=w2n hp ->memory t a=memory z a).
Proof.
intros Map Run;rewrite Yvf in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(YP _ _ _ _ Get Map).
destruct(Yp8 _(Ytr(w2n hp))_(YapD(w2n hp))YfY eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
exists stop;split;[exact H|split;[exact Bounds|]].
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(Yao _ _(proj1 message_transaction_pointer) (YfY,b)(proj1 M)eq_refl _ _ Call)|split;[exact Dom|split;[exact Byte|]]].
intros a Below;apply(Yavp b u hp M Hp Hi Call);lia.
- exists hp;split;[exact Hp|split;[lia|repeat split;reflexivity]].
Qed.
End Qaqk.

Module QBs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaM QJ Qat QN Qaf QdV QaB Qn4 Qir Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import asm.
Import QamH Qev Qgh Qae QCd QaS Qad Qao Qaf.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation codebody:=(Yh guestFn_get_code).
Local Abbreviation opttail:=(Ymp opt).
Import QapB Qaqj QGp.
Local Opaque guestAst Yi Ycc5.
Import Qaqk.
Lemma Ybrp {F} root(start ex ef:state 64 F)target ev:
reached root start ext ex ->code ex=Yi ->Ya ex(strlit "addr")target ->
evaluate(ext,ex)=(Some(panSem.Return ev),ef) ->
exists mark after result val lookup codefin cv,Ya mark(strlit "addr")target /\Yl mark=Yl ex /\
evaluate(YdR 8 "addr",mark)=(None,after) /\reached root start opttail after /\
evaluate(opttail,after)=(Some(panSem.Return val),result) /\
reached root start codebody lookup /\evaluate(codebody,lookup)=(Some(panSem.Return cv),codefin) /\
Ya lookup(strlit "addr")target /\Yl ef=Yl codefin /\
(forall low,mapped ex ->YaG low(globals ex) ->YaG low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YDP result limit bs tab ->
exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\YDP lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->
YrV result owner tab stop ->YrV lookup owner tab stop.
Proof.
intros At C Addr Run.
change(evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](local_tail ext),ex)=(Some(panSem.Return ev),ef))in Run.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & acc & endget & endext & A & L & GetAt & Get & Post & Tail & ExtExit).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof L as FirstLookup;rewrite C in FirstLookup.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(get:=st)in * end.
assert(B:Ya get(strlit "addr")target)by reflexivity.
change(evaluate(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")](local_tail(Yh guestFn_get_account)),get)=(Some(panSem.Return acc),endget))in Get.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ GetAt Get)as(args & pc & ls & rt & v & z & last & Args & Lk & OptAt & Body & _).
assert(Original:extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some args)by exact Args.
change(lookup_code(code ex)(strlit "get_account_optional")args=Some(pc,(ls,rt)))in Lk;rewrite C in Lk;pose proof Lk as Lookup.
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(opt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite Decl in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Body with evaluate(_,?st)=_=>set(mark:=st)in * end.
change(evaluate(opt,mark)=(Some(panSem.Return v),z))in Body;change(reached root start opt mark)in OptAt.
pose proof Body as OptBody;rewrite(proj1 installed_account_marks)in Body,OptAt.
destruct(YaB(YdR 8 "addr")_ _ _ _ eq_refl Body)as(after & Mark & OptTail).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in * end.
assert(Ac:Ya caller(strlit "addr")target)by(unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Post Tail)as(actual & f & locs & sh & cv & fin & lastc & Ar & Look & CodeAt & Code & TailAt & TailEnd & TailExit).
assert(Cc:code caller=Yi)by(change(code endget=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Fc:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(codebody,Comb[One;One])))by(vm_compute;reflexivity).
lazymatch type of Ar with extra.OPT_MMAP _ ?es=_=>change(extra.OPT_MMAP(eval caller)es=Some actual)in Ar end.
cbn[extra.OPT_MMAP]in Ar;destruct(eval caller(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])))as[h|]eqn:Hash in Ar;[|discriminate Ar].
change(eval caller(Var Local(strlit "addr")))with(FLOOKUP(locals caller)(strlit "addr"))in Ar;rewrite Ac in Ar;injection Ar as <-.
unfold lookup_code in Look;rewrite Cc,Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Code with evaluate(_,?en)=_=>exists mark,after,z,v,en,fin,cv end.
split;[reflexivity|split;[reflexivity|split;[exact Mark|split;[eapply reached_child;[exact OptAt|apply seq_right_run;exact Mark]|split;[exact OptTail|split;[exact CodeAt|split;[exact Code|split;[reflexivity|]]]]]]]].
split.
{ rewrite ExtExit,TailExit,(Yjk _ _ _ _ TailEnd);reflexivity. }
split.
{ intros low M Floor;exact(YapD low(strlit "get_account")account_heap_checked _ _ _ _ FirstLookup(dec_clock ex)endget acc M Floor Get). }
split.
{ intros hp limit bs tab M H Hi Bound Layout.
destruct(YguG get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp limit bs tab H Hi Bound Layout). }
split.
{ intros hp M H Hi.
destruct(YguH get endget acc M Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
change(extra.OPT_MMAP(eval get)[Var Local(strlit "addr")]=Some ys)in Ay;rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry hp H Hi). }
intros hp owner tab stop M H Fit O T Row.
destruct(YfFa get endget hp acc M H Fit Get)as(ys & lx & vx & zx & Ay & Ly & Gy & Carry).
rewrite Original in Ay;injection Ay as <-;rewrite Lookup in Ly;injection Ly as <-;change(evaluate(opt,mark)=(Some(panSem.Return vx),zx))in Gy;rewrite OptBody in Gy;injection Gy as <- <-.
exact(Carry owner tab stop O T Row).
Qed.
End QBs.

Module Qa76.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaM QJ Qat QN Qaf QdV QaB Qn4 Qir Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaS QapB Qev Qae Qad QiH QvR QG Qdy QaZ QbD Qdb QbB Qbs QaC.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QGp.

Import QBs.
Theorem YktM {F}(start wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start Yg0 wrapper ->
exists sys mid ex ef target ev mark after,
reached QG.entry_call start system_body sys /\follows_route(seq_second::binding_tail::YFr)system_body sys Yg0 wrapper /\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid /\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target /\Ya mark(strlit "addr")target /\Yl mark=Yl mid /\evaluate(YdR 8 "addr",mark)=(None,after) /\
reached system_body sys(Ymp(Yh guestFn_get_account_optional))after /\
exists result value,evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached system_body sys(Yh guestFn_get_code)lookup /\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target /\
(exists ready,reached system_body sys YkT ready /\follows_route YFr YkT ready Yg0 wrapper /\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaG low(globals ex) ->YaG low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YDP result limit bs tab ->
exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\YDP lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YrV result owner tab stop ->YrV lookup owner tab stop.
Proof.
intros C Site;destruct(Ye9 _ _ _ _ _ _ system_prefix_to_out C Site)as(sys & At & Steps).
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::YFr)
(Seq Qn4.fresh_tx_call Y2q)sys Yg0 wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root system_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YkT)
mid YkT z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye4 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached system_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(Ybrp _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;
pose proof(YBe _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(YaaC _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists sys,mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(YcW sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End Qa76.

Module Qdm.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Definition Yk3:=match YaW with Seq p _=>p|_=>panLang.Skip end.
Definition YqL:=match YaW with Seq _ p=>p|_=>panLang.Skip end.
Definition Yk9:=match Yk3 with panLang.Call _ _ args=>args|_=>[]end.
Example beacon_call_shape:YaW=Seq Yk3 YqL /\Yk3=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk9.
Proof. split;reflexivity. Qed.
Lemma YaED {F}(s t:state 64 F):code s=Yi ->reached sysbody s sysbody t ->s=t.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & H)|(p & u & E & Rest)];[exact H|].
inversion E;subst;match type of Rest with reached ?q ?st _ _=>pose proof(YaT _ _(proj1 header_excludes_system)q st _ _(Ye5 _ _ _ _ C E)eq_refl Rest)as Bad;discriminate Bad end.
Qed.
Definition Yd9j {F}(entry sys:state 64 F):=exists v mid t,evaluate(sysbody,entry)=(Some(panSem.Return v),mid) /\
memory t=memory mid /\globals t=globals mid /\reached YqL t sysbody sys.
Theorem YhIE {F}(b sys:state 64 F):mapped b ->reached YaW b sysbody sys ->
exists en,reached YaW b sysbody en /\globals en=globals b /\memory en=memory b /\memaddrs en=memaddrs b /\(en=sys \/Yd9j en sys).
Proof.
intros M R;destruct beacon_call_shape as(S & A);rewrite S in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];rewrite A in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|left;exact(YaED(set_locals ls(dec_clock t))sys(proj1 M)Body)]]].
- match goal with H:evaluate(Yk3,_)=(None,_) |- _=>pose proof H as Run;rewrite A in Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached YaW b Yk3 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Run)]].
+ split;[reflexivity|split;[reflexivity|split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);auto]]].
Qed.
End Qdm.

Module Qej.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import Qdm Qb2 Qag Qcv Qci.
Definition Yke:=YbD5 "process_unchecked_system_transaction" YqL.
Definition YEv:=match YqL with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Yank:=Var Global(strlit "zero32"):exp 64.
Example history_prefix_shape:
YqL=Dec(strlit "lasth")One Yank(Seq YEv Yke) /\
excludes_site YHq YUQ YEv=true /\Ylk no_reads YEv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yf8g {F}(s sys:state 64 F):mapped s ->reached YqL s sysbody sys ->
exists at_history,reached YqL s Yke at_history /\reached Yke at_history sysbody sys /\
memory at_history=memory s /\globals at_history=globals s /\memaddrs at_history=memaddrs s /\be at_history=be s.
Proof.
intros M R;destruct history_prefix_shape as(S & No & Read);rewrite S in R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(q & t & E2 & Tail)];[discriminate Bad|];inversion E2;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YEv(set_var(strlit "lasth")val s)_ _(proj1 M)No Tail)as Bad;discriminate Bad.
- match goal with H:evaluate(YEv,_)=(None,_) |- _=>pose proof(Yf6 _(@YgZ F)_ Read(set_var(strlit "lasth")val s)_ _(proj1 M)H)as MG;destruct(evaluate_invariants _ _ _ _ H)as(Dom & _ & Byte & _)end.
exists t;split;[rewrite S;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact E2]|].
exact(conj Tail(conj(f_equal fst MG)(conj(f_equal snd MG)(conj Dom Byte)))).
Qed.
End Qej.

Module Qdh.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Definition Y0G {F}args(b:state 64 F)tail(en sys:state 64 F):=exists rv mid t,evaluate(sysbody,en)=(Some(panSem.Return rv),mid) /\Yl t=Yl mid /\clock t=clock mid /\reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail)b tail t /\reached tail t sysbody sys.
Theorem Ydsd {F}args tail(b sys:state 64 F):let site:=Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)tail in
mapped b ->reached site b sysbody sys ->exists en,reached site b sysbody en /\Yl en=Yl b /\(en=sys \/Y0G args b tail en sys).
Proof.
cbn zeta;intros M R;set(call:=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args:prog 64);change(reached(Seq call tail)b sysbody sys)in R.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & E & Rest)];[discriminate Bad|];inversion E;subst.
- destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(p & en & CE & Body)];[discriminate Bad|];unfold call in CE;inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst p.
eexists;split;[eapply reached_child;[eapply reached_child;[constructor|exact E]|exact CE]|].
split;[reflexivity|left;exact(YaED(set_locals ls(dec_clock t))sys(proj1 M)Body)].
- match goal with H:evaluate(call,_)=(None,_) |- _=>pose proof H as Run;unfold call in Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
exists(set_locals ls(dec_clock b));split.
+ assert(CallAt:reached(Seq call q)b call b)by(eapply reached_child;[apply reached_root|apply seq_left_run]). eapply reached_child;[exact CallAt|];unfold call;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Run)]].
+ split;[reflexivity|right;exists rv,mid,(set_locals(locals b)mid);split;[exact Body|split;[reflexivity|split;[reflexivity|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]]]]].
Qed.
Definition Yhl:=match Yke with Seq p _=>p|_=>panLang.Skip end.
Definition Yib:=match Yke with Seq _ q=>q|_=>panLang.Skip end.
Definition Yi4p:=match Yhl with panLang.Call _ _ args=>args|_=>[]end.
End Qdh.

Module Qalp.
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
Theorem Yjch input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b hdr bo,reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\YL0 b hdr bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yjcx input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YL0 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
destruct(YgwO _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & u & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOA _ _ hdr bo Mb A Kept H)as Layout end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End Layout)].
Qed.
End Qalp.

Module QavJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa Qef QpX.
Local Abbreviation site:=YMT.
Example block_before_fork_check:forallb(YaE YGY YN5)(functions guestAst)=true /\
init_spine YGY YN5 13 YoD=true /\
snd(split_sequence 13 YoD)=Seq Y3m YBU /\YGY site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhLk {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start site s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached YBU last site s /\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct block_before_fork_check as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main site s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Import Qah Qcu Qfa QpX QpR QT QN QG QQ QJ Qax QfC Qlb QkR QcI Qct Qdg QbO Qao QaN Qk0 ProtectedGlobal Qae QaS.
Example block_target_heap_checks:
forallb(YaE YGY Qct.writer_family)(functions guestAst)=true /\
excludes_site YlV YC7 YBU=true /\YjK[]YBU=true /\YhO YBU=true /\
forallb(fun k=>keeps_key k YC7 YBU)Ytp=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhLn {F}(start s:state 64 F)key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start site s ->
List.In key Ytp ->Yeam key s.
Proof.
intros M B At Member;destruct(YhLk start s(proj1 M)At)as(en & mid & ret & last & Reach & Run & Globals & Post & C).
destruct(YdSM start en mid key ret Member M B Reach Run)as(ptr & Ptr & Low & Floor).
destruct block_target_heap_checks as(Table & NoInit & Marks & Pure & All).
destruct output_floor_checks as(_ & Closed & _).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((((_ & _) & Stable) & _) & _) & _) & _).
exists ptr;split.
- rewrite(proj2(Yam _ _ Stable _ _ _ _ C((proj1(forallb_forall _ _))All key Member)Post)),Globals;exact Ptr.
- split;[exact Low|].
refine(Ym0 YBU last(w2n ptr+24)C _ YGY Table Marks Pure _ _ _ Post(proj2(proj2(proj2 block_before_fork_check)))).
+ intros p u args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ C NoInit Visit)as Bad.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Bad.
+ change(YaG(w2n ptr+24)(globals last));rewrite Globals;exact Floor.
Qed.
End QavJ.

Module QvF.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Definition Yhhc key:=forallb(Qah.entry_ok key YC7)(functions guestAst).
Example target_functions_all:forallb Yhhc Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yd1Q key:=keeps_key key YC7 YAa.
Example target_fields_all:forallb Yd1Q Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhg9 key:=keeps_key key YC7 Yec.
Example target_attempt_all:forallb Yhg9 Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhhf key:=negb(bool_decide(key=strlit "bs")).
Example target_not_bs_all:forallb Yhhf Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhhg key:=negb(bool_decide(key=strlit "heap_ptr")).
Example target_not_heap_all:forallb Yhhg Ytp=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygrg a b:negb(bool_decide(a=b:>mlstring))=true ->a<>b.
Proof. intros H E;apply Bool.negb_true_iff in H;assert(B:bool_decide(a=b)=true)by(apply bool_decide_spec;exact E);congruence. Qed.
Local Opaque forallb Qah.entry_ok functions keeps_key YC7 YAa Yec Ytp.
Lemma YcDg key:List.In key Ytp ->
forallb(Qah.entry_ok key YC7)(functions guestAst)=true /\
keeps_key key YC7 YAa=true /\keeps_key key YC7 Yec=true /\
key<>strlit "bs" /\key<>strlit "heap_ptr".
Proof.
intro Member;split;[exact((proj1(forallb_forall Yhhc Ytp))target_functions_all key Member)|split;[exact((proj1(forallb_forall Yd1Q Ytp))target_fields_all key Member)|split;[exact((proj1(forallb_forall Yhg9 Ytp))target_attempt_all key Member)|split;[exact(Ygrg key(strlit "bs") ((proj1(forallb_forall Yhhf Ytp))target_not_bs_all key Member))|exact(Ygrg key(strlit "heap_ptr") ((proj1(forallb_forall Yhhg Ytp))target_not_heap_all key Member))]]]].
Qed.
Lemma Ygwh(gs:fmap varname(v 64))key(hp bs:word 64):
key<>strlit "bs" ->key<>strlit "heap_ptr" ->FLOOKUP((gs|+(strlit "heap_ptr",ValWord hp))|+(strlit "bs",ValWord bs))key=FLOOKUP gs key.
Proof. intros B H;rewrite !FLOOKUP_UPDATE;destruct(decide(strlit "bs"=key));[congruence|];destruct(decide(strlit "heap_ptr"=key));congruence. Qed.
End QvF.

Module Qwb.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Definition YgtE {F}(s:state 64 F)key:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+24<=w2n bs.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Theorem Ylj3 {F}(start s t:state 64 F)ret key:
mapped start ->base_addr start=n2w sourceBase ->List.In key Ytp ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YgtE t key.
Proof.
intros M Base Member Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(YhLn start u key M Base Visit Member)as(ptr & W & Low & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
destruct(YcDg key Member)as(Stable & Kept & _ & NB & NH).
exists bs,ptr;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yao _ _ Stable(YAa,mid)(proj1(YP _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ygwh _ _ _ _ NB NH);exact W.
Qed.
End Qwb.

Module Qawi.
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
Import alignment.
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import Qf1 Qan QU QhV Qez Qdb Qdy QeA.
Import Qc1.
Import Qef QBu.
Lemma YcIB {F} a b(s u:state 64 F):List.forallb(YaE YGY YFF)(functions guestAst)=true ->code s=Yi ->
YGY(Seq a b)=false ->excludes_site YGY YFF a=true ->
reached(Seq a b)s YMT u ->exists t,evaluate(a,s)=(None,t) /\reached b t YMT u.
Proof.
intros Early C Off Clean Path;assert(Mark:YGY YMT=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YhLl {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YMT u ->
exists buf,FLOOKUP(globals u)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals u).
Proof.
intros M Base Path.
assert(Early:List.forallb(YaE YGY YFF)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry YMT u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcIB Yf2 _ entry u Early(proj1 M0)eq_refl eq_refl Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YcIB Ymg _ a u Early(proj1 Ma)eq_refl eq_refl T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YcIB YmB _ b u Early(proj1 Mb)eq_refl eq_refl T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YcIB mpt_ssz_start _ c u Early(proj1 Mc)eq_refl eq_refl T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YcIB YBP _ d u Early(proj1 Md)eq_refl eq_refl T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaD=Some(ValWord buf) /\YaG(w2n buf+64)(globals e)).
{ destruct(YbI _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcpE(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & Within & _ & Table).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:YjF(Ykk(w2n buf+64))u).
{ refine(Ym0 YDO e(w2n buf+64)Ce _ YGY(proj2 block_record_floor_checks)Marks Writes Floor YMT u T5 eq_refl).
intros q y args Visit Here;pose proof(YaT _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
exists buf;split;[rewrite(proj2(Yam _ _ Closed _ _ _ _ Ce After T5));exact Word|exact End].
Qed.
End Qawi.

Module QPq.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.

Import QBu Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.
Definition Ya12 {F}(s:state 64 F)key n:=exists bs ptr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)key=Some(ValWord ptr) /\w2n ptr+n<=w2n bs.
Theorem Yj9c {F}(start s t:state 64 F)ret key bytes allow:
mapped start ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
(forall u,reached QG.entry_call start YMT u ->exists ptr,FLOOKUP(globals u)key=Some(ValWord ptr) /\YaG(w2n ptr+bytes)(globals u)) ->
forallb(Qah.entry_ok key allow)(functions guestAst)=true ->keeps_key key allow YAa=true ->
key<>strlit "bs" ->key<>strlit "heap_ptr" ->Ya12 t key bytes.
Proof.
intros M Site Run Source Closed Kept NB NH;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Source u Visit)as(ptr & W & bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ptr;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Before]].
rewrite Gl,(Yao _ _ Closed(YAa,mid)(proj1(YP _ _ _ _ Alloc Mu))Kept _ _ Init);cbn[snd];rewrite G,(Ygwh _ _ _ _ NB NH);exact W.
Qed.
Theorem Ylj2 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->Ya12 t YaD 64.
Proof.
intros M B At Run;apply(Yj9c start s t ret YaD 64 YsQ M At Run(fun u R=>YhLl start u M B R)(proj1 nibble_key_checked));[vm_compute;reflexivity|discriminate|discriminate].
Qed.
End QPq.

Module Qb4.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YdaE _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run).
Qed.
Theorem YmH input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->installed_key_address u.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs & B & P).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));exact P].
Qed.
End Qb4.

Module Qaj9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qtl.
Import Qev QiH.
Import QKr.

Import QanR Qanv Qaa1 Qbz Qdb Qam.

Import QaoV QTv QakN QOb Qwl.

Import Qg7 QCd QaS QagT QnH QaJ Qah QamH QaF Qao7 QT8 QaP QbB.
Local Abbreviation row s owner tab stop:=(YrV s owner tab stop \/Ya6G s owner tab stop).
Import Qjb Qlm.
Definition YlJq:=Eval vm_compute in grow_preparation 10[strlit "htab_new"].
Definition Yhnn f:=existsb(fun g=>bool_decide(f=g))YlJq.
Example warm_constructor_checks:forallb(Qah.entry_ok(strlit "ts")Yhnn)(functions guestAst)=true /\
keeps_key(strlit "ts")Yhnn(Yh guestFn_htab_new)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qao8 QaJ.
Section Warm.
Context {F:Type}(msg owner tab stop:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Own:w2n owner+48<=w2n msg.
Hypothesis Tab:w2n tab+88<=w2n msg.
Hypothesis Top:w2n stop<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\Ya s(strlit "m")msg /\YaG(w2n msg)(globals s) /\row s owner tab stop.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yg0 last ->row last owner tab stop.
Lemma warm_frame_store ds p addr e off:YyK(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(Ybi _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(YP _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(YfFb s u msg owner tab stop);try assumption;[now rewrite G|intros a Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)YKZ(DecCall bind sh(strlit "htab_new")args tail)Yg0 ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(YoS _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YP _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(YabM(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YfFb(set_locals ls(dec_clock s))z msg owner tab stop);try assumption.
* exact(Yao _ _(proj1 warm_constructor_checks) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M) (proj2 warm_constructor_checks)_ _ Run).
* intros a Low;eapply(Ybfa(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Yce9 YbRk.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGh 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGh 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yg0)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last(_ & _ & _ & Row) (q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End Warm.
End Qaj9.

Module Qrw.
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
Import Qez QaU Qc1 Qcs QdD.
Example block_pointer_after_init:
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\keeps_key(strlit "bs")Ydm Yec=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhfx {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists buf base,Yo sys base /\w2n buf+64<=w2n base /\
forall p en,reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ Reach)as Cs.
destruct(YcUj start st M B Reach)as(buf & Buf & Floor).
assert(At:reached Yec st Qc1.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yo8 fresh_tx_site Yec st sys Qc1.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(Yam _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
End Qrw.

Module Qaql.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import Qev QiH.
Import QKr.

Import Qanv Qaa1 Qbz Qdb Qam.

Import QaoV QTv QakN QOb.
Import QaS Qlm.
Import QcCL QpF QaX.
Import Qao8 Qrw Qba QanR Qwl QGp Q3m.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Definition ctor(env:bool):=if env then Yh guestFn_te_new else Yh guestFn_msg_new.
End Qaql.

Module Qdlu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qtl.
Import Qev QiH.
Import QKr.

Import QanR Qanv Qaa1 Qbz Qdb Qam.

Import QaoV QTv QakN QOb Qwl.

Import Qg7 QCd QaS QagT QnH Qah QamH QaF Qao7 QT8 QaP QbB.
Import Qjb Qlm.
Import Qao8 QaJ.
Import Qaql Qrw QGp Q3m.
Section BlockWarm.
Context {F:Type}(msg limit bs tab:word 64).
Hypothesis Fits:w2n msg+176<=dimword 64.
Hypothesis Cut:w2n limit<=w2n msg.
Definition warm_inputs(s:state 64 F):=mapped s /\Ya s(strlit "m")msg /\YaG(w2n msg)(globals s) /\YDP s limit bs tab.
Definition warm_route_frame ds p:=forall(s last:state 64 F),warm_inputs s ->follows_route ds p s Yg0 last ->warm_inputs last.
Lemma warm_frame_store ds p addr e off:YyK(strlit "m")addr=Some off ->off<176 ->p<>Store addr e ->
warm_route_frame ds p ->warm_route_frame(seq_second::ds)(Seq(Store addr e)p).
Proof.
intros A O Ne More s last(M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
lazymatch goal with E:evaluate(Store _ _,s)=(None,u) |- _=>
pose proof(Ybi _ _ _ _ E)as(L & G);destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _);
apply(More u last);[|exact Tail];split;[exact(YP _ _ _ _ E M)|split;[unfold Ya;rewrite L;exact Msg|split;[rewrite G;exact Hp|]]];
apply(YcgE s u limit bs tab R);[now rewrite G|exact D|exact Byte|intros a Above Low;exact(proj1(record_store _ _ _ _ _ A O F s u None msg a M Msg Fits ltac:(lia)E))]end.
Qed.
Lemma warm_frame_binding ds bind sh args tail:bind<>strlit "m" ->
unique_route(binding_tail::ds)YKZ(DecCall bind sh(strlit "htab_new")args tail)Yg0 ->
warm_route_frame ds tail ->warm_route_frame(binding_tail::ds)(DecCall bind sh(strlit "htab_new")args tail).
Proof.
intros Ne Unique More s last(M & Msg & Hp & R)(q & u & [= <-] & Edge & Tail).
destruct(YoS _ _ _ _ _ _ _ _ s u Unique(proj1 M)Edge)as(pc & ls & rt & ret & z & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(More(set_var bind ret(set_locals(locals s)z))last);[|exact Tail];split;[exact(YP _ _ _ _ Run M)|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Msg].
- rewrite(proj1 M)in Look;split.
+ eapply(YabM(set_locals ls(dec_clock s))z(Yh guestFn_htab_new) (Some(panSem.Return ret))_ ltac:(vm_compute;reflexivity)M Hp Run);eauto.
+ destruct Hp as(hp & P & Floor & Hi);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YcgE(set_locals ls(dec_clock s))z limit bs tab R);[|exact D|exact Byte|].
* exact(Yao _ _(proj1 Qrw.block_pointer_after_init) (Yh guestFn_htab_new,set_locals ls(dec_clock s)) (proj1 M)eq_refl _ _ Run).
* intros a Above Low;eapply(Ybfa(set_locals ls(dec_clock s))z hp _ a M P Hi ltac:(lia)Run).
Qed.
Lemma warm_to_wrapper:warm_route_frame Yce9 YbRk.
Proof.
change(warm_route_frame[binding_tail;seq_second;binding_tail;seq_second;seq_second]
(DecCall(strlit "aa")One(strlit "htab_new")(YGh 20 4)
(Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))
(DecCall(strlit "ak")One(strlit "htab_new")(YGh 52 4)
(Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))(Seq Skip Yg0)))))).
repeat first[apply warm_frame_binding;[discriminate|vm_compute;repeat split;reflexivity|]|eapply warm_frame_store;[reflexivity|vm_compute;reflexivity|discriminate|]].
intros s last Row(q & u & [= <-] & Edge & _ & <-);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <-;exact Row end.
Qed.
End BlockWarm.
End Qdlu.

Module QaoJ.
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
Import Qalp Qdm Qb2 Qf5.
Import Qdy Qcp QGp Q16.
Import Qaz Qb4 QKr Qev Qaj9.
Import Qir QiH.
Theorem Yjci input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists first buf,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first /\FLOOKUP(globals first)sk_key=Some(ValWord buf) /\Ycw first buf /\
(first=sys \/Yd9j first sys).
Proof.
intros D start Sys Cut Prev Saved;destruct(Yjch input ctxt s0 k sys lower D Sys Cut Prev Saved)as(b & hdr & bo & Visit & Next & Bo & Low & (hp & Ptr & End & Hi) & Tab).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhIE b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & G & Mem & Dom & Which).
assert(T:Ycw first hp)by(apply(Yqm b first hdr hp Tab ltac:(lia));[rewrite G;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]).
assert(R:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)first)by exact(Yn _ _ _ _ _ _ Visit At).
destruct(YmH input ctxt s0 k first _ first D R(reached_root _ _))as(owner & B & K).
destruct T as(bs & tab & Bs & Slot & Lo & Gap & Fit & _ & Tight & Empty);rewrite Bs in B;injection B as <-.
exists first,(YE bs);split;[exact R|split;[exact K|split;[|exact Which]]].
exists bs,tab;split;[exact Bs|split;[exact Slot|split;[exact Lo|split;[exact Gap|split;[exact Tight|exact(conj Empty(conj Tight Empty))]]]]].
Qed.


Import Qdlu.
End QaoJ.

Module QYX.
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
Import Qalp Qdm Qb2 Qf5.
Import Qdy Qcp QGp Q16.
Import Qaz Qb4 QKr Qev Qaj9.
Import Qir QiH.
Import QaoJ QjW.
Definition YaLq(buf b:word 64)(len:N):=b=buf /\len=64.
Definition YltF {F}(s:state 64 F)(owner buf:word 64):=
88<=w2n buf /\exists bs tab,Yxu s owner bs tab(YaLq buf).
End QYX.

Module QaaL.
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
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh Qac.
Import QYX QjW Qaat Qrw Qb4 Qaz.
Definition Yd1d {F}(s:state 64 F):=exists hp buf,Yo s hp /\FLOOKUP(globals s)sk_key=Some(ValWord buf) /\YltF s hp buf.
End QaaL.

Module QcDk.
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
Import Qan QGp QYV.
Theorem YhLK {F}(s t:state 64 F)buf bs block hp ret:
mapped s ->YDP s buf bs block ->Yo s hp ->w2n hp<=w2n Yy ->w2n buf+24<=w2n hp ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n buf<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(Bs & Slot & Low & Gap & Fit & [Empty|Live])H Hi Len Run.
- destruct(YcPc s t bs block buf 20 24 ret M Bs Slot Empty Run)as(_ & _ & Keep);split;intros;apply Keep;lia.
- destruct(Yoj s t bs block ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Addr & T & K & V & Call).
change(YGA(Yl s)buf block 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Lo:112<=w2n YF)by(vm_compute;discriminate).
split;intros;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
+ refine(YatJ en fin block ks ns ord pos 20 24(2*half)next hp key(n2w 1)rv buf(w2n hp-w2n buf)Me He ltac:(lia)Hi ltac:(lia)T K V _ ltac:(lia)ltac:(lia)ltac:(lia)_ Call a _).
* right;split;[unfold YkQ;lia|split;[exact Ready|repeat split;intros;lia]].
* unfold Ynz,YS;repeat split;lia.
* unfold YA;lia.
+ eapply(YbMB en fin block hp ks ns ord pos 20 24(2*half)next _ key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)He ltac:(lia)Hi Me T V K(or_introl(or_introl eq_refl))Call);assumption.
Qed.
End QcDk.

Module QLh.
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
Import Qan QGp QYV.
Import Q0c QjW Q4r QcDk.
Lemma YaNI {F}(s:state 64 F)cap hp bs tab owns:
Yxu s cap bs tab owns ->w2n cap<=w2n hp ->Yxu s hp bs tab owns.
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows)More;split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[lia|split;[exact Apart|]]]]]].
destruct Rows as[(k & n & o & h & L & H & E & Min & Ak & An & Ao & End & Sep)|(k & n & o & h & pos & next & Sep & R & Range & Count & Min & Ak & An & Ao & End)].
- left;exists k,n,o,h;repeat first[split;[assumption|]|split;[lia|]];exact Sep.
- right;exists k,n,o,h,pos,next;repeat(split;[assumption|]);lia.
Qed.
Theorem YjZo {F}(s t:state 64 F)cap bs tab hp ret owns:
mapped s ->Yxu s cap bs tab owns ->w2n cap<=w2n hp ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall b n,owns b n ->88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->forall a,YA b n a ->memory t a=memory s a.
Proof.
intros M Shape Earlier Ptr Hi Run.
destruct Shape as(Bs & Slot & Low & Gap & Fit & Apart & Rows).
destruct(Yoj s t bs tab ret(proj1 M)Bs Slot Run)as(en & fin & rv & actual & Entry & Exit & _ & T & K & V & Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
change((YyJ(Yl s)cap tab 20 24 owns \/YHO(Yl s)cap tab 20 24(Yvl owns tab 24)))in Rows;rewrite <-Entry in Rows.
intros b n Seg Lo Min End a Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
destruct Rows as[(ks & ns & ord & half & L & Hd & E & Half & _ & _ & _ & _ & Sep)|(ks & ns & ord & half & pos & next & Sep & R & Range & Count & Half & _)].
- refine(YatJ en fin tab ks ns ord(n2w 0)20 24(2*half)(n2w 1)hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
left;split;[exact E|split;[exact Hd|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact L]]]].
- refine(YatJ en fin tab ks ns ord pos 20 24(2*half)next hp actual(n2w 1)rv b n Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo Min End(Sep b n Seg)Call a Cell).
right;split;[unfold YkQ;lia|split;[exact R|repeat split;intros;lia]].
Qed.
End QLh.

Module QaCc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan Qcs.
Import Qd4 QkP Qaw QbL Qba Qah QaN Qai QcL Qax Qiq Qf9 QbG.
Example fresh_call_visible:
forallb(YaE fresh_tx_site YlE)(functions guestAst)=true /\
keeps_key(strlit "bs")Ydm Qc1.fresh_tx_call=true /\
forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaCc.

Module Qbk6.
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

Import Qd4 QfL Qdk.
Theorem YfSU {F}(s t:state 64 F)owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->
YzJ s owner src frontier(Build_record_table 8 20 24 32) ->
Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit(Slot & Sh & First)Key Mark.
destruct(YkP s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YyJ(Yl s)frontier src(record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))YzC)in First;rewrite <-Entry in First.
destruct First as(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(YaGW en fin src(n2w 1) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))ks ns ord
(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl & _).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin src ks ns ord(n2w 0) (record_key_size(Build_record_table 8 20 24 32))(record_stride(Build_record_table 8 20 24 32))cap(n2w 1)hp key
(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
- unfold Ynz,YS;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YA;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
Theorem YdEl {F}(s t:state 64 F)owner hp src frontier key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
112<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp ->w2n hp<=w2n Yy ->
Yaj s owner 8 src ->YGA s frontier src 20 24 ->w2n src+88<=w2n frontier ->
Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->older_words s t owner.
Proof.
intros M G H Floor Before Bound Limit Slot Live Sh Key Mark.
destruct(YkP s t _ _ owner src key(proj1 M)G Slot Key Mark)
as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YGA(Yl s)frontier src 20 24)in Live;rewrite <-Entry in Live.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End).
pose proof Ready as((Lay & _) & _).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hp:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
(w2n base+bytes<=w2n src \/ w2n frontier<=w2n base) ->
forall a,YA base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin src ks ns ord pos 20 24 cap next hp key
(n2w 1)rv base bytes Me Hp ltac:(lia)Limit ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[unfold YkQ;lia|split;[exact Ready|repeat split;intros;lia]].
- unfold Ynz,YS;destruct Where;repeat split;lia. }
intros a Lo Hi.
apply(Frame(n2w 88) (w2n owner-88));unfold YA;change(w2n(n2w 88:word 64))with 88;first[lia|left;lia|split;lia].
Qed.
End Qbk6.

Module Qwx.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qgh QaI QoG QcD QJ QaM QWF Qs5 QdV QaB Qn4 QaT Qac.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Lemma YbPu {F} root(start s t:state 64 F)owner tab target ret:
reached root start optional_tail s ->code s=Yi ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yaj s owner 16 tab ->
Yd5 s tab ->Ya s(strlit "addr")target ->
evaluate(optional_tail,s)=(Some(panSem.Return ret),t) ->
exists m z f v,Ya m(strlit "addr")target /\Yl m=Yl s /\evaluate(YdR 8 "addr",m)=(None,z) /\reached root start(Ymp pre)z /\evaluate(Ymp pre,z)=(Some(panSem.Return v),f) /\Yl t=Yl f.
Proof.
intros At C G Field Empty K Run.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & val & mid & last & A & L & _ & Get & Post & Tail & Final).
change(extra.OPT_MMAP(eval s)[YaJS(strlit "ts")16;Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;rewrite(YaJT s _ owner 16 tab G Field)in A.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in A;rewrite K in A;injection A as <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YAJ st mid val C Get)as Frame;
pose proof(YfS2 st mid tab target val C eq_refl eq_refl Empty Get)as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(W:FLOOKUP(locals after)(strlit "w")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold after;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya after(strlit "addr")target)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)cont,after)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite W in Tail.
change(evaluate(cont,after)=(Some(panSem.Return ret),last))in Tail.
assert(Db:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Cont:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite W;reflexivity]. }
destruct(Yfgo root start after last _ _ _ _ _ target _ ret Cont ltac:(rewrite Ca;exact Db)Addr Tail)as(m & f & v & Pre & Key & E & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaB(YdR 8 "addr")_ _ _ _ eq_refl Body)as(z & Mark & Rest).
exists m,z,f,v;split;[exact Key|split;[rewrite E;exact Frame|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End Qwx.

Module Qip.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import QlY Qam.
Import Qcp QaM.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem YoL {F} root(start s t:state 64 F)addr val:
reached root start block_lookup_tail s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached root start after_block_read before /\evaluate(after_block_read,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YAJ st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(Seq record_call after_block_read),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_block_read,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaB record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start(Seq record_call after_block_read)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_block_read before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(YcW after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Qip.

Module QbbT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdV QT QbP QdK QaS Qhp QhU.
Definition Ygm8:=YcUw++[strlit "htab_set"].
Definition YeIo:=fold_left Yp4 Ygm8 YK9.
Example mark_heap_checks:
arena_check YeIo(YdR 8 "addr")=true /\
arena_check YeIo(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdFF {F} low p: arena_check YeIo p=true ->
@Y5i(YaG low)F p.
Proof.
intros Check;refine(Yp8 _(Ytr low)_ _ _ Check).
exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)Ygm8
YK9(YazF low)).
Qed.
End QbbT.

Module Qbk7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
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

Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Import Qui.
Lemma Ydvy {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YMe start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qui.Ybpx mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
End Qbk7.

Module QWI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qbe QJ Qgh Qaf QQ Qat Qaa QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Section ReadPrefix.
Variable allow:mlstring->bool.
Fixpoint find_read_prefix(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Seq a b=>if arithmetic_read_only allow a then find_read_prefix mark b else None
|DecCall _ _ f _ b=>if allow f then find_read_prefix mark b else None
|_=>None end.
Theorem YMB {F} (Env:@read_env F allow)mark p target:
find_read_prefix mark p=Some target ->forall(s t:state 64 F)val,code s=Yi ->
evaluate(p,s)=(Some(panSem.Return val),t) ->
Yx t=Yx s \/exists en last,reached p s target en /\evaluate(target,en)=(Some(panSem.Return val),last) /\
Yx en=Yx s /\Yx t=Yx last.
Proof.
induction p;intro Found;cbn[find_read_prefix]in Found;destruct(mark _)eqn:On in Found;
try(lazymatch type of Found with Some _=Some _=>injection Found as <-;intros entryState exitState valueOut CodeEntry EvalEntry;right;exists entryState,exitState;split;[apply reached_root|split;[exact EvalEntry|split;reflexivity]]end);
try(lazymatch type of Found with None=Some _=>discriminate Found end).
- destruct(arithmetic_read_only allow p1)eqn:Check in Found;[|discriminate Found].
intros s t val C Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,s))as[[r|]u]eqn:One.
+ injection Run as -> <-;left;exact(Ydf _ Env p1 Check _ _ _ C One).
+ pose proof(Ydf _ Env p1 Check _ _ _ C One)as Data.
destruct(IHp2 Found u t val(eq_trans(evaluate_code_invariant _ _ _ _ One)C)Run)as[Same|(en & last & At & Tail & Before & After)].
* left;exact(eq_trans Same Data).
* right;exists en,last;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact One]|exact At]|split;[exact Tail|split;[exact(eq_trans Before Data)|exact After]]].
- rename s into shapeK;destruct(allow _)eqn:Check in Found;[|discriminate Found].
intros s t val C Run.
destruct(YI4 _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs & body & ls & rt & rv & z & u & Args & Lookup & _ & Call & Post & Tail & Exit).
rewrite C in Lookup.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Env _ Check vs body ls rt Lookup entry z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?q)=_=>set(bound:=q)in * end.
assert(B:Yx bound=Yx s)by exact Data.
assert(E:Yx t=Yx u)by exact(f_equal(@Yx F)Exit).
assert(Cb:code bound=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
destruct(IHp Found bound u val Cb Tail)as[Same|(en & last & At & Ev & Before & After)].
+ left;now rewrite E,Same,B.
+ right;exists en,last;split;[exact(Yn _ _ _ _ _ _ Post At)|split;[exact Ev|split;[exact(eq_trans Before B)|exact(eq_trans E After)]]].
Qed.
End ReadPrefix.
Definition YdnF(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "sk_make")|_=>false end.
Definition YciE:=match find_read_prefix(arithmetic_reader 8)YdnF(Yh guestFn_get_code)with Some p=>p|_=>Skip end.
Example get_code_read_prefix:find_read_prefix(arithmetic_reader 8)YdnF(Yh guestFn_get_code)=Some YciE /\YdnF YciE=true.
Proof. vm_compute;split;reflexivity. Qed.
End QWI.

Module QLH.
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
Definition YIi:=match YciE with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Example code_insert_suffix:
YciE=DecCall(strlit "k")One(strlit "sk_make")[Var Local(strlit "addr");Var Local(strlit "code_hash")](Seq(YdR 40 "k")YIi) /\
arithmetic_read_only(arithmetic_reader 8)YIi=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yf98 {F}(s t:state 64 F)hp owner tab stop buf ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yo t hp /\(YrV t owner tab stop \/Ya6G t owner tab stop).
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Run;pose proof(YP _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- split;[unfold Yo;rewrite(f_equal snd Data:globals t=globals s);exact Hp|left;exact(YciJ _ _ _ _ _ R Data Dom)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YciJ _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcLG entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YrV u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.Qui.Ybpx u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm & Slot & Live).
assert(Om:Ya6G mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
split;[unfold Yo;rewrite(f_equal snd All:globals t=globals mid),Gm;exact Hu|right].
apply(YjPS _ _ _ _ _ Om All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Write)as(_ & _ & Bm & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End QLH.

Module QjX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Import Qan Qcs.
Import Qd4 QkP Qaw QbL Qba Qah QaN Qai QcL Qax Qiq Qf9 QbG.
Import QGp.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import words.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk.
Import Qui.
Import Qd4 Qbk6 Qbk7 Qx0 Qtl Qah.
Import QaCc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcF Qan.
Definition block_prefix_frame {F}(s t:state 64 F)(hp:word 64):=
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\memaddrs t=memaddrs s /\be t=be s /\older_words s t hp.
Lemma sponge_prefix_frame {F}(s t:state 64 F)limit hp:
block_prefix_frame s t hp ->w2n limit<=w2n hp ->Ycw s limit ->Ycw t limit.
Proof.
intros(G & Dom & End & Mem)Fit L;apply(Yqm s t limit limit L(N.le_refl _)G Dom).
intros a Low High;apply Mem;[assert(88<=w2n YF)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem YtK {F}(start s t:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists base,Yo s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base) /\block_prefix_frame s t base.
Proof.
intros M B Site U P Time Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Arenas:Y7 s).
{ refine(YkX fresh_tx_site start s Qc1.fresh_tx_call lower(proj1 fresh_call_visible)fresh_tx_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(base & fp & sp & Ptr & Ord);pose proof(proj1 Ptr)as Hp.
destruct(fresh_tx_site_heap start s Qc1.fresh_tx_call M B eq_refl Site)as(other & H & Low & Fit & Al).
change(Yo s base)in Hp;unfold Yo in H;rewrite Hp in H;injection H as <-.
pose proof Run as Whole.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & z & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YcSU en z base v Ms Hp(conj Low Fit)Exec)as(Ts & _)end.
exists base;split;[exact Hp|split;[exact Ts|]].
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- exact(Yao _ _(proj2(proj2 fresh_call_visible)) (Qc1.fresh_tx_call,s) (proj1 Ms) (proj1(proj2 fresh_call_visible))_ _ Whole).
- intros a Lo End;lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbHh en z v a Ms Exec base fp sp Ptr Ord End)as(h & _ & _ & _ & Keep);exact Keep end.
Qed.
Lemma YetP {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YMe start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yao(strlit "bs")setter_member(proj1(YaMv _(or_intror eq_refl))) (YdR 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(YfSU mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
End QjX.

Module Q4H.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp Q16.

Import QjX QcF Qan.
Import Q3m QjW Qaat.
Lemma YdjS {F}(s t u:state 64 F)hp:
block_prefix_frame s t hp ->block_prefix_frame t u hp ->block_prefix_frame s u hp.
Proof.
intros(G & D & B & M)(G' & D' & B' & M');split;[congruence|split;[congruence|split;[congruence|intros a Lo Hi;rewrite M' by assumption;apply M;assumption]]].
Qed.
Lemma Yc2f {F}(s t:state 64 F)owner cap bs tab owns:
block_prefix_frame s t owner ->w2n cap<=w2n owner ->Yxu s cap bs tab owns ->Yxu t cap bs tab owns.
Proof.
intros(G & D & B & M)Bound Rows;pose proof Rows as(_ & _ & Floor & _).
apply(YbUL s t cap bs tab owns Rows G D B);intros a L H;apply M;[assert(88<=w2n YF)by(vm_compute;discriminate);lia|lia].
Qed.
Theorem Yd24 {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdR 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
Yo sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
assert(At:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YtK start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(Ydvy start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(YetP start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YdjS sys mid second base FreshKeep F1)).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(YdjS sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(Yao(strlit "bs")setter_member(proj1(YaMv _(or_intror eq_refl))) (YdR 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(YdEl second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End Q4H.

Module Qp5.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.


Lemma Ydj0 {F}(s t:state 64 F)hp bs tab owns:
Yxu s hp bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs+72<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yxu t hp bs tab owns.
Proof.
intros(B & (D & Slot) & Floor & Gap & Fit & Sep & Shape)G Dom Byte Keep.
split;[rewrite G;exact B|split;[split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Sep|]]]].
destruct Shape as[Empty|Live].
- left;apply(YMd s t hp hp tab _ _ _ Empty(N.le_refl _)Dom).
intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;apply(YgxW s t tab hp _ Live Dom Byte);intros;apply Keep;lia.
Qed.
End Qp5.

Module QPr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QZ QaF QaJ QaY QaB Qp5 QU QaaL QjW Qae.
Open Scope N_scope.
Local Opaque evaluate.
Definition Ybnw(off:N):exp 64:=Op Add[Var Global(strlit "bs");panLang.Const(n2w off)].
Definition YbB9(p:prog 64):=forall F(s t:state 64 F)bs offset a,
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")offset ->
w2n bs+72<=w2n a ->evaluate(p,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\ memory t a=memory s a.
Lemma YeaE off e:off<72 ->
(forall F(s:state 64 F)offset,Ya s(strlit "offset")offset -> exists w,eval s e=Some(ValWord w)) ->
YbB9(panLang.Store(Ybnw off)e).
Proof.
intros Bound Scalar F s t bs offset a B O Room Run.
assert(A:eval s(Ybnw off)=Some(ValWord(bs+n2w off)%w)).
{ cbn[Ybnw eval extra.OPT_MMAP];rewrite B;change(Some(ValWord(bs+(n2w off+n2w 0))%w)=Some(ValWord(bs+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Scalar _ s offset O)as(w & V).
destruct(Ybi _ _ _ _ Run)as[L G];split;[exact G|split;[exact L|]].
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(w2n_lt a);lia);lia.
Qed.
Lemma Yfqe g p q:YbB9 p ->YbB9 q ->YbB9(If g p q).
Proof.
intros P Q F s t bs off a B O Room Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YhCh p q:YbB9 p ->YbB9 q ->YbB9(Seq p q).
Proof.
intros P Q F s t bs off a B O Room Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y).
destruct(P _ s u bs off a B O Room X)as(G & L & M).
destruct(Q _ u t bs off a ltac:(rewrite G;exact B)ltac:(unfold Ya;rewrite L;exact O)Room Y)as(H & J & K).
split;[congruence|split;congruence].
Qed.
Definition YcfA:=match Yh guestFn_track_ancestor_access with Seq p _=>p|_=>Skip end.
Lemma YhB9:YbB9 YcfA.
Proof.
apply Yfqe;[apply YhCh|apply Yfqe].
- apply(YeaE 56);[reflexivity|intros;eexists;reflexivity].
- apply(YeaE 64);[reflexivity|intros;eexists;eassumption].
- apply(YeaE 64);[reflexivity|intros;eexists;eassumption].
- intros F s t bs offset a B O Room Run;rewrite evaluate_eqn in Run;injection Run as <-;auto.
Qed.
Lemma YbTP {F}(s t:state 64 F)bs off a v:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya s(strlit "offset")off ->
w2n bs+72<=w2n a ->evaluate(Yh guestFn_track_ancestor_access,s)=(Some(panSem.Return v),t) ->
globals t=globals s /\ memory t a=memory s a.
Proof.
intros B O Room Run.
destruct(YaB YcfA(panLang.Return(panLang.Const(n2w 0)))s t v eq_refl Run)as(u & Stores & Tail).
destruct(YhB9 _ s u bs off a B O Room Stores)as(G & L & M).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _ <-;auto.
Qed.
Import Qad.
End QPr.

Module QaCd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qac QaM QJ Qat QN Qaf QdV QaB Qn4 Qir Qaa QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaS QapB Qev Qae Qad QiH QvR QG Qdy QaZ QbD Qdb QbB Qbs QaC.
Local Abbreviation system_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QGp.

Import QBs.
Import QasI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YboZ:=match checked_body with Seq _ p=>p|_=>Skip end.
Definition YQe:=match YboZ with DecCall _ _ _ _ p=>p|_=>Skip end.
Definition Yafr:=[seq_second;binding_tail].
Theorem YhZV {F}(start sys wrapper:state 64 F):
code start=Yi ->reached QG.entry_call start checked_body sys ->follows_route YbeW checked_body sys YXD wrapper ->
exists mid ex ef target ev mark after,
reached QG.entry_call start checked_body sys /\follows_route(seq_second::binding_tail::Yafr)checked_body sys YXD wrapper /\evaluate(Qn4.fresh_tx_call,sys)=(None,mid) /\
Yl ex=Yl mid /\evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) /\
Ya sys(strlit "target")target /\Ya mark(strlit "addr")target /\Yl mark=Yl mid /\evaluate(YdR 8 "addr",mark)=(None,after) /\
reached checked_body sys(Ymp(Yh guestFn_get_account_optional))after /\
exists result value,evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\clock wrapper<=clock result /\
exists lookup codefin cv,reached checked_body sys(Yh guestFn_get_code)lookup /\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target /\
(exists ready,reached checked_body sys YQe ready /\follows_route Yafr YQe ready YXD wrapper /\Yl ready=Yl codefin) /\
(forall low,mapped ex ->YaG low(globals ex) ->YaG low(globals lookup)) /\
(forall hp limit bs tab,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->w2n limit<=w2n hp ->YDP result limit bs tab ->
exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\YDP lookup limit bs tab) /\
(forall hp,mapped ex ->Yo result hp ->w2n hp<=w2n Yy ->exists next,Yo lookup next /\w2n hp<=w2n next<=w2n Yy /\FLOOKUP(globals lookup)(strlit "ts")=FLOOKUP(globals result)(strlit "ts") /\memaddrs lookup=memaddrs result /\be lookup=be result /\(forall a,w2n a+8<=w2n hp ->memory lookup a=memory result a)) /\
forall hp owner tab stop,mapped ex ->Yo ex hp ->w2n hp<=w2n Yy ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->YrV result owner tab stop ->YrV lookup owner tab stop.
Proof.
intros C At Steps.
pose proof Steps as Origin.
change(follows_route(seq_second::binding_tail::Yafr)
(Seq Qn4.fresh_tx_call YboZ)sys YXD wrapper)in Steps.
destruct Steps as(b & mid & [= <-] & First & q & z & [= <-] & Binding & Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked_body sys)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YQe)
mid YQe z)in Binding.
assert(Cm:code mid=Yi)by(lazymatch goal with E:evaluate(_,sys)=(None,mid) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)(YN _ _ C _ _ At))end).
assert(Decl:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as EntryCall;destruct E as(vs & Args & L & Tick)end.
all:cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[target_arg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
all:unfold lookup_code in L;rewrite Cm,Decl in L;destruct(_ && _)%bool eqn:Shapes in L;[|discriminate L].
- injection L as Eq _ _;discriminate Eq.
- injection L as Eq Loc _;subst.
apply andb_true_iff in Shapes as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye4 target_arg(eq_sym Value))as[target ->].
lazymatch goal with E:evaluate(_,?entry)=(Some(panSem.Return ?v),?fin) |- _=>
assert(ExtPath:reached checked_body sys(Yh guestFn_ext_code_of)entry)by(eapply reached_child;[exact MidPath|eapply bound_run;exact EntryCall]);
destruct(Ybrp _ entry entry fin target v(reached_root _ _)Cm eq_refl E)as(mark & after & result & suffixVal & lookup & codefin & cv & K & Same & Mark & LocalSuffix & Tail & LookupVisit & CodeRun & CodeKey & ExitFrame & Credit & Slice & Memory & Carry);
pose proof(Yn _ _ _ _ _ _ ExtPath LocalSuffix)as Suffix;
change(evaluate(Yh guestFn_ext_code_of,entry)=(Some(panSem.Return v),fin))in E;
pose proof(YBe _ _ _ _ LocalSuffix)as Time;rewrite E,Tail in Time;cbn[snd]in Time;
pose proof(YaaC _ _ _ _ _ Rest)as AtWrapper;change(clock wrapper<=clock fin)in AtWrapper;
exists mid,entry,fin,target,v,mark,after end.
assert(Tgt:Ya sys(strlit "target")target).
{ lazymatch goal with Fresh:evaluate(_,sys)=(None,mid) |- _=>
destruct(YcW sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names)end.
change(FLOOKUP(locals mid)(strlit "target")=Some(ValWord target))in Arg;unfold Ya;rewrite Names in Arg;exact Arg. }
repeat split;try reflexivity;try assumption;exists result,suffixVal;split;[exact Tail|split;[lia|]].
exists lookup,codefin,cv;split;[exact(Yn _ _ _ _ _ _ ExtPath LookupVisit)|split;[exact CodeRun|split;[exact CodeKey|split;[|exact(conj Credit(conj Slice(conj Memory Carry)))]]]].
lazymatch type of Rest with follows_route _ _ ?ready _ _=>exists ready end.
split;[eapply reached_child;[exact MidPath|exact Binding]|split;[exact Rest|exact ExitFrame]].
Qed.
End QaCd.

Module QPd.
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
Import Qh6 QkA QkP Qc1 QdD Qaf Qaw.
Import QGp QcF.
Import QbM8.
Definition YOD {F}(s:state 64 F)(owner tab stop ct ce:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yaj s owner 8 tab /\
w2n owner+72<=w2n tab /\w2n tab+88<=w2n ct /\w2n ct+88<=w2n ce /\w2n ce<=w2n stop /\
YHO s stop tab 20 24(YcHK ct ce).
Lemma YbkQ {F}(s t:state 64 F)owner tab stop ct ce:
YOD s owner tab stop ct ce ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n owner<=w2n a ->w2n a+8<=w2n stop ->(w2n a+8<=w2n ct \/w2n ce<=w2n a) ->memory t a=memory s a) ->
YOD t owner tab stop ct ce.
Proof.
intros(Ts & Slot & O & T & C & H & ks & ns & ord & half & pos & next & Ex & Ready & Count & Twice & Min & Ak & An & Ao & End)G Dom Byte Same.
split;[rewrite G;exact Ts|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite Same;[exact(proj2 Slot)| | |left];rewrite Yq by(pose proof(w2n_lt stop);lia);lia].
- split;[exact O|split;[exact T|split;[exact C|split;[exact H|]]]].
exists ks,ns,ord,half,pos,next;split;[exact Ex|split;[|auto 8]].
apply(YaHm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Count)Ak eq_refl ltac:(unfold YkQ;lia)Dom Byte).
intros seg len a Member(Lo & Hi).
pose proof Ready as((Lay & _) & _);pose proof(table_segments_fit s tab ks ns ord pos 20 24(2*half)stop Lay End seg len Member)as Fits.
pose proof Lay as((NF & NE & _) & KF & KE & _).
destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;try lia;destruct Ex as[Before|After];first[left;lia|right;lia].
Qed.
End QPd.

Module QI8.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Theorem YeAA input ctxt s0 k st key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->List.In key Ytp ->YgtE st key.
Proof.
intros D start Site Member.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ylj3 start _ _ _ key M(Yad _ _ _ D)Member E Run).
Qed.
Theorem Y7Y input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Ya sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaSc start sys ptr C Root Ptr)as(key & Member & Target).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YeAA input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(YN _ _ C _ _ Visit)as Cs;destruct(YcDg key Member)as(Stable & _ & Kept & _).
rewrite(proj2(Yam _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
End QI8.

Module Qzu.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qcf9 Qaz Qby.
Theorem YIw input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
exists buf,FLOOKUP(globals st)sk_key=Some(ValWord buf) /\Ycw st buf.


Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(Yfao _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run)as(owner & lo & buf & G & Buf & Low & tab & stop & First & (Slot & Foot & Empty) & High & _).
destruct(YhaG start _ _ _ M(Yad _ _ _ D)E Run)as(bs & Bs & Sb);rewrite G in Bs;injection Bs as <-.
exists buf;split;[exact Buf|exists owner,tab;split;[exact G|split;[exact Slot|split;[exact Sb|split;[lia|split;[lia|]]]]]].
destruct(YdaE _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run)as(bs & Bg & K);rewrite G in Bg;injection Bg as <-;rewrite Buf in K;injection K as Eq.
assert(T:YyJ last buf tab 20 24 YzC)by(apply(YMd _ _ _ buf _ _ _ _ Empty High eq_refl);reflexivity).
split;[exact T|rewrite <-Eq;split;[lia|exact T]].
Qed.
Import Qfl QaU Qbk Qez QbB.
End Qzu.

Module QbWH.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qaz.
Definition installed_key_address {F}(s:state 64 F):=
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)).
Theorem initialized_block_key_address input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->installed_key_address st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YdaE _ _ _(path_mapped _ _ _ _ M E) (YaOQ input ctxt s0 k D _ E)Run).
Qed.
Import QI8 Qzu Qrw QcF.
Theorem Yjea input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YIw input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(Y7Y input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(Yhfx start sys M(Yad _ _ _ D)Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as <-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End QbWH.

Module QbWI.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Q4r QdV.
Theorem Yg22 {F}(s t:state 64 F)owner tab hp key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yaj s owner 8 tab ->
88<=w2n owner ->w2n owner+72<=w2n tab ->sourceBase<=w2n tab ->w2n tab+88<=w2n hp ->
YGA s hp tab 20 24 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key ->
w2n key+27<=w2n tab ->evaluate(YdR 8 "addr",s)=(None,t) ->
exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord owner) /\Yaj t owner 8 tab /\YGA t stop tab 20 24.
Proof.
intros M Bs Slot Lo Gap Base Fit Live Hp Ah Hi Key Older Run.
destruct(YkP s t _ _ owner tab key(proj1 M)Bs Slot Key Run)as(en & fin & v & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Hp).
change(YGA(Yl s)hp tab 20 24)in Live;rewrite <-Entry in Live.
assert(Qe:forall ks ns ord cap pos next,YxL en tab ks ns ord 20 24 cap pos next ->Yoi tab hp ks ns ord cap 24 key 20).
{ apply(YdIq en hp tab key Older ltac:(lia)). }
destruct(YgbO en fin tab hp key(Word(n2w 1))v 20 24 3 Live He Ah Hi Base ltac:(unfold YkQ;lia)eq_refl Qe Me T K V Body)as(stop & Stop & As_ & Limits & Lf).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact Stop|split;[exact As_|split;[exact Limits|]]].
split.
- rewrite(Yao(strlit "ts")setter_member(proj1(YaMv _(or_introl eq_refl))) (YdR 8 "addr",s)(proj1 M)eq_refl _ _ Run);exact Bs.
- split;[|change(YGA(Yl t)stop tab 20 24);rewrite Exit;exact Lf].
destruct Slot as(D & Cell);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj in *;rewrite <-Cell;change(memory(Yl t)(owner+n2w 8)%w=memory(Yl s)(owner+n2w 8)%w);rewrite Exit,<-Entry.
destruct Live as(ks & ns & ord & half & pos & next & Ready & Range & Count & Min & _ & _ & _ & End);pose proof Ready as((Lay & _) & _);pose proof Lay as((Nlow & Nend & _) & Klow & Kend & _).
refine(YatJ en fin tab ks ns ord pos 20 24(2*half)next hp key(n2w 1)v owner 72 Me He ltac:(lia)Hi ltac:(lia)T K V _ Lo ltac:(lia)ltac:(lia)_ Body _ _).
+ right;split;[unfold YkQ;lia|split;[exact Ready|repeat split;intros;lia]].
+ unfold Ynz,YS;repeat split;lia.
+ unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbWI.

Module Qa5g.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat.
Definition YdNQ(prior:word 64->N->Prop)(owner hp b:word 64)(n:N):=
prior b n \/YfvF owner hp b n.
Lemma Yki2 {F}(s:state 64 F)owner hp bs tab prior:
Yxu s owner bs tab prior ->
Yxu s owner bs tab(YdNQ prior owner hp).
Proof.
intros(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split]]]]].
- intros b n[P|(_ & _ & Above & _)];[exact(Apart b n P)|right;lia].
- destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
+ left;exists ks,ns,ord,half;repeat(split;[assumption|]).
intros b n[P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Lay as((_ & NE & _) & _ & KE & _);unfold Ynz;repeat split;right;lia.
+ right;exists ks,ns,ord,half,pos,next;split;[|repeat(split;[assumption|]);assumption].
intros b n[P|(_ & _ & Above & _)];[exact(Sep b n P)|].
pose proof Ready as((Lay & _) & _);pose proof Lay as((_ & NE & _) & _ & KE & _);unfold Ynz;repeat split;right;lia.
Qed.
End Qa5g.

Module Q5C.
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
Lemma Ydts {F}(s t:state 64 F)row name owner tab stop key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->YzJ s owner tab stop row ->
Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
YdA s t(w2n tab) (w2n stop-w2n tab).
Proof.
intros M G(Slot & Fit & Empty)Key Run.
destruct(YkP s t _ _ owner tab key(proj1 M)G Slot Key Run)as(en & fin & rv & T & K & V & Entry & Call & Exit).
change(YyJ(Yl s)stop tab(record_key_size row)(record_stride row)YzC)in Empty;rewrite <-Entry in Empty.
destruct Empty as(ks & ns & ord & half & Lay & Head & Zero & Min & Ak & An & Ao & End & _).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
intros a Where;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
refine(Ya3V en fin tab(n2w 1)_ _ ks ns ord(n2w 0)(2*half)_ rv Me T V Zero Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay Call a _).
destruct Where;[left|right];lia.
Qed.
Lemma YeOc {F}(s t:state 64 F)hp bs bt owns buf:
Yxu s hp bs bt owns ->owns buf 64 ->Yx t=Yx s ->
memaddrs t=memaddrs s ->be t=be s ->Yxu t hp bs bt owns.
Proof. intros L Buf Data D End;injection Data as Mem Gl;apply(YeOb s t hp bs bt owns buf 64 L Buf);try assumption;[rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity]. Qed.
Theorem YgxH {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
Yxu s limit bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yxu t limit bs bt owns.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout OwnBuf OwnTab Run;pose proof(YP _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(YeOc s t limit bs bt owns buf Layout OwnBuf Data Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YeOc s en limit bs bt owns buf Layout OwnBuf Before De Be)as Le.
pose proof(YciJ _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YjZr entry z limit bs bt owns buf(ValWord key)Le OwnBuf Me Sk ltac:(pose proof(w2n_lt tab);lia)Make)as Lz;
pose proof(YcLG entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz & _)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YrV u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.Qui.Ybpx u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm & Slot & Live).
change(Yxu u limit bs bt owns)in Lz.
assert(Fr:=Ydts u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:Yxu mid limit bs bt owns)by(apply(YeOb u mid limit bs bt owns tab(w2n stop-w2n tab)Lz OwnTab);[rewrite Gm;reflexivity|exact Dm|exact Bm|exact Fr]).
assert(Om:Ya6G mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(YeOc mid t limit bs bt owns buf Lm OwnBuf All);[now rewrite(proj2 Mt),(proj2 Mm)|].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
Theorem YjZn {F}(s t:state 64 F)hp owner tab stop buf ret bs bt owns:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
Yxu s hp bs bt owns ->owns buf 64 ->owns tab(w2n stop-w2n tab) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
Yxu t hp bs bt owns.
Proof. exact(YgxH s t hp owner tab stop buf ret bs bt owns hp). Qed.
End Q5C.

Module Qao9.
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
Theorem YhxS {F}(s t:state 64 F)hp owner tab stop buf ret addr limit:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
YOD s owner addr limit tab stop ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
YOD t owner addr limit tab stop.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor Layout Run;pose proof(YP _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply(YbkQ s t owner addr limit tab stop Layout);[now rewrite(f_equal snd Data:globals t=globals s)|exact Dom|exact Byte|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
assert(Le:YOD en owner addr limit tab stop)by(apply(YbkQ s en owner addr limit tab stop Layout);[now rewrite(f_equal snd Before:globals en=globals s)|exact De|exact Be|intros;now rewrite(f_equal fst Before:memory en=memory s)]).
pose proof(YciJ _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcLG entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz & Around);
assert(Lz:YOD z owner addr limit tab stop)by(apply(YbkQ entry z owner addr limit tab stop Le);[now rewrite Gz|exact(proj1(evaluate_invariants _ _ _ _ Make))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))|intros;apply Around;right;lia])end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YrV u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.Qui.Ybpx u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm & Slot & Live).
change(YOD u owner addr limit tab stop)in Lz.
assert(Fr:=Ydts u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
destruct(evaluate_invariants _ _ _ _ Write)as(Dm & _ & Bm & _).
assert(Lm:YOD mid owner addr limit tab stop).
{ apply(YbkQ u mid owner addr limit tab stop Lz);[now rewrite Gm|exact Dm|exact Bm|].
pose proof(proj1(proj2 Row))as Fit;intros a _ _ W;apply Fr;destruct W;[left|right];lia. }
assert(Om:Ya6G mid owner tab stop)by(split;[rewrite Gm;exact Ts|exact(conj Slot Live)]).
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
apply(YbkQ mid t owner addr limit tab stop Lm);[now rewrite(f_equal snd All:globals t=globals mid)|now rewrite(proj2 Mt),(proj2 Mm)| |intros;now rewrite(f_equal fst All:memory t=memory mid)].
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Bt & _).
destruct(evaluate_invariants _ _ _ _ Make)as(_ & _ & Bz & _).
rewrite Bt,Bm;change(be s=be z);rewrite Bz;change(be s=be en).
clear -At;induction At;[reflexivity|];rewrite IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(eq_sym(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))))end.
Qed.
End Qao9.

Module Qavj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN5 QO2 Qbv QJ Qaf QQ QN QT QG.
Definition Yet0 f:=bool_decide(f=strlit "sk_make") || bool_decide(f=strlit "key_to_nibbles").
Definition Yf6U f:=account_writer f &&negb(Yet0 f).
Import QbU Qao Qab Qbw Qi9 Qbt QU Qam Qbv Qag.
End Qavj.

Module QfN.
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
Import QhN Qcv Qbe Qev QN5 QbU Qd1 Qbv Qao Qaf Qag Qbw Qah Qjb.
Definition YbSN f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Yd5G f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check:YeM Yk6(call_frame_check YbSN Yd5G 16 16)after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlTr:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yq1 f:=existsb(fun g=>bool_decide(f=g))YlTr.
Example witness_ts_check:forallb(Qah.entry_ok(strlit "ts")Yq1)(functions guestAst)=true /\keeps_key(strlit "ts")Yq1 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yfj0 {F}(s:state 64 F)(a:word 64):=
(forall p f args,YbSN f=true ->YJ p f args ->
YcC after_block_read s(Yl7 a(memory s a))p f args) /\
(forall p st f args b ls rt,reached after_block_read s p st ->YJ p f args ->Yd5G f=true ->
QJ.entry_call st f args b ls rt ->YeI b(set_locals ls(dec_clock st))a).
Lemma YjH {F}(s t:state 64 F)a rv:code s=Yi ->Yfj0 s a ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem & Spatial)Run.
assert(P:YdX after_block_read s(Yl7 a(memory s a))after_block_read).
{ apply(YxF after_block_read s(Yl7 a(memory s a)) (Yws a(memory s a))Yk6(call_frame_check YbSN Yd5G 16 16));[| |exact witness_row_check].
- intros q Pure u o z Site In E _;apply(Yws a(memory s a)u z);[|exact In].
exact(Ydf _(@YgZ F)q Pure u z o(YN _ _ C _ _ Site)E).
- intros p f args Good Here;exact(Yehg YbSN Yd5G 16 after_block_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.
Theorem Yh5D {F}(s t:state 64 F)owner tab stop rv:
mapped s ->YrV s owner tab stop ->
(forall a,(a=(owner+n2w 40)%w \/exists off,off<=80 /\a=(tab+n2w off)%w) ->Yfj0 s a) ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->YrV t owner tab stop.
Proof.
intros M(Ts & (D & Handle) & Fit & Empty)Sites Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
split;[rewrite(Yao(strlit "ts")Yq1(proj1 witness_ts_check) (after_block_read,s) (proj1 M) (proj2 witness_ts_check)_ _ Run);exact Ts|].
split;[split;[rewrite Dom;exact D|change(memory t(owner+n2w 40)%w=panSem.Word tab);rewrite(YjH s t _ rv(proj1 M)(Sites _(or_introl eq_refl))Run);exact Handle]|split;[exact Fit|]].
apply(YMd s t stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Bound;exact(YjH s t _ rv(proj1 M)(Sites _(or_intror(ex_intro _ off(conj Bound eq_refl))))Run).
Qed.
End QfN.

Module QA8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Definition Ya63 name n tail:=DecCall name One(strlit "alloc")[Const(n2w n)]tail:prog 64.
End QA8.

Module QtD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbw QbU QaL Qax Qjb Qo2 Qaf QdF QiW Qfo Qt4.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qh3 Qch QfT QcT Qao QU.
Import Qt2 Qlh Qda Qg0 Qvc Qad Qae QQ Qab QZ.
Local Abbreviation deploy := (Yh guestFn_account_deployable).
Local Abbreviation setter := (Yh guestFn_htab_set).
Definition YbdP args:=Y8b Ysz args || Y8b block_reads args.
Definition YfZK(p:prog 64):=match p with
|Call _ f args | DecCall _ _ f args _ =>YJk f && negb(YbdP args)
|_=>false end.
Definition Yiqk:=Eval vm_compute in grow_preparation 14[strlit "account_deployable"].
Definition YcNY f:=existsb(fun g=>bool_decide(f=g))Yiqk.
Example deploy_set_sites_checked:
forallb(YaE YfZK YcNY)(functions guestAst)=true /\
excludes_site YfZK YcNY deploy=true.
Proof. vm_compute;split;reflexivity. Qed.
End QtD.

Module QBn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import Qiq QvL QA8 QA5 QcL Qai QbG Qbt Qct Qaw.



Example decoder_call_writers:forallb(YaE YGl YlE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_setup:forallb(YaE YGl Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_call_allocations:forallb(YaE YGl Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QBn.

Module Qdlv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QaL QsL QaK0 Qav QJW Q9L QhD Qc7 QaV Qj6 QtS Qpp QavI Qbv Qaw.
Import QDr QSS QbM4 Qcp5 Qbr Qww QpH.
Theorem YfM3 {F}(s t:state 64 F)f args b ls sh r hp fp sp:
List.In f YbXr ->mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\ YabU s t(w2n hp).
Proof.
intros In M Ptr Ord(vs & Args & L & Tick)Run Flow;rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;
exact(Yb9W 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _ In)_ _ _ _ L en t ex(proj1 M)Run). }
assert(F0:QsL.framed en en hp fp sp)by(split;[exact M|split;[exact Ord|split;[exact Ptr|split;[split;[reflexivity|split;[reflexivity|intros;reflexivity]]|intros a Bound;reflexivity]]]]).
destruct In as[<-|[<-|[<-|[]]]].
- destruct(YaOc vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbK in Ord;lia]].
- destruct(YXO vs b ls sh L en en t hp fp sp v F0 Run)as(_ & O & P & (Dom & Endian & Low) & Hi);exists hp;split;[exact P|split;[exact O|split;[lia|]]];split;[exact Dom|split;[exact Endian|intros a Below;apply Low;unfold YbK in Ord;lia]].
- assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
assert(Ls:lookup_code(code s)(strlit "rlp_list_to_slices")vs=Some(b,(ls,sh)))by(rewrite(proj1 M);exact L).
pose proof(Qam.Yai s _ _ _ _ _ _ _ _(proj1 M)Fn Ls)as ->.
destruct(YazW en t hp fp sp v M Ptr Ord Run)as(count & _ & _ & Inc & P & O & Low & Hi);eexists;split;[exact P|split;[exact O|split;[|exact Low]]];lia.
Qed.
Lemma YhXD {F}(s t:state 64 F)hp fp sp r:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YauR,s)=(r,t) ->YaU r ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\ YabU s t(w2n hp).
Proof.
intros M Ptr Ord E Flow;pose proof(proj1 M)as C.
unfold YauR,YbVE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as <- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[|contradiction].
exact(YfM3 s z _ _ b ls sh _ hp fp sp(or_introl eq_refl)M Ptr Ord
(ex_intro _ vs(conj A(conj L Zero)))Body Logic.I).
- destruct(bool_decide _)in E.
+ destruct(FLOOKUP _ _)in E;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
exfalso;eapply YcP3;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+ injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(Yb9W 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
End Qdlv.

Module Qdlw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qzm Qagq.
Import Qww QajP Qas6 QDf Qjb Qbz QfD.
Import asm.
Import panLang.

Import Qab.
Import QcTN QcCl Qa9i Qas6 QZ.
Import Qavr.
Theorem YhNZ {F}(start s u:state 64 F)p xs b ls rt q out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")xs ->QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
Ya(set_locals ls(dec_clock s))YIe out ->
reached b(set_locals ls(dec_clock s))q u ->YaB7 q=true ->
exists x len,code x=Yi /\reached Ya2e x q u /\Ya x YIe out /\w2n out+56<=scratchStart /\
eval x Yal5=Some(ValWord len) /\ w2n len<=32.
Proof.
intros M Base At Here Enter Output Visit Mark;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(Ygf1 en u q C Visit Mark)as(st & z & Region & Guard & Tail).
pose proof(YN _ en C _ _ Region)as Cs;destruct(Ygsz st z Cs Guard)as(-> & len & Len & Fit).
destruct scan_prefix_shape as(Shape & Clear & Reset & End);rewrite Shape in Tail.
assert(ClearAt:reached decoder_body en YaAk st).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[exact Region|];rewrite(proj1(proj2(proj2 guard_shape))),Shape;apply seq_right_run,Guard. }
destruct(YdAP start s st p xs decoder_body ls rt YaAk M Base At Here Enter ClearAt eq_refl)as(out' & Out & Ext).
assert(EntryOut:Ya st YIe out)by(unfold Ya;rewrite(YemX en st YaAk C ClearAt eq_refl);exact Output).
unfold Ya in EntryOut,Out;rewrite EntryOut in Out;injection Out as <-.
destruct(YdCH _ _ _ _ _ Cs Clear Tail Mark)as(mid & Z & After).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Z)Cs)as Cm.
destruct(YdCH _ _ _ _ _ Cm Reset After Mark)as(x & Init & Last).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Init)Cm)as Cx.
assert(Scan:reached Ya2e x q u).
{ destruct(Ya5 _ _ _ _ Last)as[(Eq & _)|(a & y & Edge & More)].
{ rewrite <-Eq in Mark;discriminate Mark. }
inversion Edge;subst;[exact More|].
match goal with E:evaluate(Ya2e,_)=_ |- _=>pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)Cx)as Cy end.
pose proof(YaT _ _ no_nested_lane YcIc y _ _ Cy End More);congruence. }
assert(Keep:forall k,k=YIe \/k=strlit "f1" -> FLOOKUP(locals x)k=FLOOKUP(locals st)k).
{ intros k Name;assert(Bind:framed k Ycf5=true /\framed k YaAk=true)by(destruct Name as[->| ->];vm_compute;split;reflexivity).
rewrite(Ybl k Ycf5(proj1 Bind)mid x None Init Logic.I);exact(Ybl k YaAk(proj2 Bind)st mid None Z Logic.I). }
exists x,len;split;[exact Cx|];split;[exact Scan|split;[unfold Ya;rewrite Keep by(left;reflexivity);exact EntryOut|]].
split;[exact Ext|split;[rewrite(YeWq st x(Keep _(or_intror eq_refl)));exact Len|exact Fit]].
Qed.
Lemma YjnU {F}(s t:state 64 F)e out len i dst:
code s=Yi ->Ya s YIe out ->w2n out+56<=scratchStart ->
eval s Yal5=Some(ValWord len) ->Ya s(strlit "i")i ->w2n i<w2n len ->w2n len<=32 ->
reached scan_body s(Store(Var Local(strlit "lp"))e)t ->eval t(Var Local(strlit "lp"))=Some(ValWord dst) ->
w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
Proof.
intros C Out Ext Len I Active Bound At Read;destruct decoder_scan_shape as(_ & Body & _ & _ & End).
rewrite Body in At.
destruct(YdCG _ _ _ _ _ _ _ At eq_refl)as(pos & Pos & Mid).
rewrite(YgEw s len i Len I)in Pos;injection Pos as <-.
set(pos:=((len-n2w 1)-i)%w);set(mid:=set_var(strlit "pos")(ValWord pos)s)in *.
assert(O:Ya mid YIe out)by(unfold mid,YIe,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(P:Ya mid(strlit "pos")pos)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCG _ _ _ _ _ _ _ Mid eq_refl)as(lp & Lp & Seq).
change(eval mid YcVC=Some lp)in Lp;rewrite(Ygf2 mid out pos O P)in Lp;injection Lp as <-.
set(ptr:=(out+n2w(8+(w2n pos/8)*8))%w);set(entry:=set_var(strlit "lp")(ValWord ptr)mid)in *.
assert(Ptr:Ya entry(strlit "lp")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Put:exists rhs,Yc3c=Store(Var Local(strlit "lp"))rhs)by(eexists;reflexivity).
assert(Same:t=entry).
{ destruct(Ya5 _ _ _ _ Seq)as[(Bad & _)|(a & z & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ More)as[(_ & Eq)|(a & z & Bad & _)];[symmetry;exact Eq|].
destruct Put as(rhs & Eq);rewrite Eq in Bad;inversion Bad.
- match goal with E:evaluate(Yc3c,_)=_ |- _=>
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
pose proof(YaT _ _ no_nested_lane YdHr z _ _ Cz End More);discriminate. }
subst t;change(FLOOKUP(locals entry)(strlit "lp")=Some(ValWord dst))in Read;rewrite Ptr in Read;injection Read as <-.
assert(Small:w2n pos<32)by exact(YgEu len i Active Bound).
unfold ptr;rewrite Yq by(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Ext;lia);lia.
Qed.

Theorem Yinp {F}(start s:state 64 F)p args b ls rt out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
Ya(set_locals ls(dec_clock s))YIe out ->
forall e u dst,reached b(set_locals ls(dec_clock s))(Store(Var Local(strlit "lp"))e)u ->
eval u(Var Local(strlit "lp"))=Some(ValWord dst) ->w2n out+8<=w2n dst /\ w2n dst+8<=w2n out+40.
Proof.
intros M Base At Here Enter O e u dst Visit Read.
destruct(YhNZ _ _ _ _ _ _ _ _ _ out M Base At Here Enter O Visit eq_refl)
as(x & len & Cx & Scan & Out & Ext & Len & Bound).
destruct(Yg1M x u _ out len Cx Out Len Scan eq_refl)as(entry & i & Ce & In & V & L & I & Active).
exact(YjnU entry u e out len i dst Ce V Ext L I Active Bound In Read).
Qed.
End Qdlw.

Module QBt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qat QQ QJ QG Qaa QaU Qpq Qtg QhG Qax Qp3 Qty Qao QbO QfE QeS Qad Qaf QbU Qcu.
Import QT QbB QU QiB Qf9.
Open Scope N_scope.
Local Opaque evaluate.
Import QvL Qzm QDf QDr Qjb Qbi Qav QaX QpH Qdr Qbw Qam QaJ QaP QaL.
Import asm.
Import lemmas.
Import panLang.
Import QZ Qww Qzm Qagq.
Import QbM4 Qcp5 QajP Qd1 Qcv Qab QN5 QaV Qbv Qbr QnH QhN Qbe Qag Qaw.
Import panLang.
Import QbK Qau7 Qdlv Qdlw Qs1 Qbjg Qne Qbc QSS QtS Qj6.
Definition Yb4N {F}(s:state 64 F)(a:word 64):=exists hp fp sp,YaL s hp fp sp /\ YbK hp fp sp /\w2n a+8<=w2n hp.
Lemma YgtC {F}(u z:state 64 F)a:globals z=globals u ->Yb4N u a ->Yb4N z a.
Proof. intros G(hp & fp & sp & P & O & B);exists hp,fp,sp;split;[unfold YaL in *;rewrite G;exact P|auto]. Qed.
Example memzero_evm_safe:evm_safe_callee 3(strlit "memzero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjQG {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YyV ->Yhq start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YIe out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Yb4N en addr ->
evaluate(b,en)=(r,t) ->Yaf r ->Yb4N t addr /\memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
pose proof(YN _ _(proj1 M)_ _ At)as C;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ C decoder_code Look)as ->.
set(P:=fun u:state 64 F=>Yb4N u addr /\ Yl7 addr(memory s addr)u).
assert(Same:forall u z,Yx z=Yx u ->P u ->P z).
{ intros u z E(Room & Cell);split;[exact(YgtC u z addr(f_equal snd E)Room)|exact(Yws addr(memory s addr)u z E Cell)]. }
assert(KeepOut:forall q u,reached decoder_body en q u ->Yba2 q=true ->Ya u YIe out).
{ intros q u V G;unfold Ya;rewrite(YemX en u q C V G);exact Out. }
assert(Caught:YdX decoder_body en P YauR).
{ intros u o z Visit[(hp & fp & sp & Ptr & Ord & Hi)Cell]E Good.
destruct(YhXD u z hp fp sp o(path_mapped _ en _ _ Ms Visit)Ptr Ord E Good)as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Yl7 in *;rewrite Low by lia;exact Cell]. }
assert(Keep:YdX decoder_body en P decoder_body).
{ refine(YxF decoder_body en P Same YcNH YbXq _ _ decoder_body decoder_plan).
- intros q Check;unfold YcNH in Check;apply orb_true_iff in Check as[Pure|Action].
{ intros u o z Visit Prior E _;apply(Same _ _(Ydf _(@YgZ F)_ Pure _ _ _(YN _ en C _ _ Visit)E)Prior). }
destruct q;try discriminate Action.
+ intros u o z Visit Prior E _.
assert(Sep:forall dst v,eval u e=Some(ValWord dst) ->eval u e0=Some v ->misses_words addr dst(flatten v)).
{ intros dst val D V;unfold YckG in Action;apply orb_true_iff in Action as[Fix|Dyn].
- apply existsb_exists in Fix as(i & In & Eq);apply bool_decide_spec in Eq;subst e.
destruct(YbIn start s u p args decoder_body ls rt i e0 val(proj1 M)Constants At Here Enter Visit V)as(w & ->).
rewrite(YcGn u out i(KeepOut _ _ Visit eq_refl))in D;injection D as <-.
split;[|exact Logic.I];intro Eq;apply(f_equal w2n)in Eq;pose proof(field_fits i In);rewrite Yq in Eq by lia;lia.
- apply andb_true_iff in Dyn as[Eq Scalar];apply bool_decide_spec in Eq;subst e.
destruct(YbyA e0 u val Scalar V)as(w & ->);split;[|exact Logic.I];intro Eq;subst dst.
destruct(Yinp _ _ _ _ _ _ _ out M Base At Here Enter Out _ _ _ Visit D);lia. }
unfold P,Yl7 in *;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u e)as[[[dst]| | ]|]eqn:D in E;try solve[injection E as <- <-;exact Prior].
destruct(eval u e0)as[val|]eqn:V in E;[|injection E as <- <-;exact Prior].
destruct(mem_stores _ _ _ _)as[m|]eqn:Put in E;injection E as <- <-;[|exact Prior].
split;[exact(proj1 Prior)|change(m addr=memory s addr)];rewrite(YBi _ _ _ _ _ _(Sep dst val D V)Put);exact(proj2 Prior).
+ destruct o as[[[dst|][[tag[key h]]|]]|];try discriminate Action.
all:try solve[apply bool_decide_spec in Action;rewrite Action;exact Caught].
apply orb_true_iff in Action as[Fail|Clear].
* apply bool_decide_spec in Fail;subst;intros u o z Visit Prior E Good;exfalso;exact(YcP3 u z _ o(YN _ en C _ _ Visit)E Good).
* apply bool_decide_spec in Clear;rewrite Clear.
refine(YaYm _ _ P Same None _ _ eq_refl _).

intros u body loc sh o z Visit Prior Call E Good;pose proof(YN _ en C _ _ Visit)as Cu.
destruct Call as(vals & Values & Lookup & T);rewrite Cu in Lookup.
pose proof Lookup as Saved;unfold lookup_code in Lookup;rewrite YX1 in Lookup.
cbn[Ydnk extra.OPT_MMAP]in Values;rewrite(YcGn u out 8(KeepOut _ _ Visit eq_refl))in Values;injection Values as <-.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;lazymatch type of E with evaluate(_,?st)=_=>exact(YmM 3 _ memzero_evm_safe _ _ _ _ Saved st z ex Cu E)end. }
split;[apply(YgtC u z addr);[lazymatch type of E with evaluate(_,?st)=_=>exact(YaW6 st z _ Cu E)end|exact(proj1 Prior)]|].
unfold Yl7;lazymatch type of E with evaluate(_,?st)=_=>pose proof(Ycin st z(out+n2w 8)%w 32 v eq_refl eq_refl ltac:(change(64<18446744073709551616);lia)
ltac:(rewrite Yq by lia;lia)E)as K end.
rewrite(K addr)by(left;rewrite Yq by lia;lia);exact(proj2 Prior).
- intros q f xs Name Site u body loc sh o z Visit Prior Call E Good.
unfold YbXq in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct Prior as[(hp & fp & sp & Ptr & Ord & Hi)Cell].
destruct(YfM3 u z f xs body loc sh o hp fp sp In(path_mapped _ en _ _ Ms Visit)Ptr Ord Call E Good)as(next & Pz & Oz & Inc & _ & _ & Low).
split;[exists next,fp,sp;split;[exact Pz|split;[exact Oz|lia]]|unfold Yl7 in *;rewrite Low by lia;exact Cell]. }
assert(Flow:YaU r)by(destruct r as[[| | | |v|tag err|event]|];exact GoodFlow || contradiction).
exact(Keep en _ t(reached_root _ _) (conj Arenas eq_refl)Run Flow).
Qed.

Theorem YeMi {F}(start s t:state 64 F)p args b ls rt r addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YyV ->Yhq start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YIe out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Yb4N en addr ->
evaluate(b,en)=(r,t) ->Yaf r ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run GoodFlow.
exact(proj2(YjQG start s t p args b ls rt r addr out
M Base At Here Enter Constants Out Floor Ext Arenas Run GoodFlow)).
Qed.

Theorem YeMh {F}(start s t:state 64 F)p args b ls rt ret addr out:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start p s ->
YJ p(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
(forall key,List.In key YyV ->Yhq start key) ->
let en:=set_locals ls(dec_clock s)in
Ya en YIe out ->w2n addr+8<=w2n out ->w2n out+56<=dimword 64 ->Yb4N en addr ->
evaluate(b,en)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Base At Here Enter Constants en Out Floor Ext Arenas Run.
exact(YeMi start s t p args b ls rt _ addr out M Base At Here Enter Constants Out Floor Ext Arenas Run Logic.I).
Qed.
End QBt.

Module Qaz0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Definition after_open_site:=Seq preparation prepared.
Import QbB QaK5 Q2J QAf QaN Qvm Qai QbG QQ.
Import Parameters.
Theorem Ybiz {F}(start s:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists msg,Ya s(strlit "msg")msg /\w2n msg+176<=scratchStart.
Proof.
intros M Base Prior Saved R Time;pose proof(proj1 M)as C.
destruct preparation_origins as(_ & B & D).
destruct checked_child_restore_parents as(_ & _ & _ & _ & _ & _ & _ & _ & A).
destruct(Yks _ _ _ _ _ A C R eq_refl)as(u & Ready & Step).
unfold after_open_site in Step;inversion Step;subst.
destruct(Yks _ _ _ _ _ B C Ready eq_refl)as(v & Skip & Next);unfold Y8Y in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(Yks _ _ _ _ _ D C Skip eq_refl)as(x & Open & Call).
pose proof(YN _ _ C _ _ Open)as Cx;unfold YnZ in Call;inversion Call;subst.
- exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _)end.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(Ye4 msg(eq_sym Sh))as[m ->].
assert(T:lower<clock x).
{ match goal with R:evaluate(_,set_locals _(dec_clock x))=(Some(panSem.Return _),?z) |- _=>
pose proof(evaluate_clock _ _ _ _ R)as Clock;change(clock z<=clock x-1)in Clock;change(lower<=clock z)in Time end.
match goal with H:QJ.entry_call x _ _ _ _ _ |- _=>destruct H as(_ & _ & _ & Tick);lia end. }
destruct(YbAb start x m C Open Vmsg)as(proc & Eq & Visit & Ptr & _).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Vmsg|].
apply(YbMu start proc m(lower+1)M(YQQ start(lower+1)M Base Prior Saved)ltac:(lia)Visit Ptr).
Qed.
End Qaz0.

Module QaI8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QA8 Qcp QcG QyS QcI Qdg Qd8.
Lemma YfjU {F} mark parent(wrapper u:state 64 F)q:
Ypz mark parent ->excludes_site(YhI mark(Yi6 mark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->collect_sites(Yi6 mark)after_block_read=[] ->code wrapper=Yi ->
reached after_block_read wrapper q u ->mark q=true ->
exists x,reached after_block_read wrapper parent x /\child_run parent x q u.
Proof.
intros((D & P) & Only & _)Good Off Empty C At Mark.
destruct(Ygb mark _ _ D P after_block_read wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C Visit Here)as I.
unfold YeS in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(Ya23(Yi6 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YhqD {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=Ya63 name n seq in
Ypz mark seq ->Ypz seqmark bind ->
excludes_site(YhI mark(Yi6 mark))(fun _=>true)after_block_read=true ->
excludes_site(YhI seqmark(Yi6 seqmark))(fun _=>true)after_block_read=true ->
mark after_block_read=false ->seqmark after_block_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaE allocmark Qct.writer_family)(functions guestAst)=true) ->
collect_sites(Yi6 mark)after_block_read=[] ->collect_sites(Yi6 seqmark)after_block_read=[] ->YBT after_block_read=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached after_block_read wrapper call caller ->
exists dst,Ya caller name dst /\w2n base<=w2n dst /\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(YfjU mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YfjU seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(Yo8 allocmark after_block_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,Ya63 in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,Yet in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem Yi0g {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached after_block_read wrapper YI0 caller ->
exists dst,Ya caller(strlit "h")dst /\w2n base<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
apply(YhqD wrapper caller base YI0 hash_tail(strlit "h")32 hash_site Yb0g YbHE);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YimD {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached after_block_read wrapper Yvd caller ->
exists dst,Ya caller(strlit "a")dst /\w2n base<=w2n dst /\w2n dst+56<=w2n Yy.
Proof.
apply(YhqD wrapper caller base Yvd decode_tail(strlit "a")56 YGl Ybqc YbXk);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
End QaI8.

Module QcgF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import extra.
Import Qaiz QA8 Qi9 Qbt Qam QY QN5 Qbv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QBn QbK QvL Qai QbG Qww Qs1 QfO Qtg.
Import QiN QBt QO2 Qbv QN5 Qi9 QaQ Qaj Qaz0 QfU Qaw QZ Qad Qau.
Import SourceSemantics.
Import Qxf QO2 QN5 Qbv Qah Qcl QY Qaw QaV Qaa Qqv QacV Qj6 Qao Qab.

Import QaI8 Qcp.
Example only_witness_hash:forallb(YaE YaIT YnV)(functions guestAst)=true /\excludes_site YaIT YnV after_block_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->
YJ p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_witness_hash)_ _ _ _ C(proj2 only_witness_hash)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with YaIT ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YlPH {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->
Yo en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->
w2n YF<=w2n addr ->YJ p(strlit "keccak256")args ->
YcC after_block_read en(Yl7 addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yij addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y5Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yi0g en s base(YN _ _(proj1 M)_ _ Root)Hp HiBase At)as(out & Out & Fresh & Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbQs start s YI0 M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n YF<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Yazs entry t Yc3 Yc2 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxZ,Yh8,YnM;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.
End QcgF.

Module QaI9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import extra.
Import Qaiz QA8 Qi9 Qbt Qam QY QN5 Qbv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QBn QbK QvL Qai QbG Qww Qs1 QfO Qtg.
Import QiN QBt QO2 Qbv QN5 Qi9 QaQ Qaj Qaz0 QfU Qaw QZ Qad Qau.
Import SourceSemantics.
Import Qxf QO2 QN5 Qbv Qah Qcl QY Qaw QaV Qaa Qqv QacV Qj6 Qao Qab.

Import Qcp QaI8 QcG Qd8 QcL QfO.
Theorem YlPm {F}(start wrapper s:state 64 F)base p args b ls rt:
code start=Yi ->reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yy ->reached after_block_read wrapper p s ->
YJ p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n base<=w2n dst /\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YGl p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YimD wrapper s base(YN _ _ C _ _ Wrapper)Hp Fit Within)as(dst & A & Low & End).
cbn[YJ]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.

Theorem Yfjz {F}(start wrapper s:state 64 F)base lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start after_block_read wrapper ->Yo wrapper base ->w2n base<=w2n Yy ->
reached after_block_read wrapper Yvd s ->lower<=clock s ->
exists hp fp sp,YaL s hp fp sp /\ YbK hp fp sp /\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y7 s).
{ refine(YkX YGl start s Yvd lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yo8 YGl after_block_read wrapper s Yvd(w2n base)decoder_call_allocations(YN _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h & H & L & _).
destruct A as(hp & fp & sp & V & O);destruct V as(Ptr & Fp & Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YlPk input ctxt s0 k(en last:state 64 _)base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
YJ site(strlit "decode_account_from_leaf")args ->
YcC after_block_read en(Yl7 a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(YlPm start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out & Out & Low & End).
assert(Mat:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(YwH _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yfjz start en u base lower M(Yad _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h & fp & sc & Ptr & Ord & Floor).
assert(Cell:memory t a=memory u a).
{ refine(YeMi start u t Yvd args b ls rt r a out M(Yad _ _ _ D)All Here Enter(YZB input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Yl7 in *;rewrite Cell;exact Prior.
Qed.
End QaI9.

Module Qjk.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Theorem YaBP input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->Ya12 st YaD 64.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ylj2 start _ _ _ M(Yad _ _ _ D)E Run).
Qed.
Theorem Yac9 input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p u ->Ya12 u YaD 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
End Qjk.

Module QfW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.

Import Qcp QfN Qev QcgF QaI9 QaI8 Qx0 Qah.
Lemma YlPP {F}(en s:state 64 F)p args:
code en=Yi ->reached after_block_read en p s ->YJ p(strlit "key_to_nibbles")args ->args=Ya00.
Proof.
intros C At Here;pose proof(YaT Yawm YnV(proj1 dispatch_key_arguments)
after_block_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yawm]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YNf)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma Yd5S {F}(en s:state 64 F)site args b ls rt buf addr:
code en=Yi ->reached after_block_read en site s ->YJ site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaD=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs & A & L & Tick)Buf Floor;pose proof(YlPP en s site args C At Here)as ->.
change(FLOOKUP(globals s)YNf=Some(ValWord buf))in Buf.
cbn[Ya00 extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdHz _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key:forallb(Qah.entry_ok YaD Yq1)(functions guestAst)=true /\keeps_key YaD Yq1 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem initialized_witness_word input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->Yo en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YF<=w2n a ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Yfj0 en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YbSN in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+ exact(YlPH start en base a p args(memory en a)M(Yad _ _ _ D)Root Hp Limit Room Sponge Here).
+ exact(YlPk input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yam YaD Yq1(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as K.
apply(Yd5S en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.
Theorem Ygbl input ctxt s0 k en last base nib owner tab stop lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->YrV en owner tab stop ->
Yo en base ->w2n base<=w2n Yy ->w2n owner+48<=w2n base ->w2n tab+88<=w2n base ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n owner ->w2n nib+64<=w2n tab ->
w2n YF<=w2n owner ->w2n YF<=w2n tab ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->YrV last owner tab stop.
Proof.
intros D start Root Row Hp Limit O T Nib NO NT SO ST U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yh5D en last owner tab stop result(path_mapped _ _ _ _ M Root)Row);[|exact Run].
intros a Where;apply(initialized_witness_word input ctxt s0 k en last base nib a lower result D Root Hp Limit);try assumption;
destruct Where as[->|(off & B & ->)];rewrite Yq by(pose proof(w2n_lt base);lia);lia.
Qed.
End QfW.

Module QaU7.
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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.

Import Qcp QfN Qev QcgF QaI9 QaI8 Qx0 Qah.

Local Opaque guestAst Yi.
Import QGp Q3m Q16 QfW Qcm Qc8.
Import Qth.
Import Qjk QI8 QasI Qpr Qez Qba Qfa.
Theorem Ybcw input ctxt s0 k sys ptr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->Ya sys(strlit "target")ptr ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n ptr+24<=w2n bs.
Proof.
intros D start Root Ptr;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcTS true start sys ptr C Root Ptr)as(site & caller & scope & key & rest & Visit0 & Here & Good & Arg & G).
destruct scope;[discriminate Good|];pose proof(Yc1I true key Good)as Member.
assert(Target:FLOOKUP(globals sys)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye0 Yd6 YHq YLF(Yh guestFn_process_checked_system_transaction)=false)Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YeAA input ctxt s0 k st key D Visit Member)as(bs & p & B & P & Fit).
pose proof(YN _ _ C _ _ Visit)as Cs;destruct(YcDg key Member)as(Stable & _ & Kept & _).
rewrite(proj2(Yam _ _ Stable _ _ _ _ Cs Kept From)),P in Target;injection Target as <-.
exists bs;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From));exact B|exact Fit].
Qed.
Import QPq Qcs QiO QhV.
Theorem Yehn input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
reached(Yh guestFn_process_checked_system_transaction)sys p u ->Ya12 u YaD 64.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye0 Yd6 YHq YLF(Yh guestFn_process_checked_system_transaction)=false)Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YaBP input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact Fit]].
Qed.
Theorem YfCN input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
reached(Yh guestFn_process_checked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yy ->YDP en base bs tab ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop /\w2n base<=w2n stop<=w2n Yy /\YDP t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Ce.
destruct(Yehn input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YjH en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yhk after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YfvK t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YcgE en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yao _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yao _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaU7.

Module QbR3.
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
Import Qez QaU Qc1 Qcs QdD.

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
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qaz.
Import QI8 Qzu QcF.
Import QaU7 Qrw.
Theorem YfCd {F}(start sys:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
exists buf base,Yo sys base /\w2n buf+64<=w2n base /\
forall p en,reached(Yh guestFn_process_checked_system_transaction)sys p en ->
FLOOKUP(globals en)sk_key=Some(ValWord buf).
Proof.
intros M B Root;pose proof(proj1 M)as C;destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init(eq_refl:Ye0 Yd6 YHq YLF(Yh guestFn_process_checked_system_transaction)=false)Root)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _ C _ _ Reach)as Cs.
destruct(YcUj start st M B Reach)as(buf & Buf & Floor).
assert(At:reached Yec st Qc1.fresh_tx_call sys)by(eapply reached_child;[exact From|apply seq_left_run]).
destruct(Yo8 fresh_tx_site Yec st sys Qc1.fresh_tx_call(w2n buf+64)fresh_tx_writers_exclusion Cs(proj1(proj2 initialized_tail_checked))Floor At eq_refl)as(base & Ptr & Older & Limit).
exists buf,base;split;[exact Ptr|split;[exact Older|]];intros p en Sub.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(Yam _ _ Table _ _ _ _ Cs Stable(Yn _ _ _ _ _ _ From Sub)));exact Buf.
Qed.
Theorem Yh0D input ctxt s0 k sys key owner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
Ya sys(strlit "target")key ->Yo sys owner ->w2n key+27<=w2n owner.
Proof.
intros D start Root Target Ptr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init(eq_refl:Ye0 Yd6 YHq YLF(Yh guestFn_process_checked_system_transaction)=false)Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YIw input ctxt s0 k st D Visit)as(buf & Key & bs & tab & Bs & _ & _ & Gap & Fit & _).
destruct(Ybcw input ctxt s0 k sys key D Root Target)as(b & B & Older).
destruct(YfCd start sys M(Yad _ _ _ D)Root)as(h & base & H & Low & Stable).
pose proof(Stable _ _(reached_root _ _))as Sk.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Safe & Keeps & _).
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Safe From)),Key in Sk;injection Sk as <-.
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)From)),Bs in B;injection B as <-.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia.
Qed.
End QbR3.

Module QcDl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qev QiH Qcs.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp Q16.

Import QcF Qan.
Import Q3m QjW Qaat.
Import Q4H Qui Qbk7 QjX.
Lemma YdwQ {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
exists owner hp src frontier,mapped after /\ 88<=w2n owner /\ w2n owner+72<=w2n src /\ w2n src+88<=w2n frontier /\ w2n hp<=w2n Yy /\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yo after hp /\
Yaj after owner 8 src /\YGA after frontier src 20 24 /\
forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->
exists tab stop,YzJ after owner tab stop later /\w2n frontier<=w2n tab /\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YMe start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qui.Ybpx mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl & SourceSlot & Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YP _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YaCE _ _ _ _ _ later Member More)as(tab & stop & Gap & Dst & Bound).
destruct(YfYY mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target
Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_ & Later).
exists tab,stop;auto.
Qed.
Lemma Yf1C {F}(start sys mid mark after:state 64 F)target:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
globals after=globals mid.
Proof.
intros M B Root New E Key Mark.
pose proof Root as At.
destruct(YMe start sys mid M B At New)as(owner & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).
destruct(ProofBatch0049.Qui.Ybpx mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target
Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl & SourceSlot & Live).
rewrite Gl;exact(f_equal(@globals 64 F)E).
Qed.
Lemma Yf1B {F}(start sys mid mark after:state 64 F)target owner:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mid)(strlit "ts")=Some(ValWord owner) ->112<=w2n owner ->
block_prefix_frame mark after owner.
Proof.
intros M B Root New E Key Mark Tx Floor.

pose proof Root as At.
destruct(YMe start sys mid M B At New)as(base & hp & Low & Step & Ts & Hp & Al & Limit & Rows).
rewrite Tx in Ts;injection Ts as <-.
pose proof(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yl mid)owner(Yaa owner(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & frontier & Start & Src & Up & More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Tx).
assert(H:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yl mark));rewrite E;exact Mm).

destruct(evaluate_invariants _ _ _ _ Mark)as(Dom & _ & Endian & _).
split;[|split;[exact Dom|split;[exact Endian|]]].
- rewrite(Yao(strlit "bs")setter_member(proj1(YaMv _(or_intror eq_refl))) (YdR 8 "addr",mark) (proj1 Map)eq_refl _ _ Mark);reflexivity.
- apply(YfSU mark after owner hp src frontier target Map G H Floor);try assumption;lia.
Qed.
Theorem Yf1T {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->Ya second(strlit "addr")target ->evaluate(YdR 8 "addr",second)=(None,done_) ->
FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yo second hp ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
Yo sys owner /\(112<=w2n owner ->block_prefix_frame sys done_ owner).
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time.
pose proof Root as At.
destruct(YtK start sys mid lower M B At U P Time New)as(base & Ptr & Tx & FreshKeep).
pose proof(Yf1C start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as <-.
split;[exact Ptr|intro Floor].
pose proof(Yf1B start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
change(block_prefix_frame(Yl mark)(Yl after)base)in F1;rewrite E,<-Frame in F1.
assert(Prior:block_prefix_frame sys second base)by(exact(YdjS sys mid second base FreshKeep F1)).
destruct(YdwQ start sys mid mark after target M B Root New E Addr First)as(o & bound & src & frontier & Map & Lo & Before & Space & Lim & G & Hp & Slot & Live & Rows).
rewrite Gl,Tx in G;injection G as <-.
change(Yo(Yl second)hp)in H;rewrite Frame in H;change(Yo after hp)in H;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Me:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
apply(YdjS sys second done_ base Prior).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[exact(Yao(strlit "bs")setter_member(proj1(YaMv _(or_intror eq_refl))) (YdR 8 "addr",second)(proj1 Me)eq_refl _ _ Run)|split;[exact Dom|split;[exact Byte|]]].
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q & u & (_ & Fit0 & _) & Gap0 & End);lia. }
apply(YdEl second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yo(Yl second)hp);rewrite Frame;exact H|change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live].
Qed.
End QcDl.

Module Qb8I.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import QbR3 QaCd QcDl QasI.
Theorem YhZW input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YbeW(Yh guestFn_process_checked_system_transaction)sys YXD wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->
exists st fin rv lookup codefin cv ready(target owner tab ct ce cur:word 64),
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys /\
reached(Yh guestFn_process_checked_system_transaction)sys block_lookup_tail st /\
reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup /\evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_checked_system_transaction)sys YQe ready /\follows_route Yafr YQe ready YXD wrapper /\Yl ready=Yl codefin /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),fin) /\clock wrapper<=clock fin /\
Yo st cur /\aligned 3 cur /\w2n cur<=w2n Yy /\
Ya sys(strlit "target")target /\ Ya st(strlit "addr")target /\Yo sys owner /\clock wrapper<=clock sys /\YrV st owner ct ce /\YOD st owner tab cur ct ce /\
(forall h,Yo fin h ->w2n h<=w2n Yy ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\
forall a,w2n a+8<=w2n h ->memory lookup a=memory fin a) /\
(112<=w2n owner ->block_prefix_frame sys st owner) /\
(YrV fin owner ct ce ->YrV lookup owner ct ce) /\
(forall h lim bs bt,Yo fin h ->w2n h<=w2n Yy ->w2n lim<=w2n h ->YDP fin lim bs bt ->
exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YDP lookup lim bs bt) /\
forall h,Yo fin h ->w2n cur<=w2n h<=w2n Yy ->YOD fin owner tab cur ct ce ->exists next,Yo lookup next /\w2n h<=w2n next<=w2n Yy /\YOD lookup owner tab cur ct ce.
Proof.
intros D start AtSys Route U P Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(YhZV start sys wrapper(proj1 M)AtSys Route)as(mid & ex & ef & target & ev & mark & after & Root & Path & New & ExFrame & _ & Target & Key & E & Mark & FirstVisit & result & value & Tail & Time & lookup & codefin & cv & Look & Code & CodeKey & (ready & AtReady & ReadyPath & ReadyFrame) & Credit & Slice & Mem & Carry).
assert(FreshAt:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YdwQ start sys mid mark after target M B FreshAt New E Key Mark)as(owner & hp & src & frontier & Map & Low & Before & Sh & Lim & G & Hp & Slot & Live & Rows).
set(writes:=Build_record_table 16 20 24 32).
assert(Member:List.In writes(List.tl tx_rows))by(unfold writes;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows writes Member ltac:(cbv[writes record_offset];lia))as(w & endp & (Field & WriteFit & ks & ns & ord & half & Lay & Head & Empty & _) & Bound).
assert(Front:w2n frontier<=w2n hp)by lia.
assert(Key':Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & rv & z & Ent & Ev & Fr & Loc).
unfold Ya;rewrite Loc;exact Key. }
assert(C:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Mark);change(code(Yl mark)=Yi);rewrite E.
change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact(YN _ _(proj1 M)_ _ Root). }
destruct(YbPu _ after after result owner w target value(reached_root _ _)C G Field Empty Key' Tail)as(second & done_ & fin & rv & K & Frame & Run & DoneVisit & Rest & FinalFrame).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Map).
assert(Gs:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Frame;exact G).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact Hp).
assert(TimeS:clock wrapper<=clock sys)by exact(YaaC _ _ _ _ _ Path).
destruct(Yf1T start sys mid mark after second done_ target lower owner hp M B FreshAt New E Key Mark Frame K Run Gs Hs U P ltac:(lia))as(Base & Prefix).
set(cr:=Build_record_table 40 52 56 8).
assert(InR:List.In cr(List.tl tx_rows))by(unfold cr;cbn[tx_rows List.tl List.In];tauto).
destruct(Rows cr InR ltac:(cbv[cr record_offset];lia))as(ct & ce & Later & Gap & Bound').
assert(Row:YzJ done_ owner ct ce cr).
{ apply(YcWr second done_ owner hp src frontier ct ce 20 24 cr "addr" target);try assumption;try lia.
all:first[exact K|exact Run|unfold YkQ;lia|cbv[cr record_offset];lia|change(Yaj(Yl second)owner 8 src);rewrite Frame;exact Slot|change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live|change(YzJ(Yl second)owner ct ce cr);rewrite Frame;exact Later]. }
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ycxn start sys mid M B Fresh New)as(o & h & Tx & Hmid & Align & Size & Ordered).
pose proof(Yf1C start sys mid mark after target M B FreshAt New E Key Mark)as Globals.
unfold Yo in Hmid,Hp;rewrite Globals,Hmid in Hp;injection Hp as <-.
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M B eq_refl Fresh)as(base & Ptr & Floor & _).
unfold Yo in Ptr,Base;rewrite Ptr in Base;injection Base as <-.
assert(Older:w2n target+27<=w2n base)by(exact(Yh0D input ctxt s0 k sys target base D Root Target Ptr)).
assert(Slot2:Yaj second base 8 src)by(change(Yaj(Yl second)base 8 src);rewrite Frame;exact Slot).
assert(Live2:YGA second h src 20 24).
{ change(YGA(Yl second)h src 20 24);rewrite Frame;change(YGA after h src 20 24).
destruct Live as(ks' & ns' & ord' & half' & pos' & next' & R & N & Count & Positive & Ak & An & Ao & End).
exists ks',ns',ord',half',pos',next';repeat first[exact R|exact N|exact Count|exact Positive|exact Ak|exact An|exact Ao|split|lia]. }
destruct(Yg22 second done_ base src h target Ms Gs Slot2 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Live2 Hs Align ltac:(lia)K ltac:(lia)Run)as(cur & Hcur & Al & Limit & Ts & Slot' & L).
assert(Ls:YGA second frontier src 20 24)by(change(YGA(Yl second)frontier src 20 24);rewrite Frame;exact Live).
pose proof(proj1(proj2 Later))as Cf.
destruct(Yg21 second done_ base src frontier h target ct ce Ms Gs Slot2 ltac:(lia)Sh Gap Cf Bound' Ls Hs Align ltac:(lia)K ltac:(lia)Run)as(other & Hother & Own).
unfold Yo in Hother,Hcur;rewrite Hcur in Hother;injection Hother as <-.
exists done_,fin,rv,lookup,codefin,cv,ready,target,base,src,ct,ce,cur;split;[exact Root|split;[exact(Yn _ _ _ _ _ _ FirstVisit DoneVisit)|split;[exact Look|split;[exact Code|split;[exact AtReady|split;[exact ReadyPath|split;[exact ReadyFrame|split;[exact Rest|split]]]]]]]].
- pose proof(YBe _ _ _ _ DoneVisit)as Ord;rewrite Tail,Rest in Ord;cbn[snd]in Ord;lia.
- split;[exact Hcur|split;[exact Al|split;[exact(proj2 Limit)|split;[exact Target|split]]]].
+ destruct(YcW second done_ None _ _ Run)as(pc & l & sh & r & z & Ent & Ev & Fr & Loc);unfold Ya;rewrite Loc;exact K.
+ assert(Fits:w2n src+88<=w2n cur)by lia.
assert(Acut:w2n src+88<=w2n ct)by lia;assert(Clim:w2n ce<=w2n cur)by lia.
assert(FinFrame:forall f,Yo fin f ->w2n f<=w2n Yy ->memaddrs lookup=memaddrs fin /\be lookup=be fin /\forall a,w2n a+8<=w2n f ->memory lookup a=memory fin a).
{ intros f Pf BoundF;assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result f)by(change(Yo(Yl result)f);rewrite FinalFrame;exact Pf).
destruct(Mem f Mex Pr BoundF)as(n & Pn & FitsN & Tf & Df & Bf & Keep).
change(memaddrs lookup=memaddrs(Yl fin) /\be lookup=be(Yl fin) /\forall a,w2n a+8<=w2n f ->memory lookup a=memory(Yl fin)a);rewrite <-FinalFrame;auto. }
split;[exact Ptr|split;[exact TimeS|split;[exact(conj Ts Row)|split;[exact(conj Ts(conj Slot'(conj Before(conj Acut(conj Cf(conj Clim Own))))))|split;[exact FinFrame|split;[exact Prefix|split]]]]]].
* intro Rf;apply(Carry h base ct ce);[change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))|change(Yo(Yl ex)h);rewrite ExFrame;exact Hmid|lia|lia|lia|change(YrV(Yl result)base ct ce);rewrite FinalFrame;exact Rf].
* split.
-- intros f lim bs bt Hf BoundF LowF Lf;apply(Slice f lim bs bt);try assumption.
++ change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root)).
++ change(Yo(Yl result)f);rewrite FinalFrame;exact Hf.
++ change(YDP(Yl result)lim bs bt);rewrite FinalFrame;exact Lf.
-- intros floorp Ph Limits Rf.
assert(Mex:mapped ex)by(change(mapped(Yl ex));rewrite ExFrame;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M Root))).
assert(Pr:Yo result floorp)by(change(Yo(Yl result)floorp);rewrite FinalFrame;exact Ph).
destruct(Mem floorp Mex Pr(proj2 Limits))as(next & Hn & OrderedEnd & Tsame & Dom & Byte & Keep).
exists next;split;[exact Hn|split;[exact OrderedEnd|]].
assert(Rr:YOD result base src cur ct ce)by(change(YOD(Yl result)base src cur ct ce);rewrite FinalFrame;exact Rf).
apply(YbkQ result lookup base src cur ct ce Rr);try assumption;intros;apply Keep;lia.
Qed.
End Qb8I.

Module QaXJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import Qa5g QbH QjW Q5C Qaat QPd Qao9 QLH.
Import QbR3 QaCd Qb8I QasI QYX QaaL Qp5.
Lemma YfvI {F}(s:state 64 F)hp bs tab(old small:word 64->N->Prop):
(forall b n,small b n ->old b n) ->Yxu s hp bs tab old ->Yxu s hp bs tab small.
Proof.
intros Sub(B & Slot & Low & Gap & Fit & Apart & Rows).
split;[exact B|split;[exact Slot|split;[exact Low|split;[exact Gap|split;[exact Fit|split;[intros;apply Apart,Sub;assumption|]]]]]].
destruct Rows as[(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep)|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;exists ks,ns,ord,half;repeat(split;[assumption|]);intros b n A;exact(Sep b n(Sub b n A)).
- right;exists ks,ns,ord,half,pos,next;split;[intros b n A;exact(Sep b n(Sub b n A))|repeat(split;[assumption|]);assumption].
Qed.
End QaXJ.

Module QaFz.
Import alist.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL QPr Qc1 QaN Qai QaW.
Import QLh QaXJ QaCd QasI QYX Qp5 Q4H QbR3 QjW Q0c.
Definition Yamp:=match YQe with Seq p _=>p|_=>Skip end.
Definition Yaqt:=match YQe with Seq _ p=>p|_=>Skip end.
Definition YQg:=match Yaqt with DecCall _ _ _ _ p=>p|_=>Skip end.
Example forward_site_shape:YXD=YQg.
Proof. vm_compute;reflexivity. Qed.
Lemma YbGy {F}(s t:state 64 F):evaluate(Yamp,s)=(None,t) ->t=s.
Proof.
change Yamp with(If(Cmp asm.Equal(RField 1(Var Local(strlit "code")))(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 70)))Skip:prog 64).
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body eval];[destruct(FLOOKUP _ _);[destruct(_ && _)%bool|];discriminate|congruence].
Qed.
End QaFz.

Module QmI.
Import alist.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Definition YvQ:prog 64:=panLang.Call(Some(None,None))(strlit "track_ancestor_access")[panLang.Const(n2w 1)].
Definition YE5:=match Yib with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.


Lemma Yalp {F}(s sys:state 64 F)p q:
Seq p q<>sysbody ->excludes_site YHq YUQ p=true ->mapped s ->reached(Seq p q)s sysbody sys ->
exists mid,evaluate(p,s)=(None,mid) /\reached q mid sysbody sys /\reached(Seq p q)s q mid.
Proof.
intros Diff No M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & t & E & Rest)];[congruence|].
inversion E;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(proj1 M)No Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[exact Rest|eapply reached_child;[constructor|exact E]]].
Qed.
End QmI.

Module QbJc.
Import alist.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import Qb0 Qbl Qmb QaY Q2j Qa5 QaH Qay.








Lemma YlBy {F}(s t:state 64 F)ds js:block_transactions s t ds js ->clock t<=clock s.
Proof.
intro Trace;induction Trace;[lia|].
match goal with H:evaluate(Yd1,dec_clock s)=(None,u) |- _=>pose proof(evaluate_clock _ _ _ _ H)as C end.
cbn[dec_clock set_clock clock]in C;lia.
Qed.
End QbJc.

Module QrZ.
Import alist.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.

Import QPr Qp5 QmI QbJc Qb0 QaZ QaN Qai.
Definition YiW:prog 64:=panLang.Call(Some(None,None))(strlit "process_withdrawals")[Var Local(strlit "pl")].
Definition YF0:prog 64:=panLang.Call(Some(None,None))(strlit "process_general_purpose_requests")[].
Definition YUc:=match Ygg with Seq p _=>p|_=>Skip end.
Definition Yz8:=match Ygg with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>Skip end.
Definition request_site:=Seq YF0 Yz8.
Definition withdrawal_tables {F}(start:state 64 F)lower:=forall s t,
reached QG.entry_call start YiW s ->evaluate(YiW,s)=(None,t) ->
lower<=clock t ->Yd1d s ->Yd1d t.




Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
End QrZ.

Module Qase.
Import alist.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Definition request_loop:=match Qc2.declaration_named(strlit "i")YiO with
|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Section RequestPath.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.




Hypothesis M:mapped start.










End RequestPath.
End Qase.

Module QdT.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 QbR Qgz.
Import Qg3 Qhl QaJ QaF QZ Qc7 Qa76 QY QaI Qase.
Definition YnG {F}(s:state 64 F)bo limit(fields:list(N*word 64)):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=limit /\YaG limit(globals s) /\
forall off v,List.In(off,v)fields ->off+8<=88 /\Yaj s bo off v.
Lemma YjXM {F}(s t:state 64 F)bo limit fields:
globals t=globals s ->memory t=memory s ->memaddrs t=memaddrs s ->YnG s bo limit fields ->YnG t bo limit fields.
Proof.
intros G W D(B & Gap & Floor & Fields);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[now rewrite D|unfold Yj;rewrite W;exact Val]].
Qed.
Lemma Yc0p {F} k(s t:state 64 F)args pc ls sh ret bo limit fields:
mapped s ->YnG s bo limit fields ->QJ.entry_call s(YNN k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YnG t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields)Ent Run.
destruct(YaFL k s t args pc ls sh ret limit(Yb66 limit(memory s))M Ent Floor ltac:(auto)ltac:(intros a L;reflexivity)Run)as(New & W).
split;[rewrite(YcgA k _ _ _ _ _ _ _(proj1 M)Ent Run)by auto;exact Bo|split;[exact Gap|split;[exact New|]]].
intros off v V;destruct(Fields _ _ V)as(Sz & Dom & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite W;[exact Val|destruct Floor as(h & Ptr & Lo & Hi);rewrite Yq by(pose proof(w2n_lt h);lia);lia].
Qed.
Lemma Ycud {F}(s t:state 64 F)bo limit fields off e v:
YnG s bo limit fields ->eval s e=Some(ValWord v) ->off<88 ->
(forall k x,List.In(k,x)fields ->k<>off) ->
evaluate(Store(Yfl(strlit "bo")off)e,s)=(None,t) ->
YnG t bo limit fields /\Yaj t bo off v.
Proof.
intros(Bo & Gap & Floor & Fields)V Bound Away Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(YbE _ _ _ _ _ _(Ydy _ _ _ _ Bo)V Run)as(Dom & At & W).
destruct(Ybi _ _ _ _ Run)as(_ & G);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[|split;[rewrite D;exact Dom|exact At]].
split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[now rewrite D|]].
unfold Yj;rewrite W;[exact Val|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);apply(Away k x X);lia].
Qed.
Lemma YdJG {F}(s t:state 64 F)bo limit fields off e:
mapped s ->YnG s bo limit fields ->off<88 ->(forall k x,List.In(k,x)fields ->k<off) ->
evaluate(Store(Yfl(strlit "bo")off)e,s)=(None,t) ->YnG t bo limit fields.
Proof.
intros M(Bo & Gap & Floor & Fields)Bound Above Run;pose proof Floor as(h & Ptr & Lo & Hi).
destruct(Ybi _ _ _ _ Run)as(_ & G);split;[now rewrite G|split;[exact Gap|split;[now rewrite G|]]].
intros k x X;destruct(Fields _ _ X)as(Sz & Dk & Val);split;[exact Sz|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dk|]].
unfold Yj;rewrite(Ysh s t(Yfl(strlit "bo")off)e(bo+n2w off)%w(w2n bo+off)M(Ydy _ _ _ _ Bo));[exact Val| |exact Run|].
all:rewrite Yq by(pose proof(w2n_lt h);lia);pose proof(Above k x X);lia.
Qed.
End QdT.

Module QgY.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 QbR Qgz.
Import Qbd Qak QbD QdT Qg3 QmI Qa76 Qab QaF QY.
Lemma Yc0m {F} k key args q(s sys:state 64 F):
mapped s ->YUQ(YNN k)=true ->
let p:=DecCall key One(YNN k)args q in reached p s sysbody sys ->
exists pc ls sh value fin,let mid:=set_var key(ValWord value)(set_locals(locals s)fin)in
QJ.entry_call s(YNN k)args pc ls sh /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) /\
reached p s q mid /\reached q mid sysbody sys.
Proof.
intros M Allowed p R;unfold p in *;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & u & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Ye5 _ _ _ _(proj1 M)Edge)No Rest)as Bad;discriminate Bad.
- match goal with H:shape_of ?v=One |- _=>destruct(Ye4 v H)as[w ->]end.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Rest]]].
Qed.
Definition Yash key off(q:prog 64):=Seq(Store(Yfl(strlit "bo")off)(Var Local key))q.
Lemma Ybvr {F}k key args off q(s sys:state 64 F)bo limit fields:
mapped s ->YUQ(YNN k)=true ->off<88 ->(forall j v,List.In(j,v)fields ->j<>off) ->
YnG s bo limit fields ->
let body:=DecCall key One(YNN k)args(Yash key off q)in reached body s sysbody sys ->
exists mid value,reached body s q mid /\reached q mid sysbody sys /\YnG mid bo limit fields /\Yaj mid bo off value.
Proof.
intros M Allow Bound Apart L body R.
destruct(Yc0m k key args(Yash key off q)s sys M Allow R)as(pc & ls & sh & value & fin & Ent & Call & At & Rest).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:YnG st bo limit fields)by(exact(Yc0p k s fin args pc ls sh(ValWord value)bo limit fields M L Ent Call)).
destruct(Yalp st sys(Store(Yfl(strlit "bo")off)(Var Local key))q ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(mid & StoreRun & Next & Visit).
destruct(Ycud st mid bo limit fields off(Var Local key)value Ls ltac:(apply YaS)Bound Apart StoreRun)as(Kept & Slot).
exists mid,value;split;[eapply Yn;[exact At|exact Visit]|auto].
Qed.
Definition Ya2l:=match YrY with DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _ q)))))=>q|_=>Skip end.
Lemma YdM5 {F}(s sys:state 64 F)bo:
mapped s ->YnG s bo(w2n bo+88)[(64,n2w 0)] ->reached YrY s sysbody sys ->
exists q,reached YrY s Ya2l q /\reached Ya2l q sysbody sys /\YnG q bo(w2n bo+88)[(64,n2w 0)].
Proof.
intros M Init R.
destruct(Ybvr BlockAllocate(strlit "txs")_ 24 _ s sys bo _[(64,n2w 0)]M eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Init R)as(a & _ & A & Ar & La & _).
destruct(Ybvr BlockAllocate(strlit "rcs")_ 32 _ a sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M A)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)La Ar)as(b & _ & B & Br & Lb & _).
pose proof(Yn _ _ _ _ _ _ A B)as AB.
destruct(Ybvr BlockList(strlit "logs")_ 40 Ya2l b sys bo _[(64,n2w 0)] (path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v[E|[]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)as(c & _ & C & Cr & Lc & _).
exists c;split;[eapply Yn;[exact AB|exact C]|auto].
Qed.
End QgY.

Module Qhr.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QagF Qf5 Qgz.
Import Qg3 QmI Qa76 Qab QaF QY.
Import QgY QbR Qb2 QdT Qhl QaO Qak Qae Qad Qbs.
Import Qbd.
Definition req_args: list(exp 64):=[Panop Mul[Const(n2w 8);Const(n2w 16)]].
Definition YaiC:=match Ya2l with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Abbreviation req_fields a:=[(56,a);(64,n2w 0)].
Lemma YdN3 {F}(s sys:state 64 F)bo:
mapped s ->YnG s bo(w2n bo+88)[(64,n2w 0)] ->reached Ya2l s sysbody sys ->
exists u arr,reached Ya2l s YaiC u /\reached YaiC u sysbody sys /\
w2n bo+88<=w2n arr /\YnG u bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R;destruct(Yc0m BlockAllocate(strlit "reqs")req_args(Yash(strlit "reqs")56 YaiC)s sys M eq_refl R)as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(Yc0p BlockAllocate s fin req_args pc ls sh(ValWord value)bo _ _ M L Ent Run)as Kept.
destruct Ent as(vs & Args & Look & NZ);change(Some[ValWord(n2w 128)]=Some vs)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(YNN BlockAllocate)with(strlit "alloc")in Look;rewrite Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en fin(n2w 128) (ValWord value)(proj1 M)eq_refl Run)as(hp & H & Grow & Hi & Eq & _ & G)end;injection Eq as <-.
assert(End:w2n bo+88<=w2n value /\w2n value<=w2n Yy).
{ destruct L as(_ & _ & (base & Ptr & Bound) & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord value))in H;rewrite H in Ptr;injection Ptr as <-;exact Bound. }
set(next:=Yaa value(n2w 128))in *;specialize(Grow(proj2 End));change(w2n value+128<=w2n next)in Grow.
set(st:=set_var(strlit "reqs")(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:YnG st bo(w2n value+128)[(64,n2w 0)]).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists next;split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord next));rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(Yalp st sys(Store(Yfl(strlit "bo")56)(Var Local(strlit "reqs")))YaiC ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M At)Rest)as(u & Write & Next & Visit).
destruct(Ycud st u bo _ _ 56(Var Local(strlit "reqs"))value Ls ltac:(apply YaS)ltac:(lia)ltac:(intros j x[E|[]];apply(f_equal fst)in E;cbn in E;lia)Write)as((Bo & Bound & Floor & Fields) & New).
exists u,value;split;[eapply Yn;[exact At|exact Visit]|split;[exact Next|split;[exact(proj1 End)|]]].
split;[exact Bo|split;[exact Bound|split;[exact Floor|]]];intros j x[Pair|Old];[injection Pair as <- <-;split;[lia|exact New]|exact(Fields j x Old)].
Qed.
Lemma YdRN {F}(s sys:state 64 F)bo arr:
mapped s ->YnG s bo(w2n arr+128)(req_fields arr) ->reached YaiC s sysbody sys ->
exists t,reached YaiC s Yw4 t /\reached Yw4 t sysbody sys /\YnG t bo(w2n arr+128)(req_fields arr).
Proof.
intros M L R.
set(tail:=Seq(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4).
destruct(Ybvr BlockList(strlit "rls")_ 72 tail s sys bo _(req_fields arr)M eq_refl ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)L R)as(u & _ & A & Rest & Lu & _).
destruct(Yalp u sys(Store(Yfl(strlit "bo")80)(Var Local(strlit "ntx")))Yw4 ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M A)Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply Yn;[exact A|exact Visit]|split;[exact Next|]].
apply(YdJG u t bo _ _ 80 _(path_mapped _ _ _ _ M A)Lu ltac:(lia)ltac:(intros j x[E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)StoreRun).
Qed.
End Qhr.

Module QgG.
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
Import QgO.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 Qhv.
Import Qfs QaB Qb2 QbR QdT.
Definition YbLq f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example builder_spine_checked:forallb(YaE(Ylj "bal_init")YbLq)(functions guestAst)=true /\
checked_spine(Ylj "bal_init")YbLq YrY=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdUg {F}(s a b:state 64 F):code s=Yi ->
reached YrY s Yw4 a ->reached YrY s Yw4 b ->a=b.
Proof. intros C A B;exact(Yble _ _(proj1 builder_spine_checked)YrY s a b Yw4(proj2 builder_spine_checked)C eq_refl A B). Qed.
End QgG.

Module Qhu.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QaZ Q6N.
Import Qgt Qbb Qf5 Qg3 QeB Qg9 Qb0 Qgs Qaw QaKw QfP QcL Qai Qw7 QjC QnT Qjm.
Import Qb2 QdT.
Lemma YbOz {F}(s t:state 64 F)bo limit fields:
mapped s ->Y7 s ->YnG s bo limit fields ->evaluate(YP3,s)=(None,t) ->YnG t bo limit fields.
Proof.
intros M(hp & fp & sp & P & O) (Bo & Low & (floor & Ptr & End & Hi) & Fields)Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ydk4 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf & stop & Stop & Al & Lo & _ & Space & _ & _ & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yao _ YQr _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split;[change(FLOOKUP(globals mid)(strlit "bo")=Some(ValWord bo));rewrite Keys by auto;exact Bo|split;[exact Low|split;[exists stop;split;[exact Stop|lia]|]]].
intros off v V;destruct(Fields off v V)as(Sz & Dom & Word);split;[exact Sz|split;[change(memaddrs mid(bo+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom|]].
change(memory mid(bo+n2w off)%w=panSem.Word v);rewrite Mem;[exact Word|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qhu.

Module Qdlx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QVk Qbav Qa49.
Import QcTJ Qb1O QaHl Qab.
Import lemmas.
Lemma YlOn {F}(s t:state 64 F)pl payload off n out:
Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "o_wd")off ->
Ya s(strlit "nwd")n ->w2n pl+136<dimword 64 ->
evaluate(YaTa,s)=(Some(panSem.Return out),t) ->memory t(pl+n2w 48)%w=panSem.Word(payload+off)%w.
Proof.
intros P Buf Off Count Fit Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Write & Next).
assert(V:eval s(Op Add[loc "p";loc "o_wd"])=Some(ValWord(payload+off)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Buf,Off;change(Some(ValWord(payload+(off+n2w 0))%w)=Some(ValWord(payload+off)%w));now rewrite(proj1 WORD_ADD_0)).
destruct(YbE s u _ _ _ _(Ybc _ _ _ _ P)V Write)as(_ & Word & _).
pose proof(proj1(Ybi _ _ _ _ Write))as L.
assert(Keep:Yb6a 56(match YaTa with Seq _ q=>q|_=>panLang.Skip end)).
{ repeat first[apply YdLB;[lia|first[apply YdLx|apply YgB6]|]|apply YdLA]. }
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite L;exact Count).
destruct(Keep F u t pl n out Pu Nu Fit Next)as(_ & _ & Frame);rewrite Frame;[exact Word|left;rewrite Yq by lia;lia].
Qed.
Theorem Yim7 {F}(s t:state 64 F)pl payload len bal wd out:
code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "p")payload ->Ya s(strlit "len")len ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->
w2n payload+w2n len<dimword 64 ->w2n pl+136<dimword 64 ->
evaluate(Yc1v,s)=(Some(panSem.Return out),t) ->
exists rows count,memory t(pl+n2w 48)%w=panSem.Word rows /\memory t(pl+n2w 56)%w=panSem.Word count /\
w2n payload<=w2n rows /\w2n rows+44*w2n count<=w2n payload+w2n len.
Proof.
intros C P Buf L B W Ord Room Fit Run.
destruct(Yc1w s t pl len bal wd out C P L B W Fit Run)as(_ & _ & Cnt & _).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Next & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B,W in Args;injection Args as <-.
rewrite C in Look;destruct(YgCc _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YdvM st z(bal-wd)%w 44 val C eq_refl eq_refl ltac:(lia)Call)as Ans end.
subst val;lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall k x,k<>strlit "nwd" ->Ya s k x ->Ya b k x)by(intros k x Ne H;unfold b;apply Yav;[congruence|exact H]).
exists(payload+wd)%w,(n2w(w2n(bal-wd)%w/44));split.
- exact(YlOn b last pl payload wd(n2w(w2n(bal-wd)%w/44))out(K(strlit "pl")_ ltac:(discriminate)P)(K(strlit "p")_ ltac:(discriminate)Buf)(K(strlit "o_wd")_ ltac:(discriminate)W)ltac:(unfold b;apply YaS)Fit Next).
- split;[exact Cnt|];rewrite word_sub_w2n by(apply WORD_LS;lia).
rewrite w2n_n2w,N.mod_small by(pose proof(N.div_le_upper_bound(w2n bal-w2n wd)44(w2n bal-w2n wd)ltac:(lia)ltac:(lia));lia).
assert(Sum:w2n(payload+wd)%w=w2n payload+w2n wd)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia).
rewrite Sum;pose proof(N.mul_div_le(w2n bal-w2n wd)44 ltac:(lia));lia.
Qed.
End Qdlx.

Module QcqI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import Qb1O QawY Qfr.
Import lemmas.
Import QcTK Qa2J QJ Qaa Qad QbP QdK Qa1I QaS Qae QQ QaeF.
Import Qdlx.
Definition YcFH(mem:word 64->word_lab 64)(pl base len:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\w2n base<=w2n rows /\w2n rows+44*w2n count<=w2n base+w2n len.
Theorem Ylhr {F}(s t:state 64 F)pl hp base lo wd bal len out:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->
Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
w2n base+w2n len<dimword 64 ->evaluate(YakA,s)=(Some(panSem.Return out),t) ->
YcFH(memory t)pl base len.
Proof.
intros M H Hi Room P Base Lo W B L O1 O2 Cap NoWrap E.
destruct(YgB8 s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)
as(arr & n & b & last & Small & Sizes & Where & (top & Top & Space) & Tx & Local & Mb & Frame & Run & Mem & Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(YgCa b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)
as(u & Ptr & Count & Lens & Untouched & LocU & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite <-C1,C2;exact(proj1 Mb)).
unfold YcFH;rewrite <-Mem;apply(Yim7 u last pl base len bal wd out C).
all:first[exact(Inherit(strlit "pl")pl ltac:(discriminate)P)|exact(Inherit(strlit "p")base ltac:(discriminate)Base)|exact(Inherit(strlit "len")len ltac:(discriminate)L)|exact(Inherit(strlit "o_bal")bal ltac:(discriminate)B)|exact(Inherit(strlit "o_wd")wd ltac:(discriminate)W)|assumption].
Qed.
End QcqI.

Module Qdly.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9 QbM0 QbWe QcqI.
Lemma Yh0C {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start YaJc s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->
Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->
Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(YaJc,s)=(Some(panSem.Return out),t) ->YcFH(memory t)pl base len.
Proof.
intros Ms M Site H Hi Room P Base X Lo W B L A C D Cap NoWrap E.
destruct(YaB YdmH _ _ _ _ eq_refl E)as(u & Check & Stores).
destruct(YUU s u _(n2w 51)(proj1 M)Check)as(_ & ->).
destruct(YcM _ _ _ _ _ _ Stores)as(b & Ptr & Next).
destruct(YcM _ _ _ _ _ _ Next)as(z & Count & Run).
destruct(Ybi _ _ _ _ Ptr)as(Lb & Gb);destruct(Ybi _ _ _ _ Count)as(Lz & Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
apply(Ylhr z t pl hp base lo wd bal len out(YP _ _ _ _ Count(YP _ _ _ _ Ptr M))ltac:(unfold Yo;rewrite Gz,Gb;exact H)Hi Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap NoWrap Run).
Qed.
Definition YcdT keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->
w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->Yb4I s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YcFH(memory t)pl base len.
Lemma YjQo:YcdT YaXX Yb57.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
set(v:=payload_word s);pose proof(YeXk s YaXX Vars)as Ready.
destruct(YeWe start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Yh0C start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold Yo;rewrite Gl;exact H)Hi Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap NoWrap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma Yime keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
YcdT(key::keys)p ->YcdT keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & V & Tail & ->);destruct(Yxb _ _ _ _ V)as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s)in *.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:Yb4I b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old & W);exists old;apply Yav;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Room Sc Fit
(Yav _ _ _ _ _ Npl P)(Yav _ _ _ _ _ Np Base)(Yav _ _ _ _ _ Nlen L)Cap NoWrap New Tail).
Qed.
Theorem YlOh:YcdT[]YeQB.
Proof.
do 4(apply Yime;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap Vars E.
apply(YjQo F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap);[|exact E].
intros k K;apply Vars;cbn[YaXX List.In]in *;tauto.
Qed.

Import QbB9.
Import QbM0 QeK.

Lemma Yhqc a e p:YcdT[]p ->YcdT[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Room Sc Fit P Base L Cap NoWrap _ E.
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run);destruct(Ybi _ _ _ _ Put)as(Loc & Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YP _ _ _ _ Put M)R ltac:(unfold Yo;rewrite Gl;exact H)
Hi Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap NoWrap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma YjhG:YcdT[]Ycvp.
Proof. apply Yhqc,Yhqc,YlOh. Qed.
Theorem YjhH {F}(start s t:state 64 F)hp scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start YaCX s ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->w2n base+w2n len<dimword 64 ->
evaluate(YaCX,s)=(Some(panSem.Return out),t) ->YcFH(memory t)hp base len.
Proof.
intros Ms M Site H Hi Sc Fit P L Cap NoWrap E.
destruct(YaB YeQy Yb54 _ _ _ eq_refl E)as(u & Guard & Alloc).
destruct(YUU s u _(n2w 50)(proj1 M)Guard)as(_ & ->).
assert(R:reached QG.entry_call start Yb54 s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ya8 _ _ _ _ _ _ _ _ Alloc)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(YaoT _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr & Hp & Room & Limit & -> & _ & Gl)end.
change(Yo s ptr)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=Yaa hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start Ycvp b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(YjhG F start b last top scratch hp base len out Ms(YP _ _ _ _ Call M)Rb);
[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply YaS|apply Yav;[discriminate|exact P]|apply Yav;[discriminate|exact L]|exact Cap|exact NoWrap|intros k Bad;contradiction|exact Run].
Qed.
End Qdly.

Module QcU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9.
Import QbM0 QeK.
Import QbWe QbWf QahB QEE QbIU Qab Qa2 Qah ProtectedGlobal.
Import GasLimit.
Import Qb1P QcDa QbkS QbkT QbIU Qkq QY.
Import Qdly QcqI.
Theorem YhKf {F}(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n raw+w2n n<dimword 64 ->
extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
YcFH(memory t)pl raw n.
Proof.
intros M Site Si H Sc Low Room Hi Cap NoWrap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms)in Look;destruct(YcUr _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Yal9 pl)+32=w2n pl)by(apply YbUv;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(YjhH start entry z pl scratch raw n val M Ms Visit H Hi Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap NoWrap Call)as Slice.
destruct(YdBn start entry z pl(Yal9 pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp & Hz & Bound & -> & Layout).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in * end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
pose proof(Ybc inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_ & W & Rest).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)YaCX eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Yagf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
assert(Keep:forall off,off+8<=136 ->memory last(pl+n2w off)%w=memory z(pl+n2w off)%w).
{ intros off In;set(cell:=(pl+n2w off)%w);assert(Acell:w2n cell=w2n pl+off)by(unfold cell;apply Yq;pose proof(w2n_lt hp);lia).
change(memory last cell=memory z cell);transitivity(memory u cell);[|exact(Rest cell ltac:(intro Eq;apply(f_equal w2n)in Eq;lia))].
apply(YcpG F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
destruct Slice as(rows & count & X & Y & Span);exists rows,count;change(memory last(pl+n2w 48)%w=panSem.Word rows /\memory last(pl+n2w 56)%w=panSem.Word count /\w2n raw<=w2n rows /\w2n rows+44*w2n count<=w2n raw+w2n n).
rewrite !Keep by lia;auto.
Qed.
End QcU8.

Module Qa33.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcDb.
Import QcU8 QcqI.
Definition Yal2(mem:word 64->word_lab 64) (pl:word 64):=exists rows count,
mem(pl+n2w 48)%w=panSem.Word rows /\mem(pl+n2w 56)%w=panSem.Word count /\
sourceBase<=w2n rows /\w2n rows+44*w2n count<=w2n pl.
Theorem YkJn input start final base scratch:
mapped start ->YdRU input start final base scratch ->sourceBase<=w2n base<=w2n Yy ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in Yal2(memory final)(Yaa si(n2w 96)).
Proof.
intros M(s & t & len & ret & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes)BaseLo si.
set(np:=(base+n2w 18)%w)in *;set(pl:=Yaa si(n2w 96))in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(Y7A _ _ _ _ _ _ _ _ _ Site Run)as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(Yxb _ _ _ _ V0)as(lo & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R0 E0)as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(Yxb _ _ _ _ V1)as(vh & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(Yxb _ _ _ _ V2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yav;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(Yeht start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(YgP _ _ _ _ Yc1s _ _ _ _ _ R2 E2)as(after & last & Path & _ & _ & _).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & _).
destruct(YcLc b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> & Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in *.
assert(Args:extra.OPT_MMAP(eval c)YadM=Some[ValWord raw;ValWord n]).
{ cbn[YadM extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yav;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite <-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yav;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(Bound:w2n raw+w2n n<=w2n pl)by lia.
destruct(YhKf start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(pose proof(w2n_lt pl);lia)Args Ec)as(rows & count & Ptr & Num & Low & End).
assert(Bp:w2n np=w2n base+18).
{ unfold np;apply Yq;change(w2n Yy)with 2952790016 in BaseLo;change(dimword 64)with 18446744073709551616;lia. }
exists rows,count;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);repeat split;try assumption;lia.
Qed.
Import QcC0 Qaw Qau.
Theorem YcUG input ctxt s0 k s t base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->Yo s base ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in Yal2(memory t)(Yaa si(n2w 96)).
Proof.
intros D At Run H;destruct(Yb1F input ctxt s0 k s t D At Run)as(b & scratch & Hb & Bytes).
unfold Yo in H,Hb;rewrite H in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeBy(set_clock k s0)s M(Yad _ _ _ D)At)as(hp & fp & sp & (Hp & _) & Low & High & _).
rewrite H in Hp;injection Hp as <-.
exact(YkJn input(set_clock k s0)t base scratch M(proj2(YdqU input(set_clock k s0)t base scratch M Bytes))(conj Low High)).
Qed.
End Qa33.

Module Qih.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import Qa33.
Lemma YbmH m1 m2 pl:
Yal2 m1 pl ->(forall off,off=48 \/off=56 ->m2(pl+n2w off)%w=m1(pl+n2w off)%w) ->Yal2 m2 pl.
Proof. intros(rows & count & Ptr & Num & Limits)Frame;exists rows,count;rewrite !Frame by auto;auto. Qed.
Import QbCj QiM.
Definition Yho {F}(start:state 64 F)(si:word 64) :=
forall ws,Yo(YcA start)ws ->w2n ws+640<=w2n si.
Theorem Ye7f input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,Yho start si /\reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Yal2(memory b)pl /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split.
{ intros ws Hw;destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)as(w & Hd & _ & lim & Hlim & Fits).
unfold Yo in Hw,Hd;rewrite Hw in Hd;injection Hd as <-;rewrite Hp in Hlim;injection Hlim as <-;lia. }
split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split.
{ pose proof(YcUG input ctxt s0 k d c base D At Dec Hp)as Slice;apply(YbmH(memory c)(memory b)pl Slice).
intros off[->| ->];rewrite MemB;apply Saved;rewrite Yq by(pose proof(w2n_lt fin);lia);lia. }
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|lia].
+ destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.

Qed.
End Qih.

Module Qb18.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci Qe7 QaM QbY Qaw QbP.

Import Qc8 Qef Qba Qan Qab Qdb QaS.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.
Import Qam Qav Qa0 Qak QbRS QfK QboU QcG Qd8 QBu Qbv1 Qbk Qfj Qa31 QBC.
Example state_init_checks_floor:YBT(Yh guestFn_state_init)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjdO {F}(s t:state 64 F)low rv:
mapped s ->YaG low(globals s) ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return rv),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\low<=w2n bs.
Proof.
intros M Floor Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t rv(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
destruct(Yo8 YGY root s u YMT low(proj2 block_record_floor_checks) (proj1 M)state_init_checks_floor Floor At eq_refl)as(bs & H & Before & Hi).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last rv eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return rv),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs;split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|exact Before].
Qed.
Theorem YcBf {F}(s u:state 64 F)high:
mapped s ->YaG high(globals s) ->reached Ybpj s Yec u ->
exists bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\high<=w2n bs.
Proof.
intros M Floor Path;rewrite state_setup_shape in Path.
destruct(YbP0(panLang.Call(Some(None,None))(strlit "state_init")YH4)YaFi s Yec u eq_refl(proj1 M)eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(Yaln z u(proj1(YP _ _ _ _ Init M))Rest)as <-.
destruct(YbI _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YjdO(set_locals ls(dec_clock s))mid high val M Floor Call).
Qed.
End Qb18.

Module QbCp.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A.
Import Qa33 Qih Qb18.
Theorem YbsZ input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl(fin bs:word 64),Yho start si /\Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n fin /\YaG(w2n fin)(globals u) /\Yal2(memory u)pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\w2n fin<=w2n bs.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Ye7f input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YcBf z u _ Mz Fz Rz)as(bs & Bstate & Bfloor).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,bs;split;[exact Digit|];split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|split;[rewrite Keep by lia;exact Obj|]].
split;[lia|split;[exact Gap|split;[exact Size|split;[exact Fl|]]]].
split;[|exact(conj Bstate Bfloor)].
apply(YbmH(memory b)(memory u)pl Slice);intros off[->| ->];apply Keep;rewrite Yq by lia;lia.
Qed.
End QbCp.

Module QcqJ.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import Qa1N Qa6E QbCl QeY Qba QaYA.
Import Qih Qdj Qa33 QbCp.
Theorem Yjc5 input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
exists h hdr si pl key bs arr n,Yho start si /\reached QG.entry_call start Yyk h /\
reached Yyk h(Yh guestFn_process_unchecked_system_transaction)sys /\
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\w2n si+96<=w2n pl /\
w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yal2(memory h)pl /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Root)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(YaOH input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & Floor & Size & arr & n & Arr & Num & Bound & Order & Fits & Raw).
destruct(YbsZ input ctxt s0 k st D Reach)
as(si' & pl' & cap & bs & Digit & Si' & Pl' & Obj' & _ & _ & Gap' & _ & Slice & Bs & Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as <-;rewrite Pl in Pl';injection Pl' as <-.
destruct(Yd1a st sys pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)
as(h & Here & Rest & Pos & Mem & Gl & Dom & Byte & Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner & tab & B & _ & _ & Sep & End & _);rewrite Bs in B;injection B as <-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop & G & Lo & _);unfold Yo in H;rewrite H in G;injection G as <-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as <-;lia]|].
split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QcqJ.

Module QbaK.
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
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 Qb1T QfV QbmT QcF Qab Qaj QG QaS Qau QDv QauC.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QbFN Qc0 Qav QaEq Qam.
Import QbfE QbCc QbM9 QOc Q14 Qafr QaY QbN.
Local Opaque guestAst Yi evaluate.
Import Qcge QboM Qai QbCd.

Import QbI4 Qbk5 Qcqq Qfh QaUs QeF Qcgc QanQ Qbjs QbmT.
Import QaVU Qa30 Qfk QaQX QbI5 Qb8x.
Definition YerA(first second:word 64) : DescriptorPairCheck :=
{| accept_pair := fun _ p n => p=first /\ n=second |}.
Definition YIM {F}(s:state 64 F)(slot first second:word 64):=
memory s slot=Word first /\memory s(slot+n2w 8)%w=Word second.
Lemma YdRs {F}(s:state 64 F)slot h first second:
YIM s slot first second <->
@Yng(YerA first second)F s slot h 1.
Proof.
split.
- intros(P & N)j J;assert(j=0)by lia;subst j;exists first,second.
change(memory s(slot+n2w 0)%w=Word first /\memory s(slot+n2w 8)%w=Word second /\first=first /\second=second).
rewrite(proj1 WORD_ADD_0);auto.
- intros V;destruct(V 0 ltac:(lia))as(p & n & P & N & -> & ->).
change(memory s(slot+n2w 0)%w=Word first)in P;rewrite(proj1 WORD_ADD_0)in P;exact(conj P N).
Qed.
Lemma Yf8W {F}(row st:state 64 F)key i slot first second:
code row=Yi ->Ya row(strlit "i")i ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->
w2n key+16<=w2n slot ->w2n slot+16<=dimword 64 ->YIM row slot first second ->
follows_route[binding_tail;seq_first]YkH row indexed_set_call st ->YIM st slot first second.
Proof.
intros C Ix Key Low Room(P & N) (b & en & [= <-] & Bind & b2 & en2 & [= <-] & SeqEdge & _ & <-).
inversion SeqEdge;subst;destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path C Bind)as(pc & ls & rt & val & z & (vs & Args & Look & _) & Run & ->).
cbn[OPT_MMAP eval]in Args;rewrite Key,Ix in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
change(lookup_code(code row)(strlit "rlp_encode_word")[ValWord key;ValWord i]=Some(pc,(ls,rt)))in Look.
unfold lookup_code in Look;rewrite C,Decl in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Pc Ls Rt;subst pc ls rt.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(D0:Ya entry(strlit "dst")key)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")i)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YaZw entry z key i val C D0 W ltac:(pose proof(w2n_lt slot);lia)Run)as(width & Limit & _ & G & Mem).
split.
- change(memory z slot=Word first);rewrite Mem by(right;lia);exact P.
- change(memory z(slot+n2w 8)%w=Word second);rewrite Mem by(right;rewrite Yq by lia;lia);exact N.
Qed.
Theorem Yi8Y input ctxt s0 k hdr lower row t h arr n i key slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YkH row ->YayV row hdr h ->Yawa row h ->
Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->
i<n ->n<=2^32 ->w2n hdr<=w2n h ->w2n arr+16*n<=w2n h ->Yod row arr h n ->
FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->
w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YIM row slot first second ->
evaluate(YkH,row)=(None,t) ->lower<=clock t ->YIM t slot first second.
Proof.
intros D start Seen(Graph & Tr & Hr)Fields Ar Count Ix LT Bound Low Room Values Key Safe Before Fits W Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct(Ybu3 _ _ _ _ _ _ _ Run)as(st & last & Bind & Tail & ->).
destruct(Ya3 _ _ _ _ Tail)as(done_ & Step & Inc).
assert(Path:follows_route[binding_tail;seq_first]YkH row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YbgF _ _ _ _ _ _ _ Seen Path)as At.
pose proof(YedL input ctxt s0 k row st hdr(n2w i)D Seen Ix Tr Path)as T.
pose proof(Yez3 input ctxt s0 k row st(n2w i)D Seen Ix Path)as Order.
destruct(Yc1p start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H & Owned).
destruct(YbI _ _ _ _ _ Step Logic.I)as(vs & pc & ls & rt & v & mid & Args & Look & Call & _ & EndState).
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(Yai _ _ _ _ _ _ _ _ _ C YaGw Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YbsK setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkY;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b & en & [= <-] & Bind0 & b2 & en2 & [= <-] & Edge & _ & <-);inversion Edge;subst.
destruct(YoS _ _ _ _ _ _ _ _ _ _ index_encoder_path(YN _ _(proj1 M)_ _ Seen)Bind0)as(pc0 & ls0 & rt0 & val & z & _ & _ & ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YdAo row st h arr key(n2w i)n(YN _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
(YaBY row h Graph Fields)Path)as(Fst & Vst & Gl).
destruct(YcHe start row YkH M Base eq_refl Seen)as(out & dst & Hash & Dst & Range);rewrite Key in Dst;injection Dst as <-.
assert(Wst:YIM st slot first second)by(apply(Yf8W row st key(n2w i)slot first second(YN _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key /\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YdAp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr & len & Ptr & Len & Good).
pose proof(Yc9c st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcU _ _ _ _ Inc)as(val & _ & ->).
pose proof(YhiG(pair_check:=YerA first second)start lower M Base)as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h hdr slot 1 ptr len v Visit Hin(YaBY st h Owned Fst)Ptr Len Good
(proj1(YdRs st slot h first second)Wst)ltac:(lia)Low Ord Order T Call Time)as(_ & After).
exact(proj2(YdRs mid slot h first second)After).
Qed.
End QbaK.

Module QcgG.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QbCg.
Import Qgu QbWm QaW.
Import Qb10 Qanw.
Definition after_request_encoding:=match YI2 with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YgTl {F}(s t:state 64 F) (hdr:word 64)ret:
mapped s ->YaG(w2n hdr)(globals s) ->evaluate(YI2,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached YI2 s after_request_encoding u /\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5 /\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
Yo u top /\w2n hdr<=w2n base /\w2n base+80<=w2n top<=w2n Yy /\Y8Q u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Proof.
intros M(base & Hp & Low & Limit)E.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yh guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdwC en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a B;apply Older;lia.
Qed.
End QcgG.

Module Qb8J.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.

Import Parameters.
Import QcUA QcUB QaJG QbtA Qak5 QbCf Qa3W QbY QL0 Qa2 ProtectedGlobal Qa72 QaF3 QaGR Qab Qaw QcF QcL Qai Qa5f QJ.
Import QbRR Qa0S Qwe.
Definition Yavq {F}(s t:state 64 F) (hdr:word 64):=
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a.
Theorem Yi9R {F}(s t:state 64 F)h hp hdr live kinds node ret:
mapped s ->Y7 s ->YdT s h hp live kinds ->Ymw s h live kinds ->live node ->
Ya s(strlit "node")node ->w2n hdr<=w2n h ->YbY s Yc3 Yc2 YF ->
evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Ar Pool Typed In Nd Low Lay Run.
destruct(Yf9V s t h hp live kinds node ret M Ar Pool Typed In Lay Nd Run)
as(fr & head & post & next & At & Loop & Stack & Frames & Grow & PH & DH & AH & Older & Exit).
pose proof(YgWM head post h next hdr fr[fr]live kinds
(path_mapped _ _ _ _ M At)AH Stack PH DH Frames Low(Yc3M s head _(proj1 M)At Lay)Loop)as Keep.
intros a Above Below;rewrite Exit,Keep by(exact(conj Above Below));apply Older;destruct Pool as(_ & _ & _ & _ & _ & _ & Room & _);lia.
Qed.
Theorem YgrY {F}root(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start(Yh guestFn_node_rlp)s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->
evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Low(Runtime & Arena)At Pool Typed In Nd E.
destruct(Yc6B root start s t node ret M At Nd E)as(ptr & len & -> & Arms).
pose proof Pool as(_ & _ & _ & Hp & _);destruct(Runtime s hp At Hp)as(Cap & Lay).
destruct Arms as[(Mem & Gl & Dom)|(en & z & rv & Ent & N & Same & Miss & Run & Mem & Gl & Dom)].
- intros a _ _;rewrite Mem;reflexivity.
- assert(K:Yavq en z hdr).
{ apply(Yi9R en z h hp hdr live kinds node rv(path_mapped _ _ _ _ M Ent)(Arena en Ent));try assumption;rewrite Same;assumption. }
intros a A B;rewrite Mem,K by assumption;rewrite Same;reflexivity.
Qed.
End Qb8J.

Module QbWJ.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import list.
Import QcCP QcF Qad QaX Qav.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].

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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcF QbY Q3z QaM ProtectedGlobal Qa2 QPi Qav.
Definition header_keccak_args:list(exp 64):=[YkL(strlit "pl")64;YkL(strlit "pl")72;loc "bh"].
Definition header_final_keccak:prog 64:=Seq(discard "keccak256" header_keccak_args)(panLang.Return(loc "h")).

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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qbty QbY QcF Qad.
Import Qb8J QcqD Qb8w.
Theorem Yi2B {F}(s t:state 64 F)base hp n dst hdr:
mapped s ->YIS s YNx YPS ->Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->w2n YF<=w2n hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\Yavq s t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Active E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Before:w2n YF<=w2n base)by lia.
Ltac param st := unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(YgTn entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)
Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G & W).
split;[exact G|intros a A B;apply W;split;assumption].
Qed.
Theorem Yi1Z {F}(s t:state 64 F)hdr dst ret:
mapped s ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "bh")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->
Yavq s t hdr.
Proof.
intros M(St & Pad & As & Ap & Rs & Rp)Dst Low Fit E.
destruct(YaB(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u & Hash & End).
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(YkL(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbI _ _ _ _ _ Hash Logic.I)as(vs & pc & ls & sh & rv & z & Args & _).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(YkL(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yhm s _ _ V)as(w & Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n & Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
intros a Above Before;change(memory u a=memory s a);eapply(Ybts s u(YkL(strlit "pl")64)(YkL(strlit "pl")72)(loc "bh")_ _ dst n a(proj1 M)St Pad Dst Len As Ap);try lia;exact Hash.
Qed.
Theorem Yf6t {F}(s t:state 64 F)base hp n rh bh hdr ret:
mapped s ->YIS s YNx YPS ->YbY s Yc3 Yc2 YF ->
Yo s hp ->w2n hp<=w2n Yy ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n rh ->w2n rh+32<=dimword 64 ->w2n hdr<=w2n bh ->w2n bh+32<=dimword 64 ->
Y8Q s base n(w2n hp) ->w2n YF<=w2n hdr ->
evaluate(after_request_encoding,s)=(Some(panSem.Return ret),t) ->
Yavq s t hdr.
Proof.
intros M SG Layout H Cap Reqs R B Small Low Room Rlow Rfit Blow Bfit Prefix Active E.
destruct(YaB(discard "compute_requests_hash" header_request_args)header_final_keccak _ _ _ eq_refl E)as(u & Hash & End).
destruct(Yi2B s u base hp n rh hdr M SG H Cap Reqs R Small Low Room Rlow Rfit Prefix Active Hash)as(G & Tu).
pose proof(Yhv _ _ _ _ Hash)as L.
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite L;exact B).
assert(LayoutU:YbY u Yc3 Yc2 YF)by(unfold YbY;rewrite G;exact Layout).
pose proof(Yi1Z u t hdr bh ret(YP _ _ _ _ Hash M)LayoutU Bu Blow Bfit End)as K.
intros a A Bound;rewrite(K a A Bound);apply Tu;assumption.
Qed.
End QbWJ.

Module QcU9.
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
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import Qa3V QbN.
Import QbmT Qafr QcF.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdf.
Import QbCd QbfE Q14 QOc.
Import QaVU Qb1W QboM Qai.

Import Qf6 Qau Qaj Qad QaM Qa30 Qgc QbFS Qbjs QeF Qfh Qak5 Qa3Z QapS QwB Qdz.
Import QbaK QbI4 Qb8x QbI5.
Theorem Yi8K input ctxt s0 k head t hdr mark lower arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yur head ->YayV head hdr mark ->Yawa head mark ->
Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->Yod head arr mark n ->
n<=2^32 ->w2n arr+16*n<=w2n mark ->(0<n ->Yw9 start hdr arr) ->w2n hdr<=w2n mark ->
YIM head slot first second ->w2n slot+16<=w2n mark ->Yw9 start hdr slot ->
evaluate(Yur,head)=(None,t) ->lower<=clock t ->YIM t slot first second.
Proof.
intros D start Prior Saved Site Inv Typed0 Arr Count V Bound Room Order Low Initial SlotFit SlotOrder Loop End.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeBK start mark hdr lower M(Yad _ _ _ D)Low Prior Saved)as Writes.
pose proof(YfOO input ctxt s0 k hdr lower D(YgEy start lower M(Yad _ _ _ D)))as RowResult.
assert(All:forall fuel s,clock s=fuel ->reached Yur head Yur s ->YayV s hdr mark ->
Yawa s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Yod s arr mark n ->
YIM s slot first second ->evaluate(Yur,s)=(None,t) ->YIM t slot first second).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- Path Tree Typed A N Values Pair E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))YkH,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as <-;exact Pair].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(YkH,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ YkH eq_refl _ _ _ B)as Exit;destruct r;discriminate || contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix & up & Ix & U & Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
pose proof(evaluate_clock _ _ _ _ E)as Time;assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Low Room Values(YdrH input ctxt s0 k(dec_clock s)hdr arr D M(Yad _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))B ltac:(lia))as(Tu & Vu).
destruct(YdrH input ctxt s0 k(dec_clock s)hdr arr D M(Yad _ _ _ D)Row(proj1(proj2 Tree)) (Order ltac:(lia)))as(key & K & Safe).
destruct(YdrH input ctxt s0 k(dec_clock s)hdr slot D M(Yad _ _ _ D)Row(proj1(proj2 Tree))SlotOrder)as(key' & K' & Safe');rewrite K in K';injection K' as <-.
pose proof(Yi8Y input ctxt s0 k hdr lower(dec_clock s)u mark arr n(w2n ix)key slot first second D Row Tree Typed A N Iw Lt Bound Low Room Values K Safe Safe' SlotFit Pair B ltac:(lia))as PairU.
destruct Tree as(Graph & Tab & Hm);pose proof(Yfef input ctxt s0 k(dec_clock s)u hdr mark ix lower D Prior Saved Writes Row Hm Ix Low Graph Tab B ltac:(lia))as TreeU.
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+ unfold Ya;rewrite(Ybl(strlit "slice_arr")YkH eq_refl _ _ _ B Logic.I);exact A.
+ unfold Ya;rewrite(Ybl(strlit "n")YkH eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Inv Typed0 Arr Count V Initial Loop).
Qed.
End QcU9.

Module QcgH.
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
Import QHf Qch QaU QcR QaN Qib Qao.
Import Qpk QEl Qpi QDv QiC.
Import QHu QHB QHA Qan QbY QaL Qff Qee Qo5 QrG Qtq QZ QaS QCa Qdj.
Import QpS Qkd Qka QHt QHz Qnk QH8 QqS Qj1 Qaw Qfx QaC QaP QGW QqX QbP Qs0.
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
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import Q3z QaM ProtectedGlobal Qa2 Qa0 QaJA QaF.
Definition publish_root_digest:=match YadD with DecCall _ _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Import QbL Qad Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L QEE.
Import Qam Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.

Import QbFR Qak5 QbCf Qaw Qa3W.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst Yi evaluate.
Definition allocate_root_digest:=match YadD with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Import Qb8J QbRR Qa0S Qwe.
Theorem Ykkb {F}(s t:state 64 F)hdr node dst len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Ya s(strlit "node")node ->Ya s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
Yavq s t hdr.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Node Dst Len Low Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaB p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(Yhv _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(YbE u v _(Var Local(strlit "h"))_ dst(Ybc u _ _ _ Nu)Du Store)as(_ & W & Away).
destruct(Ybi _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yly v t _ _ _ Dv Done)as[-> ->].

intros a S H;change(memory v a=memory s a);rewrite Away by(intro Eq;subst a;lia).
exact(Ybts s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.

Theorem YfpE {F}(s t:state 64 F)hdr node hp ptr len ret:
code s=Yi ->YbY s Yc3 Yc2 YF ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
w2n hdr<=w2n(node+n2w 24)%w ->w2n hdr<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros C(St & Pad & As & Ap & Rs & Rp)Hp Bound Node Pair Low Base E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdK(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(Yo s p)in Gp;unfold Yo in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yaa hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:YbY en Yc3 Yc2 YF).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc3));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc2));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ykkb en fin hdr node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len Low Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
intros addr Lo Top;change(memory fin addr=memory s addr);rewrite(K addr Lo Top);change(memory z addr=memory s addr);rewrite Mem;reflexivity.
Qed.

Theorem YlE8 {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start YadD s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->
Ycw s hdr ->evaluate(YadD,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YgrY root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
destruct(Yhlg root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N T Run)as(ptr & len & next & -> & Hp & Base & Cap & Scratch & Tab).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & High & _ & Blocks & _).
specialize(High node In).
destruct Blocks as(Bounds & _);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(YfpE after last hdr node next ptr len ret(YN _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
End QcgH.

Module QcDm.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QOc QL0 Qwe.
Import Qa3X QbmS Qc0 QlM Qav Qa2P Qam Qaj7 QHX.

Import QEE QbRR QaTD QaWD Qak5 Qnk Qa1M.
Import QcgH Qb8J QaUs.
Theorem YjNm {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start(Yh guestFn_node_hash)s ->YdT s h hp live kinds ->
Ymw s h live kinds ->live node ->Ya s(strlit "node")node ->Ycw s hdr ->
evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Yavq s t hdr.
Proof.
intros M Low Runtime At P Data In Nd T E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yyq s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YadD en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Yavq en last hdr);apply(YlE8 root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact T|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;intros a _ _;reflexivity.
Qed.
Definition YbFE {F}(s t:state 64 F)(hdr dst:word 64):=
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->
(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Theorem YjNX {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:
mapped start ->w2n hdr<=w2n h ->YalG root start ->reached root start nonempty_root_hash s ->
YdT s h hp live kinds ->Ymw s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit T E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Yavq en z hdr).
{ exact(YjNm root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N T Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in *;destruct(YaB copy p after last ret eq_refl Tail)as(u & Copy & Return)end.
destruct(Yly u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
pose proof(Qee.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.


Theorem Yi8V {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start(Yh guestFn_mpt_root)s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->
w2n dst+32<=dimword 64 ->Ycw s hdr ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At(hp & root & live & kinds & Pool & Data & Cell & Valid)H O Fit T E.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G & Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(YaEa s v Read)as(m & old & Key & Stored & ->);unfold Ya in Key;rewrite H in Key;injection Key as <-;rewrite Cell in Stored;injection Stored as <-.
set(en:=set_var(strlit "root")(ValWord root)s)in *.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in * end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(Yn1 _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YjNX origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit T Run).
Qed.


Theorem Yi84 {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:
mapped start ->w2n hdr<=w2n h ->YalG origin start ->reached origin start index_root_tail s ->
YHr s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->
w2n dst+32<=dimword 64 ->Ycw s hdr ->
evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YbFE s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit T E.
destruct(YaB(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after & Root & Rest).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YbI _ _ _ _ _ Root Logic.I)as(args & root & rs & shape & value & mid & A & Find & Call & _ & ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as <-.
assert(Decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yh guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkY _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_ && _)%bool in Find;[|discriminate Find];injection Find as <- <-.
pose proof(Yi8V origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit T Call)as Tmid.
destruct(YaB(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released & Release & End).
destruct(Yabp(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_ & Mem & Gr).
destruct(Yly released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End QcDm.

Module QcqK.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa3W Qa3X Qa9j.
Import QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.


Import Qa30 QaUs QbRR QcL Qa5f Qai QfO.
Import QbaK QcU9 QcDm Qb8J Qbjs Qgc Qf6 QbI4 QbWs QgI QbI5.
Theorem Yf9g input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y7W s initial arr n ->(0<n ->Yw9 start hdr arr) ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n initial ->YIM s slot first second ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->Ya s(strlit "out")dst ->
(w2n slot+16<=w2n dst \/w2n dst+32<=w2n slot) ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YIM t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair(mark & Hp & Low & Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 Look)as ->.
destruct(Yly(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YaXg inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(Yb7H start u M B(Yn _ _ _ _ _ _ At Init))as(h & Key & Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as <-.
assert(Tu:Ycw u hdr).
{ apply(Yqm s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq Yur index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yur,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(YfQ Yur eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YayV head hdr mark).
{ split;[exact(YbYk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(LocalHead:reached(Yh guestFn_build_mpt_indexed)s Yur head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(YdAL input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as <-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)
by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(Hi & Arr0 & N0 & Bound & Size & V0).
unfold Yo in Hi;rewrite Hp in Hi;injection Hi as <-.
assert(Call:Y7W s mark arr n)by(unfold Y7W;auto 8).
destruct(YcXF s head mark arr n Call Keys Old)as(Ah & Nh & Vh).
assert(Phead:YIM head slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia. }
pose proof(Yi8K input ctxt s0 k head post hdr mark lower arr n slot first second D Prior Saved Head Inv
(YcPe head mark Owned)Ah Nh Vh Bound Size Order Low Phead ltac:(lia)SlotOrder Loop Clk)as Ppost.
pose proof(YcET input ctxt s0 k hdr lower D Prior Saved s mark arr n At Call Order)as Fill.
assert(TabMark:Ycw post mark)by(apply(Yqm post post hdr mark Tpost Low);auto).
assert(EndFrame:YbFE post final mark dst).
{ apply(Yi84 index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Yfej start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _) (YaBY post mark Graph(Fill mark head post Hp Low Owned Inv LocalHead I0 Keys Old Loop Clk))Handle);try assumption.
- unfold Ya;rewrite(Ybl(strlit "out")Yur eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybl(strlit "mark")Yur eq_refl head post None Loop Logic.I);exact Mark. }
change(YIM final slot first second);destruct Ppost as(P1 & P2);split;rewrite EndFrame;try assumption;try(rewrite Yq by(pose proof(w2n_lt mark);lia));lia.
Qed.
Theorem YezQ input ctxt s0 k s t hdr dst lower ret initial arr n slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y7W s initial arr n ->(0<n ->Yw9 start hdr arr) ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->YIM s slot first second ->
YaG(w2n hdr)(globals s) ->Ycw s hdr ->Ya s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YIM t slot first second.
Proof.
intros D start At Prior Saved Call Order SlotOrder BaseSlot SlotFit Pair Alloc Tab Out Dest Fit E Time.
destruct Alloc as(mark & Hp & Low & Cap).
destruct Call as(Initial & Rest);unfold Yo in Initial,Hp;rewrite Hp in Initial;injection Initial as <-.
eapply(Yf9g input ctxt s0 k s t hdr dst lower ret mark arr n slot first second D At Prior Saved);
try eassumption;try lia.
- exact(conj Hp Rest).
- exists mark;auto.
Qed.
End QcqK.

Module QcDn.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL Qat QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QcJ QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import QaW.
Import Qf6 QbFS Qbjs Qgc QeF.
Import QcqK QbaK QbWs.
Theorem Yhjg input ctxt s0 k pre last hdr dst wd arr(n:N)mark ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
YaG(w2n hdr)(globals pre) ->Ycw pre hdr ->
Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->
Yo pre mark ->eval pre(YkL(strlit "pl")32)=Some(ValWord arr) ->eval pre(YkL(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->Yw9 start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->Yod pre arr mark n ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->YIM pre slot first second ->lower<=clock last ->exists b,reached indexed_transactions pre Yv8 b /\
evaluate(Yv8,b)=(Some(panSem.Return ret),last) /\Ya b(strlit "wr")wd /\YaG(w2n hdr)(globals b) /\locals b=locals pre /\Ycw b hdr /\YIM b slot first second.
Proof.
intros D start At Run Floor Table Dest Low Fit W Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")Yac0)Yv8 pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre Yv8 b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yhv _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Yb05 pre b Yac0(w2n hdr)C Floor Call)|]]]].
split;[exact(Yhv _ _ _ _ Call)|].
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y7W entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Yd3h input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(YcET input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YezQ input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QcDn.

Module QcVa.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Import Qgu QbRQ QbCg QaW.
Import Qf6 Qbjs Qgc Qcgu.
Import QbaK QcqK.
Theorem YlOP input ctxt s0 k s t hdr wd(n:N)ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->YaG(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycw s hdr ->
eval s(YkL(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->YIM s slot first second ->evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\YIM u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Count CountBound Prior Saved SlotOrder Front FitSlot Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yf6E s t hdr wd n ret(path_mapped _ _ _ _ M At)Floor W Count CountBound E)
as(base & top & b & last & Hit & Phase & Arr & Nn & Wb & Hp & Before & Range & Limit & Prefix & Old & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")args)YI2 b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached Yv8 s YI2 u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(YwH _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaG(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Yb05 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
specialize(Table Tab).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Fields:Y7W entry top base n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact CountBound|split;[lia|]]]]].
apply(Yfjh b base top n Prefix);[destruct Tab as(bs & tab & _ & _ & L & Lo & Hi & _);lia|exact Limit]. }
assert(Pb:YIM b slot first second).
{ destruct Pair as(P1 & P2);split;rewrite Old;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
eapply(YezQ input ctxt s0 k entry mid hdr wd lower rv top base n slot first second D Enter Prior Saved Fields(fun _=>or_introl Before)SlotOrder Front FitSlot Pb Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QcVa.

Module QcVb.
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
Import Qch Qax QaU Qay QcR QqS.
Import QKG QKx QKH QJy QFf QJN QEQ QKI Qaa QpS Qpk.
Import QK5 QrG Qat Qo5 QyT QeS QaS Qdj.
Import QJE.
Import QamS QapS QHX QCs.
Import Qaj7 QLd QanQ QawH QauC.
Import QcF QaAc QC9 Qan Qco QaI Qak QQ QbD Qa0 Qau Qfk QY QaO Qaj Qab QbI.
Import SourceSemantics.
Import Qee QaF3 QCa QaEu Qdl Qfk QaFy QPi QdK QbP QaB QaX Qik.
Local Opaque guestAst Yi evaluate.
Import QaSY QaTD QL0 Qwe QAg QwB.
Import QbL QaXI Qgh QaSm QaJ.
Import QaWD Qa1L.
Import Qmj QapR Q1f Qc0 Qav QlM.
Import Qa0S Qa1M.
Import Qa2P Qaj7 QHX Qa5f Qa3W Qa3X Qa9j.
Import Qai QEE Qam Qa72 Qa3Z QaVU QOc QanQ QamS Qad Qo5 Qdw.
Import QbmS QbmU Qgm QboO Qgo QfV QfO QfM Qfl QdB Qey.
Import Qae Qat.
Import QcJ QbWl.
Import QaNP Qb8v.
Import Qgu QbRQ QbCg QaW.
Import Qf6 Qbjs Qgc Qcgu.
Definition descriptor_builder_results {F}(start:state 64 F)hdr lower:=forall entry mark arr n,
reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->Y7W entry mark arr n ->(0<n ->Yw9 start hdr arr) ->YdFR entry hdr lower.
Import QcUO QbRQ QgI.
Import QcVa QbaK Qf6.
Theorem YgXn input ctxt s0 k s t hdr wd ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yv8 s ->YaG(w2n hdr)(globals s) ->
Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->Ycw s hdr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yw9 start hdr slot ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->YIM s slot first second ->
evaluate(Yv8,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists u last,reached Yv8 s YI2 u /\evaluate(YI2,u)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals u) /\YIM u slot first second.
Proof.
intros D start At Floor W Low Fit Tab Prior Saved SlotOrder Front Size Pair E Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcSL s t hdr wd ret Ms Floor W E)as(base & top & count & b & last & Hit & Phase & Read & Arr & Nn & Wb & Hp & Range & Limit & _).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaB(Call(Some(None,None))(strlit "build_mpt_indexed")args)YI2 b last ret eq_refl Phase)as(u & Call & Tail).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mb.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:Ya entry(strlit "slice_arr")base /\Ya entry(strlit "n")count).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
pose proof(YgWK entry mid base count rv Mb ltac:(lia)(proj1 Args)(proj2 Args)Body)as Bound.
apply(YlOP input ctxt s0 k s t hdr wd(w2n count)ret lower slot first second D At Floor W Low Fit Tab);try assumption.
- rewrite n2w_w2n;exact Read.
- change(2^32)with 4294967296;lia.
Qed.
End QcVb.

Module QcqL.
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
Import Qau Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import QcDn QbaK QaM QY QU Qa33 QcVa QcVb.
Theorem YkQc input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YIM en slot first second ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->
Yw9 start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
exists pre b last,reached YfU en indexed_transactions pre /\reached indexed_transactions pre YI2 b /\evaluate(YI2,b)=(Some(panSem.Return ret),last) /\
YaG(w2n hdr)(globals b) /\YIM b slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V(Row0 & Num0)SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yb56 start en M(Yad _ _ _ D)Site)as Layout.
destruct(YeQv en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p & z & At & Tail & Key & Row & Mem1).
pose proof(YcSC en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(YeMm p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre & last & size & Next & End & Actual & Small & Credit & T & Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(Yd2r en fin pre hdr ret Me Hp Cap Run To)as(dst & Dest & Low & Fit).
destruct(Yd5v en fin pre hdr ret Me Hp Cap Run To)as(wd & W & L & B).
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YdyX en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ye17 pre last pl arr n ret Pl A N End)as(ReadA & ReadN).
destruct Credit as(mark & HpM & Grow);assert(Vpre:Yod pre arr mark n).
{ intros j J;destruct(V j J)as(ptr & len & Pj & Lj & Range & Nz);exists ptr,len;unfold YpN in *.
destruct(Ord ltac:(lia))as(Base & _);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(YbsR hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaN _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
assert(Pair:YIM pre slot first second).
{ split;rewrite Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia. }
destruct(Yhjg input ctxt s0 k pre last hdr dst wd arr n mark ret lower slot first second D Here End ltac:(exists mark;auto)T Dest Low Fit W HpM ReadA ReadN(fun H=>proj2(Ord H))Bound ltac:(lia)Vpre Prior Saved SlotOrder SlotLo SlotHi Pair ltac:(lia))
as(b & Path & Rest & Out & CreditB & Loc & Tab & PairB).
pose proof(Yn _ _ _ _ _ _ Here Path)as Hb.
destruct(YgXn input ctxt s0 k b last hdr wd ret lower slot first second D Hb CreditB Out L ltac:(pose proof(w2n_lt Yy);lia)Tab Prior Saved SlotOrder SlotLo SlotHi PairB Rest ltac:(lia))
as(u & last' & More & Finish & Fl & Pu).
exists pre,u,last';split;[exact To|split;[exact(Yn _ _ _ _ _ _ Path More)|auto]].
Qed.
End QcqL.

Module Qbv2.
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
Import Qey QgE QfQ Qgy Qgm Qan QfM.
Import QgO.
Import QgQ Qgo.
Import QfV Qai QPi QgL QbWm QbCg Qbty QbWC Qb16 Qb8C QcgC QbWD Qfs Qe7 QaW QL0 QaM.
Import Qf6 QeF QbaK QcgG QbWJ Qa33 Qih QcqL.
Theorem YaKo input ctxt s0 k en fin hdr si pl arr n ret lower slot first second:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->Yo en hdr ->w2n hdr<=w2n Yy ->Ycw en hdr ->
Ya en(strlit "si")si ->memory en si=Word pl ->w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->
Yod en arr hdr n ->YIM en slot first second ->w2n YF<=w2n slot ->w2n slot+16<=w2n hdr ->
Yw9 start hdr slot ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
YIM fin slot first second.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YkQc input ctxt s0 k en fin hdr si pl arr n ret lower slot first second D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Incoming SlotLo SlotHi SlotOrder Prior Saved Run Time)
as(pre & b & lastb & To & Hit & Phase & Fb & After).
pose proof(Yn _ _ _ _ _ _ To Hit)as PB.
pose proof(Yn _ _ _ _ _ _ Site PB)as Bs.
destruct(YgTl b lastb hdr ret(path_mapped _ _ _ _ M Bs)Fb Phase)
as(base & hp & m & u & lastu & HitU & U & SmallN & Reqs & Hu & LowBase & Space & Prefix & _ & Keep).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _ Hit HitU)as PU.
pose proof(YexQ pre u(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcqQ true en fin pre hdr ret Me Hp Cap Run To)as(rh & R & RL & RF).
destruct(YcqQ false en fin pre hdr ret Me Hp Cap Run To)as(bh & BH & BL & BF).
assert(Ru:Ya u(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
pose proof(Yf6t u lastu base hp m rh bh hdr ret(path_mapped _ _ _ _ M Us)
(YdRY start u M(Yad _ _ _ D)Us)(YdRX start u M(Yad _ _ _ D)Us)
Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)RL ltac:(pose proof(w2n_lt Yy);lia)BL ltac:(pose proof(w2n_lt Yy);lia)Prefix ltac:(lia)U)as Out.
destruct header_hash_spine as(Closed & Spine & _).
pose proof(YSE Ybso Yane Closed YfU Spine en u after_request_encoding(proj1 Me) (Yn _ _ _ _ _ _ To PU)eq_refl)as Path.
destruct(YrI _ _ _ _ _ Path _ _ U)as(zf & Same & Data);rewrite Run in Same;injection Same as <-.
unfold Yx in Data;injection Data as Mem G.
destruct After as(P & N);split;rewrite Mem,Out,Keep;try assumption;try(rewrite Yq by(pose proof(w2n_lt hdr);lia));lia.
Qed.
End Qbv2.

Module QaVV.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import Qa1N Qa6E QbCl Qba QaYA.
Import Qih Qdj Qa33 QbCp.
Import Qcv Qaz Qfd QaZ Qd5 Qbu Qci QeY.
Definition YdyS:=[seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second].
Definition Yav0(p:prog 64):=match p with DecCall key _ name _ _=>bool_decide(key=strlit "hdr" /\name=strlit "payload_header")|_=>false end.
Example header_scan_checked:
unique_route YdyS Yav0 Yec Yyk /\
spine_check YdyS Yav0 Yav0 Yec=true /\
Qag.Ylk no_reads(before_mark Yav0 Yec)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdO3 input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists bs hp,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Yo h hp /\
w2n(YE bs)+64<=w2n hp /\YrC h bs.
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct header_scan_checked as(U & Check & Read).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YjbK input ctxt s0 k st D Origin)as(bs & hp & G & H & Bound & Layout).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t & Run & Mg).
pose proof(Yf6 _(@YgZ _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
exists bs,hp;split;[rewrite Gl;exact G|split;[unfold Yo;rewrite Gl;exact H|split;[exact Bound|]]].
apply(Yant st h bs Layout);[rewrite(proj2(path_mapped _ _ _ _ M Site));symmetry;exact(proj2 Ms)|intros;rewrite Mem;reflexivity].
Qed.
End QaVV.

Module QcDo.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qih QcqJ Qbv2 Qa33 QbaK.
Import QaVV Qfd Qaz.
Theorem Yjc4 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists h hdr ret fin si pl bs,Yho start si /\reached QG.entry_call start Yyk h /\
let out:=set_var(strlit "hdr")ret(set_locals(locals h)fin)in
reached QG.entry_call start constructor_tail out /\reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys /\
Ya out(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\
YaG(w2n hdr)(globals out) /\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\Ycw out hdr /\memory out si=Word pl /\Yal2(memory out)pl /\w2n(YE bs)+64<=w2n hdr /\YrC out bs.
Proof.
intros D start Root Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yjc5 input ctxt s0 k sys D Root)
as(h & hp & si & pl & key & bs & arr & n & Digit & Site & Path & H & Hi & Table & Si & Obj & Key & Front & KeyHi & Gap & PlHi & BsHi & Bs & Slice & Arr & Count & Bound & Ord & Room & V).

destruct(YdO3 input ctxt s0 k h D Site)as(bs' & hp' & B' & H' & KeyEnd & Layout).
rewrite Bs in B';injection B' as <-;unfold Yo in H';rewrite H in H';injection H' as <-.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & b & Edge & Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as -> end.
pose proof(YaT _ _(proj1 header_excludes_system)YfU(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys(proj1 Mh) (proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof E as Origin;destruct E as(vs & Args & L & _)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(YfU,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in *;rename E into Run;exists h,hp,rv,last,si,pl,bs end.
assert(At:reached QG.entry_call start YfU entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si)by reflexivity.
pose proof(YaH _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in *;set(ret:=rv)in * end.
change(clock sys<=clock fin)in Cl.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+16<=w2n hp ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:Yw9 start hp a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as <-;lia).
exact(proj1(YaKo input ctxt s0 k entry fin hp si pl arr n ret lower a first second D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
split;[exact Digit|];split;[exact Site|split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|split;[lia|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]].
split;[exact(Ybx3 entry fin(w2n hp)ret(proj1 Mh)ltac:(exists hp;split;[exact H|lia])Run)|].
split;[change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(YfU,entry)(proj1 Mh)eq_refl _ _ Run);exact Bs|].
split;[exact(Yb9t input ctxt s0 k entry fin hp si pl arr n ret lower D At H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V Prior Saved Run ltac:(lia))|].
split;[change(memory fin si=Word pl);rewrite Keep by lia;exact Obj|].
split;[apply(YbmH(memory h)(memory fin)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hp);lia|].
split;[exact KeyEnd|]. apply(Yant h _ bs Layout).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros a Lo Top;apply Keep;lia.
Qed.
End QcDo.

Module QbJd.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import QcDo Qih Qa33.
Definition YcdS {F}(s:state 64 F)(si pl:word 64) :=
memory s si=Word pl /\Yal2(memory s)pl.
Lemma Yfjq {F}(s t:state 64 F)si pl(hi:word 64):
YcdS s si pl ->w2n si+96<=w2n pl ->w2n pl+64<=w2n hi ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->YcdS t si pl.
Proof.
intros(Obj & Slice)Gap End Keep;split;[rewrite Keep by lia;exact Obj|].
apply(YbmH(memory s)(memory t)pl Slice);intros off[->| ->];apply Keep;rewrite Yq;pose proof(w2n_lt hi);lia.
Qed.
Import Qfd Qaz.
Theorem Yjef input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists s hdr si pl bs,reached QG.entry_call start YnQ s /\reached YnQ s(Yh guestFn_process_unchecked_system_transaction)sys /\
Y7 s /\YaG(w2n hdr)(globals s) /\Ycw s hdr /\Ya s(strlit "si")si /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\Yho start si /\
w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\YcdS s si pl /\w2n(YE bs)+64<=w2n hdr /\YrC s bs.
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yjc4 input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(h & hdr & ret & fin & si & pl & bs & Digit & Bind & At & End & Si & Front & Gap & PlHi & BsHi & Floor & Bs & Tab & Obj & Slice & KeyEnd & Group).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in *.
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)constructor_tail out _ sys(proj1(path_mapped _ _ _ _ M At))eq_refl End));exact Bs. }
change(reached(Seq panLang.Skip Yqq)out(Yh guestFn_process_unchecked_system_transaction)sys)in End.
destruct(Yccr panLang.Skip Yqq out sys eq_refl eq_refl(proj1(path_mapped _ _ _ _ M At))End)as(s & Skip & Hit & Next).
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yd1g start out sys hdr lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At Hit)Next Floor Tab Prior Saved Cut)
as(v & Visit & Rest & Av & Fv & Sv & Kv & Tv).
destruct(Yd1e start v sys hdr M Visit Rest Av Fv Tv)
as(last & Reach & Tail & Al & Fl & Sl & Kl & Tl).
assert(Bend:FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
{ rewrite <-(proj2(Yam _ _(proj1 block_pointer_after_init)YnQ last _ sys(proj1(path_mapped _ _ _ _ M Reach))eq_refl Tail));exact Bsys. }
exists last,hdr,si,pl,bs;split;[exact Reach|split;[exact Tail|split;[exact Al|split;[exact Fl|split;[exact Tl|]]]]].
split;[unfold Ya;rewrite Sl,Sv;exact Si|split;[exact Bend|split;[exact Digit|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]]].
split.
- apply(Yfjq out last si pl hdr(conj Obj Slice)Gap ltac:(lia));intros a A Top;rewrite Kl,Kv;try reflexivity;lia.
- split;[exact KeyEnd|];apply(Yant out last bs Group).
+ rewrite(proj2(path_mapped _ _ _ _ M Reach));symmetry;exact(proj2(path_mapped _ _ _ _ M At)).
+ intros a Lo Top;rewrite Kl,Kv;try reflexivity;lia.
Qed.
End QbJd.

Module QbCq.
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
Import alignment.
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import QbWp QahC.
Import Qcgw QiM Qdq Qats.
Import Qba.
Import Qgz Qfl.
Example validation_before_workspace_exclusion:
List.forallb(YaE(Ylj "validate_header")Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ycgq {F} a b(s u:state 64 F)p:code s=Yi ->
Ylj "validate_header" (Seq a b)=false ->excludes_site(Ylj "validate_header")Ydm a=true ->
Ylj "validate_header" p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C Off Ex K Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ validation_before_workspace_exclusion _ _ _ _ C Ex Rest);congruence|eauto].
Qed.
Theorem Ya7M {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
Ylj "validate_header" p=true ->reached QG.entry_call start p u ->
exists ws,Yo(YcA start)ws /\FLOOKUP(globals u)Yg3=Some(ValWord ws).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycgq Yf2 _ entry u p(proj1 M0)eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(Ycgq Ymg _ a u p(proj1 Ma)eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(Ycgq YmB _ b u p(proj1 Mb)eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(Ycgq mpt_ssz_start _ c u p(proj1 Mc)eq_refl eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(Ycgq YBP _ d u p(proj1 Md)eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(YP _ _ _ _ Mpt Md)as Me.
change(reached(Seq Yab2 after_workspace)e p u)in T5.
destruct(Ycgq Yab2 _ e u p(proj1 Me)eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbnZ _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws(proj1 Me)H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- exact(Stable p u T6).
Qed.
End QbCq.

Module Qb8K.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import QiM QbJd QbCq QbCo Qih.
Import Qfd Qaz.
Theorem YjcP input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists out hdr si pl bs,reached QG.entry_call start Yo0 out /\reached Yo0 out(Yh guestFn_process_unchecked_system_transaction)sys /\
YaG(w2n hdr)(globals out) /\Ycw out hdr /\Ya out(strlit "si")si /\
FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\YcdS out si pl /\w2n(YE bs)+64<=w2n hdr /\YrC out bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(Yjef input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & (hp & fp & sp & P & O) & (floor & Ptr & Low & High) & T & Si & B & Digit & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya7M start s YnQ M(Yad _ _ _ D) (YGk _ _ D)eq_refl Visit)
as(ws & HpW & W).
specialize(Digit ws HpW).

pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M(Yad _ _ _ D)Visit)as Sc.
change(reached(Seq YK1 Yo0)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(q & u & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system)YK1 _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YK1,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
assert(Writes:YbHP en ws)by(exact(YaSw start en ws M At W)).
destruct(Ybke en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
destruct(YdS9 en mid hdr bs ws hp fp sp rv Ms P O Low Sc B ltac:(lia)T Writes Body)as(_ & Tout).
exists(set_locals(locals s)mid),hdr,si,pl,bs;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact Floor|split;[exact Tout|]]]].
split;[exact Si|split].
+ change(FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs));rewrite(Yao _ _(proj1 block_pointer_after_init)(Yxo,en)(proj1 Ms)eq_refl _ _ Body);exact B.
+ split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]].
split;[|split;[exact KeyEnd|]].
* apply(Yfjq s(set_locals(locals s)mid)si pl hdr Obj Gap ltac:(lia));intros a A Top;apply Keep;lia.
* apply(Yant s _ bs Group);[exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a Lo Top;apply Keep;lia].
Qed.
End Qb8K.

Module QcqM.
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
Import Qey QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH Qaw Qah.
Import QdK QmZ Qhp.
Import QcJ QbJd Qb8K QeY.
Import Qfd Qaz.
Theorem YeAG input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t hdr si pl bs,reached QG.entry_call start Yzu t /\reached Yzu t(Yh guestFn_process_unchecked_system_transaction)sys /\
YaG(w2n hdr)(globals t) /\Ycw t hdr /\Ya t(strlit "si")si /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\w2n pl+136<=w2n bs /\w2n bs<=w2n hdr /\YcdS t si pl /\w2n(YE bs)+64<=w2n hdr /\YrC t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(YjcP input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Site & Next & (floor & Ptr & Low & High) & Table & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M(Yad _ _ _ D)Prior Saved Site ltac:(pose proof(YaH _ _ _ _ Next);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbYw _ s sys(proj1 Ms)Next)as(t & Path & Rest).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_ & U & Ch & SlotCheck);destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite <-(f_equal snd Mg:globals last=globals t);exact(Yao _ _(proj1 block_pointer_after_init) (before_mark(Ylj "execute_block")Yo0,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(YaMq s last hp fp sp Ms P O Run);lia).
exists t,hdr,si,pl,bs;split;[eapply Yn;[exact Site|exact At]|split;[exact Rest|]].
split.
{ rewrite <-(f_equal snd Mg:globals last=globals t);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))]. }
split.
- apply(Yqm s t hdr hdr Table(N.le_refl _));[exact Gbs|rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
- split;[unfold Ya;rewrite SiT;exact Si|split;[rewrite Gbs;exact Bs|split;[exact Front|split;[exact Gap|split;[exact PlHi|split;[exact BsHi|]]]]]].
split;[|split;[exact KeyEnd|]].
+ apply(Yfjq s t si pl hdr Obj Gap ltac:(lia));intros;apply Keep;lia.
+ apply(Yant s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)|intros;apply Keep;lia].
Qed.
End QcqM.

Module QeC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QU QY.
Open Scope N_scope.

Definition withdrawal_inputs {F}(s:state 64 F)pl rows n bs:=
Ya s(strlit "pl")pl /\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\88<=w2n pl /\w2n pl+64<=w2n bs /\
sourceBase<=w2n rows /\w2n rows+44*w2n n<=w2n bs /\Yj s pl 48=panSem.Word rows /\Yj s pl 56=panSem.Word n.
End QeC.

Module QcqN.
Import QaW Qac Qbd Qc2.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map alist.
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
Import Qau QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QcqM QbJd QcJ QdB QaC QaX Qa33 QeC QbR QaYA Qgv QaM QY.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:
Ya entry(strlit "si")si ->YcdS entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->
w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yjd entry(Yh guestFn_process_unchecked_system_transaction)sys ->
exists s rows n,reached Yjd entry Yaq s /\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys /\
Yl s=Yl entry /\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj & rows & n & Rslot & Nslot & Rlow & End)Bs Gap Size Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & u & E1 & R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v |- _=>
destruct(Yhm _ _ _ Read)as(w & ->);destruct(YJV _ _ _ _ Read)as(x & X & W);
unfold Ya in X;rewrite Si in X;injection X as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
destruct(Ya5 _ _ _ _ R1)as[(Bad & _)|(p & u & E2 & R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in * end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yav;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import Qfd Qaz.
Theorem Yjds input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists s hdr pl rows n bs,reached QG.entry_call start Yaq s /\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys /\
YaG(w2n hdr)(globals s) /\Ycw s hdr /\w2n bs<=w2n hdr /\withdrawal_inputs s pl rows n bs /\w2n(YE bs)+64<=w2n hdr /\YrC s bs.
Proof.
intros D start Sys Cut Prior Saved.
destruct(YeAG input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(s & hdr & si & pl & bs & Visit & Next & Floor & T & Si & Bs & Front & Gap & PlHi & BsHi & Obj & KeyEnd & Group).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YoP YamO)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya5 _ _ _ _ Next)as[(Eq & _)|(q & t & Edge & Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(p & en & Call & Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjd,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in * end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yjd entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out & rows & n & R & Rsys & Eq & W).
exists out,hdr,pl,rows,n,bs;split;[exact(Yn _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(YrC(Yl out)bs);rewrite Eq;exact Group]]]]]]].
+ change(YaG(w2n hdr)(globals(Yl out)));rewrite Eq;exact Floor.
+ change(Ycw(Yl out)hdr);rewrite Eq;exact T.
- pose proof(YaT _ _(proj1 header_excludes_system)YamO _ _ sys(Ye5 _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QcqN.

Module Qhm.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import QbR Qgz.
Import Qg3 QeC QagF QaL Qf5 Qbd QaJ Qc7.
Lemma Yb4L {F}(s t:state 64 F)pl rows n bs:
withdrawal_inputs s pl rows n bs ->
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
(forall a,w2n a+8<=w2n bs -> memory t a=memory s a) ->withdrawal_inputs t pl rows n bs.
Proof.
intros(P & B & Lo & Hi & R & N & X & Y)L G W;split;[unfold Ya;rewrite L;exact P|split;[rewrite G;exact B|]].
split;[exact Lo|split;[exact Hi|split;[exact R|split;[exact N|]]]].
unfold Yj in *;rewrite !W by(rewrite Yq;pose proof(w2n_lt bs);lia);exact(conj X Y).
Qed.
Definition YbHS {F}(s t:state 64 F)(hdr:word 64):=
FLOOKUP(locals t)(strlit "pl")=FLOOKUP(locals s)(strlit "pl") /\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall a,w2n a+8<=w2n hdr ->memory t a=memory s a.
Lemma Yf6w {F}(s u t:state 64 F)hdr:
YbHS s u hdr ->YbHS u t hdr ->YbHS s t hdr.
Proof. intros(P & B & M)(Q & C & N);split;[congruence|split;[congruence|intros;rewrite N,M by assumption;reflexivity]]. Qed.
Definition Ycug(p:prog 64):=forall F(s sys:state 64 F)hdr bo,
mapped s ->YL0 s hdr bo ->reached p s sysbody sys ->
exists t,reached p s Yw4 t /\reached Yw4 t sysbody sys /\YL0 t hdr bo /\YbHS s t hdr.
Lemma YkdZ:Ycug Yw4.
Proof. intros F s sys hdr bo M L R;exists s;split;[constructor|split;[exact R|split;[exact L|repeat split;reflexivity]]]. Qed.
Lemma Ykd0 off value q:off<88 ->Ycug q ->Ycug(Seq(Store(Yfl(strlit "bo")off)value)q).
Proof.
intros Small Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- pose proof(YaT _ _(proj1 header_excludes_system) (Store(Yfl(strlit "bo")off)value)_ _ _(proj1 M)eq_refl Tail)as Bad;discriminate Bad.
- match goal with E:evaluate(Store _ _,_)=(None,?st) |- _=>pose proof E as Run;pose proof(Ygw6 _ _ _ _ _ _ M Layout Small E)as Kept;pose proof(YP _ _ _ _ E M)as Map;set(after:=st)in * end.
assert(Wt:YbHS s after hdr).
{ destruct Layout as(Bo & Low & (hp & H & End & Cap) & Tab);destruct(Ybi _ _ _ _ Run)as(L & G).
split;[rewrite L;reflexivity|split;[rewrite G;reflexivity|]].
intros a Size;apply(Ysh s after(Yfl(strlit "bo")off)value(bo+n2w off)%w(w2n bo)M(Ydy _ _ _ _ Bo));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact Run|lia]. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Yf6w _ _ _ _ Wt Last)))].
Qed.
Lemma YgFn k key sh args q:YUQ(YNN k)=true ->key<>strlit "pl" ->Ycug q ->
Ycug(DecCall key sh(YNN k)args q).
Proof.
intros Allowed Different Next F s sys hdr bo M Layout R.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & st & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)E Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Ye5 _ _ _ _(proj1 M)Edge)No Tail);discriminate.
- lazymatch goal with C:QJ.entry_call _ _ _ _ _ _,E:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(YfW2 k _ _ _ _ _ _ _ hdr bo M Layout C E)as Kept;pose proof(YP _ _ _ _ E M)as Map;pose proof(YcgA k _ _ _ _ _ _ _(proj1 M)C E)as G;
destruct(YaFL k _ _ _ _ _ _ _(w2n bo+88)(Yb66(w2n bo+88)(memory s))M C(proj1(proj2(proj2 Layout)))ltac:(auto)ltac:(intros a A;reflexivity)E)as(_ & Mem)end.
lazymatch type of Tail with reached _ ?entry _ _=>set(after:=entry)in * end.
assert(Wt:YbHS s after hdr).
{ split;[unfold after,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[apply G;auto|]].
intros a Size;apply Mem;pose proof(proj1(proj2 Layout));lia. }
destruct(Next F after sys hdr bo Map Kept Tail)as(t & At & Reach & LayoutT & Last).
exists t;split;[eapply Yn;[eapply reached_child;[constructor|exact Edge]|exact At]|exact(conj Reach(conj LayoutT(Yf6w _ _ _ _ Wt Last)))].
Qed.
Theorem Yb6L:Ycug YrY.
Proof. repeat first[apply YkdZ|apply Ykd0;[vm_compute;reflexivity|]|apply(YgFn BlockAllocate);[reflexivity|discriminate|]|apply(YgFn BlockList);[reflexivity|discriminate|]]. Qed.
End Qhm.

Module Qbef.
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
Import Qau QY QU Qat Qak Qdo Qan Qc8.
Import QcF.
Import QbR Qas7 QO4 Qcql Qaw QbY.
Import QeC QZ Qac QcJ.
Import Qhm.
Lemma Ya5g {F}(s a t:state 64 F)hdr hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->w2n hdr<=w2n hp ->
evaluate(YtI,s)=(None,a) ->evaluate(YpV,a)=(None,t) ->YbHS s t hdr.
Proof.
intros M P O Low Alloc Clear.
destruct(allocated_block_frontier s a hp fp sp M P O Alloc)as(B & Pa & Oa & Room).
pose proof(YP _ _ _ _ Alloc M)as Ma.
destruct(Yr6 s a(strlit "bo")88 hp(proj1 M)(proj1 P)(proj1(proj2 O))ltac:(vm_compute;reflexivity)Alloc)as(_ & _ & _ & G).
pose proof(YdhR s a(strlit "bo")88(proj1 M)Alloc)as Mem.
assert(La:locals a=locals s)by exact(Yam5 _ _ _ _ _ Alloc).
destruct(YbI _ _ _ _ _ Clear Logic.I)as(vs & pc & ls & rt & rv & mid & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite B in Args;injection Args as <-.
destruct(Y2T a mid 88 hp pc ls rt rv ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma)L(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yaa hp(n2w 88)));lia)Body)as(Globals & Words).
split;[cbn[set_locals locals];rewrite La;reflexivity|].
split;[change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Globals,G,!FLOOKUP_UPDATE;reflexivity|].
intros addr Size;change(memory mid addr=memory s addr);rewrite Words,Mem;[reflexivity|left;lia].
Qed.
Lemma YeNT {F}(s a t:state 64 F)pl rows n bs hp fp sp:
mapped s -> YaL s hp fp sp ->YbK hp fp sp ->w2n bs<=w2n hp ->
withdrawal_inputs s pl rows n bs ->
evaluate(YtI,s)=(None,a) -> evaluate(YpV,a)=(None,t) ->
withdrawal_inputs t pl rows n bs.
Proof.
intros M P O Low W Alloc Clear;destruct(Ya5g s a t bs hp fp sp M P O Low Alloc Clear)as(Pl & Bs & Keep).
exact(Yb4L s t pl rows n bs W Pl Bs Keep).
Qed.
End Qbef.

Module Qhx.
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
Import Qau QY QU Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import QbWG QbJb QbR Qg9 QJF QcL Qai Qw7 QjC QnT Qjm.
Import QcqN Qbef QeC.
Import QO4 Qdr QaDg QAb QZ Qae Qas7 QaI.
Import alignment.
Import Qhl.


Import Qfd Qaz.
Theorem Yjcw input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists t hdr bo hp fp sp pl rows n bs,reached QG.entry_call start YrY t /\reached YrY t(Yh guestFn_process_unchecked_system_transaction)sys /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n bo+88<=w2n hp /\YaL t hp fp sp /\YbK hp fp sp /\Ycw t hdr /\w2n bs<=w2n hdr /\withdrawal_inputs t pl rows n bs /\Yaj t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr /\YrC t bs.
Proof.
intros D start Sys Cut Prior Saved;destruct(Yjds input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & pl & rows & n & bs & At & R2 & Floor & T & Below & W & KeyEnd & Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ eapply(YkX Yid start s Yaq lower);try eassumption;try reflexivity;
try solve[exact(Yad _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaH _ _ _ _ R2);lia]. }
destruct A as(bo & fp & sp & P & O);destruct Floor as(old & Ptr & Low & High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as <-.
change(reached(Seq YtI(Seq YpV YrY))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad & _)|(p & a & E3 & R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YtI _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad & _)|(p & t & E4 & R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpV _ _ sys(Ye5 _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtI,_)=(None,_),B:evaluate(YpV,_)=(None,_) |- _=>destruct(Ya5c _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo & Room & Pa & Oa & Tab);
pose proof(YeNT _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(Ya5g _ _ _ hdr bo fp sp Ms P O Low A B)as(_ & _ & Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yaa bo(n2w 88)));lia).
assert(Z:Yj t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(YtI,s)=(None,?allocated),Clear:evaluate(YpV,?allocated)=(None,t) |- _=>
destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G & _);
exact(YdJM allocated t bo(proj1(YP _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yaj t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y5E;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:YrC t bs).
{ apply(Yant s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End Qhx.

Module Qe9.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QaZ Q6N.
Import Qgt Qbb Qf5 Qg3 QeB Qg9 Qb0 Qgs Qaw QaKw QfP QcL Qai Qw7 QjC QnT Qjm.
Import Qb2 Qhm QeC.
Import alignment.
Definition YTn {F}(s:state 64 F)(floor:N):=
exists lo buf stop,floor<=w2n lo /\Yo s stop /\aligned 3 buf /\w2n buf+64<=w2n stop<=w2n Yy /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s lo buf Yvp.
Lemma YaZp {F}(s t:state 64 F)floor:
mapped s ->Y7 s ->YaG floor(globals s) ->evaluate(YP3,s)=(None,t) ->
YTn t floor /\exists lo,floor<=w2n lo /\YbHS s t lo.
Proof.
intros M(hp & fp & sp & P & O) (old & Ptr & End & Hi)Run;rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Eq;subst pc.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ydk4 en mid hp rv M(proj1 P)(proj1 O)Hi(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf & stop & Stop & Al & Lo & BufAl & Space & Buf & Tables & Mem).
rewrite(proj1 M)in Look.
assert(Keys:forall key,key=strlit "bo" \/key=strlit "bs" ->FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
{ intros key K;destruct K as[->| ->];refine(Yao _ YQr _(Yh guestFn_bal_init,en) (proj1 M)_ _ _ Body);vm_compute;reflexivity. }
split.
- exists hp,buf,stop;exact(conj End(conj Stop(conj BufAl(conj Space(conj Buf Tables))))).
- exists hp;split;[exact End|split;[reflexivity|split;[apply Keys;auto|exact Mem]]].
Qed.
End Qe9.

Module QbbU.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QBU Qa0 Qabd Qdl Qik Qav QcN Qmo Qee.
Definition YdhZ source length:=discard "memcpy"[Op asm.Add[loc "blob";Const(n2w 1)];source;length].
Theorem YhCV {F}(s t:state 64 F)blob len source length:
mapped s ->Ya s(strlit "blob")blob ->eval s length=Some(ValWord len) ->w2n blob<=scratchStart ->
evaluate((YdhZ source length),s)=(None,t) ->
w2n len<=heapEnd+31 /\locals t=locals s /\globals t=globals s /\YdA s t(w2n blob+1)(w2n len).
Proof.
intros M Blob Nn Fit Run.
assert(Pos:w2n(blob+n2w 1)%w=w2n blob+1)by(apply Yq;change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(A:eval s(Op asm.Add[loc "blob";Const(n2w 1)])=Some(ValWord(blob+n2w 1)%w))by(cbn[loc eval OPT_MMAP];rewrite Blob;reflexivity).
assert(G:globals t=globals s)by(exact(globals_check_sound _ YzT(YdhZ source length)eq_refl s t _(proj1 M)Run)).
assert(L:locals t=locals s)by(exact(Yhv _ _ _ _ Run)).
assert(Bound:w2n len<=heapEnd+31).
{ destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[Op asm.Add[loc "blob";Const(n2w 1)];source;length]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A,Nn in Args;destruct(eval s(source))as[v|]in Args;[injection Args as <-|discriminate].
rewrite(proj1 M)in Look;destruct(YeHk _ _ _ _ _ _ _ _ _ _ _ installed_retention_memcpy Look)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycsu en z _ len rv M eq_refl eq_refl Call)end. }
split;[exact Bound|split;[exact L|split;[exact G|]]].
rewrite <-Pos;apply(Qee.copy_call_range s t(Op asm.Add[loc "blob";Const(n2w 1)]) (source)length(blob+n2w 1)%w(w2n len) (proj1 M)A);[rewrite n2w_w2n;exact Nn| | |exact Run].
all:change scratchStart with 2952790016 in Fit;change(heapEnd+31)with 33806089735 in Bound;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbbU.

Module QaJ8.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import Qav QbbU QaGs QaB QZ QJ Qp5 QaaL Q0c QLh QU.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition Ybbn:exp 64:=Op asm.Add[loc "n";Const(n2w 8)].
Definition YeaP:=match append_body with DecCall _ _ _ _(Seq _(Seq _ p))=>p|_=>Skip end.
Definition YbTU:=Seq(StoreByte(loc "blob")(loc "type_byte"))(Seq(YdhZ(loc "data")(loc "n"))YeaP).
Lemma YklF {F}(s t:state 64 F)dst src rv:evaluate(StoreByte dst src,s)<>(Some(panSem.Return rv),t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s dst)as[[[a]| |]|],(eval s src)as[[[w]| |]|];try discriminate;destruct(mem_store_byte _ _ _ _ _);discriminate. Qed.
Theorem YfqC {F}(s t:state 64 F)hp len ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->
evaluate(append_body,s)=(Some(panSem.Return ret),t) ->
exists(pub fin:state 64 F)(next:word 64),evaluate(YeaP,pub)=(Some(panSem.Return ret),fin) /\
memory t=memory fin /\globals t=globals fin /\globals pub=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs pub=memaddrs s /\be pub=be s /\
Ya pub(strlit "blob")hp /\Ya pub(strlit "n")len /\
w2n hp+w2n len+8<=w2n next /\w2n next<=w2n Yy /\
forall a,w2n a+8<=w2n hp ->memory pub a=memory s a.
Proof.
intros M H Hi Len Run;set(size:=(len+n2w 8)%w).
assert(V:eval s Ybbn=Some(ValWord(n2w(w2n size))))by(rewrite n2w_w2n;exact(Ybc s _ _(n2w 8)Len)).
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[Ybbn]YbTU,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Payload & ->).
cbn[extra.OPT_MMAP]in Args;rewrite V,n2w_w2n in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z size val(proj1 M)eq_refl Call)as(p & Ptr & Bound & Limit & -> & Mem & Gb)end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bound Hi)as Room.
set(b:=set_var(strlit "blob")(ValWord hp)(set_locals(locals s)z))in *.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Call M)).
assert(Lb:locals b=locals s |+(strlit "blob",ValWord hp))by reflexivity.
assert(Bb:be b=be s)by(exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Call))))).
change(memory b=memory s)in Mem.
change(globals b=globals s |+(strlit "heap_ptr",ValWord(Yaa hp size)))in Gb.
destruct(Ydl(StoreByte(loc "blob")(loc "type_byte"))_ _ _ _(fun a b w=>YklF a b _ _ w)Payload)as(u & Tag & More).
destruct(YaB(YdhZ(loc "data")(loc "n"))_ _ _ _ eq_refl More)as(pub & Copy & End).
assert(Blob:Ya b(strlit "blob")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
destruct(YDQ(loc "blob")(loc "type_byte")b u hp(w2n hp)1 Blob ltac:(lia)Tag)as(Lu & Gu & TagFrame).
assert(Bu:Ya u(strlit "blob")hp)by(unfold Ya;rewrite Lu;exact Blob).
assert(Nu:Ya u(strlit "n")len)by(unfold Ya;rewrite Lu,Lb,FLOOKUP_UPDATE;exact Len).
destruct(YhCV u pub hp len(loc "data")(loc "n")(YP _ _ _ _ Tag Mb)Bu Nu Hi Copy)as(Small & Lp & Gp & CopyFrame).
assert(Exact:w2n size=w2n len+8)by(unfold size;apply Yq;change(heapEnd+31)with 33806089735 in Small;change(dimword 64)with 18446744073709551616;lia).
exists pub,fin,(Yaa hp size);split;[exact End|split;[reflexivity|split;[reflexivity|split;[rewrite Gp,Gu;exact Gb|]]]].
assert(Dom:memaddrs pub=memaddrs s)by(exact(eq_trans(proj2(YP _ _ _ _ Copy(YP _ _ _ _ Tag Mb)))(eq_sym(proj2 M)))).
assert(Byte:be pub=be s)by(rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Tag))));exact Bb).
split;[exact Dom|split;[exact Byte|split;[unfold Ya;rewrite Lp;exact Bu|split;[unfold Ya;rewrite Lp;exact Nu|split;[lia|split;[exact Limit|]]]]]].
intros a Old;rewrite CopyFrame by(left;lia);rewrite TagFrame by(left;lia);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaJ8.

Module QcVc.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qb8k Qa71 QaJ QaF QaY.
Import QaX Qbd QaJ8 QaI QaO QcT Qak Qab Qac QaC QZ Qav QY.
Lemma YgwR {F}(s:state 64 F)bo off w:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yaj s bo off w ->
eval s(Ya7(strlit "bo")off)=Some(ValWord w).
Proof.
intros B(D & W);unfold Ya7;cbn[eval];rewrite(Ydy _ _ _ _ B);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[_|Bad];[|contradiction];change(Some(Val(Yj s bo off))=Some(ValWord w));rewrite W;reflexivity.
Qed.
Definition Yfqs(extra:bool):exp 64:=Op asm.Add
([Ya7(strlit "bo")56;Panop Mul[loc "k";Const(n2w 16)]]++if extra then[Const(n2w 8)]else[]).
Lemma Yfqt {F}(s:state 64 F)bo base idx extra:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yaj s bo 56 base ->Ya s(strlit "k")idx ->
let slot:=(base+idx*n2w 16)%w in
eval s(Yfqs extra)=Some(ValWord(if extra then(slot+n2w 8)%w else slot)).
Proof.
intros B Field Id;pose proof(YgwR _ _ _ _ B Field)as LoadedValue;destruct extra;cbn[loc Yfqs List.app eval extra.OPT_MMAP];
rewrite LoadedValue,Id.
- change(Some(ValWord(base+(idx*n2w 16+n2w 8))%w)=Some(ValWord((base+idx*n2w 16)+n2w 8)%w));rewrite WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(base+(idx*n2w 16+n2w 0))%w)=Some(ValWord(base+idx*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YfqA {F}(s t:state 64 F)bo base idx blob bytes rv:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
Yaj s bo 56 base ->Yaj s bo 64 idx ->Ya s(strlit "blob")blob ->Ya s(strlit "n")bytes ->
let slot:=(base+idx*n2w 16)%w in(bo+n2w 56)%w<>slot ->
evaluate(YeaP,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\memory t(bo+n2w 64)%w=panSem.Word(idx+n2w 1)%w /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a.
Proof.
intros B Array Count Blob Nn slot Apart Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Read & Writes & ->).
change(eval s(Ya7(strlit "bo")64)=Some v)in Read;rewrite(YgwR _ _ _ _ B Count)in Read;injection Read as <-.
set(b:=set_var(strlit "k")(ValWord idx)s)in *.
assert(Id:Ya b(strlit "k")idx)by apply YaS.
destruct(YcM _ _ _ _ _ _ Writes)as(u & S0 & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & S8 & More).
destruct(YcM _ _ _ _ _ _ More)as(last & SN & End).
destruct(Ybi _ _ _ _ S0)as(Lu & Gu);destruct(Ybi _ _ _ _ S8)as(Lz & Gz);destruct(Ybi _ _ _ _ SN)as(Lw & Gw).
assert(BlobB:Ya b(strlit "blob")blob)by(apply Yav;[discriminate|exact Blob]).
destruct(YbE _ _ _(loc "blob")_ _(Yfqt b bo base idx false B Array Id)BlobB S0)as(_ & W0 & F0).
assert(Au:Yaj u bo 56 base).
{ destruct Array as(D & W);split;[rewrite(proj1(evaluate_invariants _ _ _ _ S0));exact D|unfold Yj;rewrite F0 by exact Apart;exact W]. }
assert(Nu:Ya u(strlit "n")bytes)by(unfold Ya;rewrite Lu;apply Yav;[discriminate|exact Nn]).
destruct(YbE _ _ _ _ _ _(Yfqt u bo base idx true ltac:(rewrite Gu;exact B)Au ltac:(unfold Ya;rewrite Lu;exact Id)) (Ybc u _ _(n2w 1)Nu)S8)as(_ & W8 & F8).
destruct(YbE _ _ _ _ _ _(Ydy z _ bo 64 ltac:(rewrite Gz,Gu;exact B)) (Ybc z _ _(n2w 1)ltac:(unfold Ya;rewrite Lz,Lu;exact Id))SN)as(_ & Wn & Fn).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
split;[exact(eq_trans Gw(eq_trans Gz Gu))|split;[exact Wn|]].
intros a X Y Z;change(memory last a=memory s a);rewrite Fn by exact Z;rewrite F8 by exact Y;rewrite F0 by exact X;reflexivity.
Qed.
End QcVc.

Module QcVd.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Theorem YjZq {F}(s t:state 64 F)cap bs tab(owns:word 64->N->Prop):
Yxu s cap bs tab owns ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n cap ->
(forall base bytes,owns base bytes ->YS base bytes b n) ->
forall a,YA b n a ->memory t a=memory s a) ->
Yxu t cap bs tab owns.
Proof.
intros(Bs & (D & S) & Floor & Gap & Fit & Outside & Rows)Gl Dom Byte Keep.
assert(BLo:88<=w2n bs)by(assert(88<=w2n YF)by(vm_compute;discriminate);lia).
split;[rewrite Gl;exact Bs|split;[split;[rewrite Dom;exact D|unfold Yj in *;rewrite <-S;apply(Keep bs 80 BLo ltac:(lia)ltac:(lia)Outside);unfold YA;rewrite Yq by(pose proof(w2n_lt cap);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Rows as[Empty|(ks & ns & ord & half & pos & next & Sep & Ready & Range & Count & Min & Ak & An & Ao & End)].
- left;pose proof Empty as(ks & ns & ord & half & _ & _ & _ & _ & _ & _ & _ & _ & Sep).
apply(YMd s t cap cap tab _ _ _ Empty(N.le_refl _)Dom);intros i I;unfold Yj;apply(Keep tab 88 ltac:(lia)ltac:(lia)Fit(fun base bytes Own=>proj1(Sep base bytes Own)));unfold YA;rewrite Yq by(pose proof(w2n_lt cap);lia);lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(YaHm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold YkQ;lia)Dom Byte).
pose proof Ready as((Lay & _) & _);pose proof Lay as((NF & NE & _) & KF & KE & _).
intros b n a Member Cell;apply(Keep b n);try exact Cell.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+ exact(table_segments_fit s tab ks ns ord pos 20 24(2*half)cap Lay End b n Member).
+ intros base bytes Own;destruct(Sep base bytes Own)as(HT & HK & HN & HO);destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
End QcVd.

Module QbbV.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import Qa5g QbH QjW Q5C Qaat QPd Qao9 QLH.
Import QbR3 QaCd Qb8I QasI QYX QaaL Qp5.
Import QLh QZ QY Qak Qaq QcVc QaJ8 QcVd Qct.
Theorem YgWu {F}(s t:state 64 F)hp bo arr idx bs tab(owns:word 64->N->Prop)len rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yaj s bo 56 arr ->Yaj s bo 64 idx ->
w2n bo+72<=w2n arr ->w2n arr+128<=w2n hp ->w2n idx<8 ->owns bo 72 ->owns arr 128 ->
Yxu s hp bs tab owns -> evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
exists next,Yo t next /\w2n hp+w2n len+8<=w2n next<=w2n Yy /\
globals t=globals s |+(strlit "heap_ptr",ValWord next) /\Yaj t bo 64(idx+n2w 1)%w /\
Yaj t bo 56 arr /\Yxu t next bs tab owns.
Proof.
intros M H Hi Len Bo A K Sp Fit Ix Out Arr Rows Run.
destruct(YfqC s t hp len rv M H Hi Len Run)as(pub & fin & next & Publish & Mt & Gt & Gp & Dom & Byte & Blob & Nn & Room & Limit & Keep).
assert(Fields:forall off w,off+8<=72 ->Yaj s bo off w ->Yaj pub bo off w).
{ intros off w Inside(D & W);split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yq;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(YfqA pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G & Count & Mem).
assert(Gl:globals t=globals s |+(strlit "heap_ptr",ValWord next))by(now rewrite Gt,G,Gp).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Prior:forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a).
{ intros a Low X Y Z;rewrite Mt,Mem by assumption;exact(Keep a Low). }
exists next;split;[unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Gl|split]]].
- split;[rewrite D;exact(proj1 K)|unfold Yj;rewrite Mt;exact Count].
- split.
+ split;[rewrite D;exact(proj1 A)|unfold Yj;rewrite Prior;[exact(proj2 A)|rewrite Off by lia;lia|exact Ne| |]].
all:intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
+ apply(YaNI t hp next bs tab owns);[|lia].
apply(YjZq s t hp bs tab owns Rows ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)D B).
intros b n _ _ Stop Apart a[Lo End].
destruct(Apart bo 72 Out)as[O|O];destruct(Apart arr 128 Arr)as[Away|Away];apply Prior;try lia;
intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
Qed.
End QbbV.

Module QcqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.

Import Qcp QfN Qev QcgF QaI9 QaI8 Qx0 Qah.

Local Opaque guestAst Yi.
Import Qjk QGp Q3m Q16 QfW Qcm Qba Qc8.
Theorem YlQl input ctxt s0 k sys en t base limit bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yy ->w2n limit<=w2n base ->YDP en limit bs tab ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop /\w2n base<=w2n stop<=w2n Yy /\YDP t limit bs tab.
Proof.
intros D start Sys Site Hp Hi Within L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Ce.
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
destruct(Yhk after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YcgE en t limit bs tab L);[|exact Dom|exact Byte|].
- exact(Yao _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- intros a Above Below;apply(YjH en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi ltac:(lia)Nib);try assumption;lia.
Qed.
End QcqO.

Module QaVW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import panLang.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import SourceSemantics.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.

Import Qcp QfN Qev QcgF QaI9 QaI8 Qx0 Qah.

Local Opaque guestAst Yi.
Import Qjk QGp Q3m Q16 QfW Qcm Qba Qc8.
Import Qth.
Theorem YgWn input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yy ->YDP en base bs tab ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop /\w2n base<=w2n stop<=w2n Yy /\YDP t stop bs tab /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Ce.
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & Bo & Nib & Older).
pose proof L as(B & Slot & Low & Gap & Fit & Status);rewrite B in Bo;injection Bo as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YjH en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yhk after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop & H & Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YfvK t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YcgE en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yao _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yao _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaVW.

Module QbaL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp.
Import Qau Qaj Qaf QaW Q16.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QcqO QfW Qjk QPq Q34 QcF.
Import QjW Q0c Q4r QLh Qaat QaVW QcDk QI8 Qba Qah Qmv.
Import QaU7.
Definition YcyZ(checked:bool):=if checked then Yh guestFn_process_checked_system_transaction else Yh guestFn_process_unchecked_system_transaction.
Theorem YkJi(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YcyZ checked)sys ->
reached(YcyZ checked)sys block_lookup_tail st ->
Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yxu st cap bs tab owns ->w2n cap+24<=w2n hp ->
Yo st hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
exists stop,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\Yxu t stop bs tab owns /\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals st)(strlit "ts") /\
forall a,w2n cap<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(YoL block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- exists hp;split;[change(Yo(Yl t)hp);rewrite Frame;exact Hp|split;[lia|split]].
+ change(Yxu(Yl t)hp bs tab owns);rewrite Frame;exact(YaNI st cap hp bs tab owns Rows ltac:(lia)).
+ split;[change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl st))(strlit "ts"));rewrite Frame;reflexivity|intros a _ _;change(memory(Yl t)a=memory(Yl st)a);rewrite Frame;reflexivity].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact Ms).
assert(Re:Yxu en cap bs tab owns)by(change(Yxu(Yl en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(Ybcw input ctxt s0 k sys key D Root Target)|exact(Y7Y input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(Yn _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")Ydm(YcyZ checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 Qmv.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(YgPc en fin hp owner tab key v owns Me(YaNI en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YdIq en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp & Hm & Am & Span & Rm).
pose proof(proj1(YhLK en fin cap owner tab hp v Me(YbLu _ _ _ _ _ Re)He Hi Room Mark))as KeepMark.
assert(Rb:Yxu before markhp owner tab owns)by(change(Yxu(Yl before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yo before markhp)by(change(Yo(Yl before)markhp);rewrite Next;exact Hm).
pose proof(YaN _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(YfCN input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YbLu _ _ _ _ _ Rb)U P End ltac:(lia))|exact(YgWn input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YbLu _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yo last stop /\ w2n markhp<=w2n stop<=w2n Yy /\YDP last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:Yxu last markhp owner tab owns)by(apply(YbUL before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact H|split;[lia|split]].
+ change(Yxu(Yl t)stop owner tab owns);rewrite Exit;exact(YaNI last markhp stop owner tab owns Rl(proj1 Lim)).
+ split.
* change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl st))(strlit "ts"));rewrite Exit,<-Frame.
change(FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Ts.
change(FLOOKUP(globals(Yl before))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Next.
exact(Yao(strlit "ts")setter_member(proj1(YaMv _(or_introl eq_refl))) (Yh guestFn_record_pre_state_read,en)(proj1 Me) (proj2(YaMv _(or_introl eq_refl)))_ _ Mark).
* intros a Lo Top;change(memory(Yl t)a=memory(Yl st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by lia;change(memory(Yl before)a=memory en a);rewrite Next;exact(KeepMark a Lo Top).
Qed.
End QbaL.

Module Qfy.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import QbbU QaGs QaB QZ Qp5 Q0c QLh QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition YJu buf bo arr b n:=
YaLq buf b n \/ (b=bo /\n=72) \/ (b=arr /\n=128).


Lemma YeaR {F}(s t:state 64 F)rv:
evaluate(append_body,s)=(Some(panSem.Return rv),t) ->exists n,Ya s(strlit "n")n.
Proof.
intro Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & z & fin & Args & _).
change(extra.OPT_MMAP(eval s)[Ybbn]=Some vs)in Args.
cbn[extra.OPT_MMAP Ybbn loc eval]in Args.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|]eqn:N in Args;try discriminate Args;exists n;exact N.
Qed.
End Qfy.

Module QbhF.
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
Theorem Ygas input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b hdr bo arr,reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\YL0 b hdr bo /\w2n bo+88<=w2n arr /\YnG b bo(w2n arr+128)[(56,arr);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved;destruct(YcUh input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & At & From & Bo & Low & Room & P & O & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YL0 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:YnG s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YdM5 s sys bo Ms F0 From)as(u & First & Ru & Fu).
destruct(YdN3 u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v & arr & Second & Rv & Gap & Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YdRN v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb & Third & Rb & Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(YgwO _ s sys hdr bo Ms L From)as(b & B & Next & Kept).
pose proof(YdUg s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOA _ _ hdr bo Mb A Kept H)as Layout;pose proof(YbOz _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap AfterFields)))].
Qed.
End QbhF.

Module QnZ.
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
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh Qac.
Import QYX QjW Qaat Qrw Qb4 Qaz.
Import Qfy QbhF QdT.
Definition YHV {F}(s:state 64 F)bo arr idx :=
exists hp buf bs tab,Yo s hp /\ FLOOKUP(globals s)sk_key=Some(ValWord buf) /\
88<=w2n buf /\w2n bo+88<=w2n arr /\YnG s bo(w2n arr+128)[(56,arr);(64,idx)] /\
Yxu s hp bs tab(YJu buf bo arr).
End QnZ.
