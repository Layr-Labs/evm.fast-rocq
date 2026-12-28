From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0018 ProofBatch0026 ProofBatch0038 ProofBatch0046 ProofBatch0014 ProofBatch0015 ProofBatch0043 ProofBatch0042 ProofBatch0047 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0007 ProofBatch0033 ProofBatch0024 ProofBatch0034 ProofBatch0023 ProofBatch0006 ProofBatch0049 ProofBatch0037 ProofBatch0036 ProofBatch0001 ProofBatch0035 ProofBatch0009 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0019 ProofBatch0053 ProofBatch0051 ProofBatch0030 ProofBatch0012 ProofBatch0028 ProofBatch0044 ProofBatch0003 ProofBatch0008 ProofBatch0031 ProofBatch0011 ProofBatch0010 ProofBatch0041 ProofBatch0025 ProofBatch0027 ProofBatch0045 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qym.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbR Qah Qax QaU Qct Qba Qbk QQ Qaf QJ Qaa QG Qby QcG Qez Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Example output_init_after_tail:
forallb(cut_entry Yd6 Yid YLF)(functions guestAst)=true /\
Ye0 Yd6 Yid YLF QG.entry_call=true /\
Ye0 Yd6 Yid YLF Yaq=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_init_observer:
forallb(YaE Yid Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylmj {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq s ->Yo s hp ->
exists key,w2n key+64<=w2n hp /\forall p u,reached Yaq s p u ->FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(YcUj start st M Base Reach)as(key & Buf & Floor).
destruct(Yo8 Yid Yec st s Yaq(w2n key+64)
output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old & Ptr & Bound & Hi).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
exists key;split;[exact Bound|intros p u R];destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _).
rewrite(proj2(Yam _ _ Table _ _ _ _ C Stable(Yn _ _ _ _ _ _ Sub R)));exact Buf.
Qed.
End Qym.

Module QaD.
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
Import QaB QT QU QN Qae Qat QaM Qik.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbb Qfz Qcp8 QbY Qby QQ Qad.
Definition YbC:N:=524288.
Definition YH:N:=YbC*32.
Definition YdBW g(buf log stop:word 64):=
FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\
FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma Yjlq {F}(s t:state 64 F)buf ret:
mapped s ->Yo s buf ->w2n buf<=w2n Yy ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->
exists log stop,YdBW(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+YH<=w2n stop<=w2n Yy.
Proof.
intros M H Hi Run;destruct(YaB Ybk7 Ybnj s t ret eq_refl Run)as(a & Key & Rest).
set(log:=Yaa buf(n2w 64));destruct(Yr6 s a(strlit "sk_buf")64 buf(proj1 M)H Hi eq_refl Key)as(Gap & Limit & _ & Ga);fold log in Gap,Limit,Ga.
destruct(YaB(Assign Global(strlit "journal_cap")(Const(n2w YbC)))_ a t ret eq_refl Rest)as(b & AssignCap & More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w YbC)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as <-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w YbC))a)in *.
destruct(YaB(YbB7 "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)]))_ b t ret eq_refl More)as(c & Alloc & End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a |+ (strlit "journal_cap",ValWord(n2w YbC))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(Yk2(strlit "journal")YH,b)=(None,c)).
{ unfold YbB7 in Alloc;unfold Yk2;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=Yaa log(n2w YH));destruct(Yr6 b c(strlit "journal")YH log(eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M))Hb Limit eq_refl ConstAlloc)as(Span & Bound & _ & Gc);fold stop in Span,Bound,Gc.
destruct(YaB(Assign Global(strlit "journal_n")(Const(n2w 0)))_ c t ret eq_refl End)as(d & N & Tail).
destruct(YaB(Assign Global(strlit "ts")(Const(n2w 0)))_ d t ret eq_refl Tail)as(e & T & Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _ <-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as <-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as <-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold YdBW;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End QaD.

Module QbWK.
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
Import QG QT QN QJ QQ Qby QaD2 Qct QaM Qe7 Qbb Qlm Qae Qad QaS Qag Qah QcA Qaf QhG Qab Qdr QaB Qty Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaD Qfz.
Theorem YkN9 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf log stop,YdBW(globals t)buf log stop /\w2n buf+64<=w2n log /\w2n log+YH<=w2n stop<=w2n Yy.
Proof.
intros M Base Site Run.
destruct(YgP _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(YrI _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start Ybk7 u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YAX Yc9R(proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u Ybk7 M Base(YeeD _ _)Here)
as(hp & H & _ & Lim & _).
destruct(Yjlq u last hp ret(path_mapped _ _ _ _ M At)H Lim Body)as(log & stop & Facts).
exists hp,log,stop;exact Facts.
Qed.
End QbWK.

Module QeH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR QT Qah QaU Qba QaD Qbk QQ Qaf QJ Qfj QaS QbG QbWK QbB Qaa QN QG Qym Qby QcG Qc0 Qad Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Theorem YBd {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yec st ->
exists buf log stop,YdBW(globals st)buf log stop /\w2n buf+64<=w2n log /\w2n log+YH<=w2n stop<=w2n Yy.
Proof.
intros M Base Site.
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
exact(YkN9 start _ last v M Base E Run).
Qed.
Definition Y3l key:=keeps_key key Ydm Yec=true /\
forallb(Qah.entry_ok key Ydm)(functions guestAst)=true.
Example journal_globals_fixed:Y3l(strlit "journal") /\Y3l(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeCH {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq s ->Yo s hp ->
exists buf log,w2n buf+64<=w2n log /\w2n log+YH<=w2n hp /\
forall p u,reached Yaq s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Reach)as C.
destruct(YBd start st M Base Reach)as(buf & log & stop & (Sk & J & Cap & Ptr) & Gap & Low & Limit).
assert(Floor:YaG(w2n log+YH)(globals st))by(exists stop;auto).
destruct(Yo8 Yid Yec st s Yaq(w2n log+YH)
output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old & P & Bound & Hi).
unfold Yo in H;rewrite H in P;injection P as <-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(Yn _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,Y3l key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yam _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Table & _);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End QeH.

Module Qaob.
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


Import Qym QgG Qrw.
Example output_tail_keeps_record:
forallb(Qah.entry_ok(strlit "bo")YbLq)(functions guestAst)=true /\
keeps_key(strlit "bo")YbLq YrY=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeAL input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo /\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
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
destruct(Ylmj start s bo M(Yad _ _ _ D)At(proj1 P))as(key & Order & Stable).
destruct Tab as(bs & tab & Bs & Slot & Lo & Fit & Top & Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=Yi)by(exact(Ye5 _ _ _ _(Ye5 _ _ _ _(proj1 Ms)E3)E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(Yam _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
- rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ Ct(eq_refl:keeps_key(strlit "bs")Ydm YrY=true)R4));exact Bs.
Qed.
End Qaob.

Module QbqV.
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


Import Qym QgG Qrw.
Import QeH QaD Qaob.
Theorem YdAM input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log /\w2n log+YH<=w2n bo.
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
destruct(YeCH start s bo M(Yad _ _ _ D)At(proj1 P))as(key & log & Order & Bound & Stable).
destruct(Stable _ _ R2)as(J & Cap & Sk).
assert(Ct:code t=Yi)by(exact(Ye5 _ _ _ _(Ye5 _ _ _ _(proj1 Ms)E3)E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(Yam _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
Qed.
End QbqV.

Module Qck.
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
Import QaXJ QnZ QbqV QaD.
Definition journal_output_regions key log bo arr b n:=YJu key bo arr b n \/ (b=log /\n=YH).
Definition YEB {F}(s:state 64 F)bo arr idx:=
exists hp key log bs tab,Yo s hp /\FLOOKUP(globals s)sk_key=Some(ValWord key) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
88<=w2n key /\w2n key+64<=w2n log /\w2n log+YH<=w2n bo /\w2n bo+88<=w2n arr /\
YnG s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yxu s hp bs tab(journal_output_regions key log bo arr).
Lemma YanA {F}(s:state 64 F)bo arr idx:YEB s bo arr idx ->YHV s bo arr idx.
Proof.
intros(hp & key & log & bs & tab & H & Sk & J & Cap & Low & Before & End & Gap & Out & Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(YfvI _ _ _ _ _ _(fun b n P=>or_introl P)Rows).
Qed.
Theorem YhH3 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall b hdr bo arr,reached QG.entry_call start YaW b ->reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys ->
YL0 b hdr bo ->w2n bo+88<=w2n arr ->YnG b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->
exists first,reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\
Yl first=Yl b /\(first=sys \/Y0G Yk9 b YqL first sys) /\YEB first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ydsd Yk9 YqL b sys(path_mapped _ _ _ _ M Visit)Next)as(first & At & Frame & Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YL0 first hdr bo)by(change(YL0(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:YnG first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(YnG(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog & Low & Floor & Table).
destruct(YmH input ctxt s0 k first _ first D Root(reached_root _ _))as(bs & B & K).
pose proof Table as(q & tab & G & Slot & Sp & TabGap & Fit & _ & Tight & Empty);rewrite B in G;injection G as <-.
set(key:=YE bs)in *.
assert(Initial:Ycw first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp & H & Fits & High).
destruct(YdAM input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v & m & u & R & _ & Eq & _ & Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaH _ _ _ _ Reach);lia])U P)as(key0 & log & bo0 & Sk & J & Cap & Bo0 & Before & Past).
rewrite K in Sk;injection Sk as <-;rewrite Bog in Bo0;injection Bo0 as <-.
assert(Own:exists bs' tab',Yxu first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(Ygty first key hp _ Initial ltac:(lia));intros u n[[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia.
- apply(Ygty first hdr hp _ Table ltac:(lia));intros u n[[[-> _]|[[-> _]|[-> _]]]|[-> _]];lia. }
destruct Own as(q & t & Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as <-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End Qck.

Module Qhi.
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
Import Qfd Qaz.
Theorem YeAw input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b hdr bo arr pl rows n bs,reached QG.entry_call start YaW b /\reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\YL0 b hdr bo /\w2n bo+88<=w2n arr /\YnG b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs /\w2n(YE bs)+64<=w2n hdr /\YrC b bs /\YTn b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(Yjcw input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s & hdr & bo & hp & fp & sp & pl & rows & n & bs & At & From & Bo & Low & Room & P & O & Tab & Below & W & Zero & KeyEnd & Group).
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
destruct(Yb6L _ s sys hdr bo Ms L From)as(b & B & Next & Kept & (Pl & Bs & Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Yb4L s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:YrC b bs).
{ apply(Yant s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(YdUg s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yap4 start b lower M(Yad _ _ _ D)Prior Saved Full ltac:(pose proof(YaH _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YP3 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YP3,_)=(None,_) |- _=>pose proof(YbOA _ _ hdr bo Mb A Kept H)as Layout;pose proof(YbOz _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(YaZp _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder & lo & Limit & Pt & Bt & Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YTn ?st _=>set(post:=st)in * end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Yb4L b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:YrC post bs)by(apply(Yant b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Ye5 _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qhi.

Module Qe3.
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
Theorem YajB input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists b first(hdr:word 64)bo arr pl rows n bs,reached QG.entry_call start YaW b /\
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first /\
Yl first=Yl b /\(first=sys \/Y0G Yk9 b YqL first sys) /\
YEB first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\w2n(YE bs)+64<=w2n hdr /\w2n hdr<=w2n bo /\YrC first bs /\YTn first(w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(YeAw input ctxt s0 k sys lower D Sys Cut U P)as(b & hdr & bo & arr & pl & rows & n & bs & Visit & Next & Layout & Gap & Out & W & KeyEnd & Group & Builder).
destruct(YhH3 input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first & At & Frame & Which & J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(YrC(Yl first)bs /\YTn(Yl first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End Qe3.

Module Qeb.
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
Import QeB QaRA.
Lemma YcJ0 {F}(s:state 64 F)rows buf:
forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi & _ & R & _ & H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:
initialized_builder_tables s lo buf rows ->List.In row rows ->
exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab /\w2n tab+88<=w2n last<=w2n buf /\
YyJ s last tab(builder_size row)(builder_stride row)YzC.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi & Root & Room & New & More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(YcJ0 s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In)as(tab & last & R & L & Bound & E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition YtV(regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf /\n=64).


Lemma YhRi regions buf size:
size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->
forall a,Yct buf size a ->exists b n,YtV regions buf b n /\YA b n a.
Proof.
intros Limit A Fits a(j & J & ->);exists buf,64;split;[right;auto|].
unfold YA;rewrite(Ynn buf size j ltac:(lia)J).
apply aligned_w2n in A;change(w2n buf mod 8=0)in A.
pose proof(N.div_mod(w2n buf)8 ltac:(discriminate));lia.
Qed.
End Qeb.

Module QcV.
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
Import alignment.
Import Qds QcD Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Import QjW QaO Qco.
Import Qar Qbx.
Lemma YahB {F}(s:state 64 F)hp owns xs ys:
(forall r,List.In r ys ->List.In r xs) ->YdC s hp owns xs ->YdC s hp owns ys.
Proof. intros In(A & B);split;[intros r I;exact(A _(In _ I))|intros r q I J;exact(B _ _(In _ I)(In _ J))]. Qed.
Lemma YwA {F}(s t:state 64 F)hp stop owns rows:
YdC s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->YV r b n ->YA b n a ->memory t a=memory s a) ->
YdC t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yfr s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma Ycoa {F}(s t:state 64 F)hp stop owns rows:
YdC s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->
YdC t stop owns rows.
Proof.
intros Gr Grow D B W;apply(YwA s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S[Lo Hi].
destruct(proj1 Gr r In)as(Ready & Away);destruct(Yc1 s hp r seg bytes Ready S)as(_ & End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End QcV.

Module QFq.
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
Import Qbx QaT QcV Qdk Qa4.
Lemma YeM3 {F}(s:state 64 F)hi items:forall lo,
ordered_instances s lo hi items ->List.NoDup(map Yv items).
Proof.
induction items as[|r rs IH];intros lo H;[constructor|];destruct H as(stop & Low & End & Ready & More).
constructor;[|exact(IH stop More)];intro InR;apply in_map_iff in InR as(q & Same & Q).
destruct(Y8k _ _ _ _ q More Q)as(limit & Bound & _);rewrite Same in Bound;lia.
Qed.
Lemma Ydc0 {F}(s t:state 64 F)hp stop owns old fresh:
YdC s hp owns old ->List.NoDup(map Yv old) ->
w2n hp<=w2n(Yaa hp(n2w 72)) ->ordered_instances t(Yaa hp(n2w 72))stop fresh ->
List.NoDup(map Yv(old++fresh)).
Proof.
intros G ND Next R;rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(YeM3 _ _ _ _ R).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(Y8k _ _ _ _ q R Q)as(limit & Bound & _);rewrite Eq in Bound.
pose proof(proj1(proj1 G p P))as Ready.
assert(Seg:YV p(Yv p)88)by(left;auto).
destruct(Yc1 s hp p _ _ Ready Seg);lia.
Qed.
End QFq.

Module Qas.
Import Base.
Import words.
Import lemmas.
Import QZ.
Open Scope N_scope.

Inductive builder_region :=
| BuilderArena(base:word 64)
| BuilderKeyBuffer(buf:word 64).

Coercion BuilderArena : word >-> builder_region.

Definition YoM region:=match region with BuilderArena base|BuilderKeyBuffer base=>base end.
Definition Ypo region(tx:word 64):=match region with
|BuilderArena _=>tx|BuilderKeyBuffer buf=>(buf+n2w 64)%w end.
Definition YbDi region(buf:word 64):=match region with
|BuilderArena base=>w2n base<=w2n buf|BuilderKeyBuffer key=>key=buf end.
Lemma YhNW region tx buf:
YbDi region buf ->w2n buf+64<=w2n tx ->
w2n(YoM region)<=w2n buf /\w2n buf+64<=w2n(Ypo region tx).
Proof.
destruct region as[base|key];cbn[YbDi YoM Ypo];intros Bound End;[lia|subst key].
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qas.

Module Qbn.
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
Import QFq.
Import Qas.
Definition Ybp(bs pl rows n log bo arr:word 64)(region:builder_region)(hp b:word 64)(len:N):Prop:=
(b=bs /\len=80) \/(b=pl /\len=64) \/(b=rows /\len=44*w2n n /\0<w2n n) \/
journal_output_regions(YE bs)log bo arr b len \/(b=YoM region /\len=w2n(Ypo region hp)-w2n(YoM region)) \/(b=n2w 88 /\len=w2n bs+80-88).
Definition YEJ {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log builder buf items,Yo s hp /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
initialized_builder_tables s builder buf Yvp /\w2n arr+128<=w2n builder /\w2n buf+64<=w2n hp /\
List.Forall2(YaP s bs)(block_rows++[YaC])items /\
YdC s hp(Ybp bs pl rows n log bo arr builder hp)items /\
List.NoDup(map Yv items) /\forall b len,Ybp bs pl rows n log bo arr builder hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem Ybwg {F}(caller s:state 64 F)(hdr:word 64)bs pl rows n bo arr:
Yl s=Yl caller ->withdrawal_inputs caller pl rows n bs ->YrC s bs ->
w2n(YE bs)+64<=w2n hdr ->w2n hdr<=w2n bo ->
Qb4.installed_key_address s ->YEB s bo arr(n2w 0) ->YTn s(w2n arr+128) ->
YEJ s bs pl rows n bo arr.
Proof.
intros Frame(_ & Bs & Pl0 & PlHi & Rows0 & RowsHi & _) (Start & RecEnd & Records)Room Hdr
(owner & G & K) (hp & key & log & owner' & tab & H & Sk & J & Cap & KeyLow & KeyLog & LogBo & BoArr & Fields & Table)
(builder & buf & stop & ArrBuilder & Stop & Al & Space & Buf & Builders).
change(FLOOKUP(globals(Yl s))(strlit "bs")=Some(ValWord owner))in G;rewrite Frame in G;
change(FLOOKUP(globals caller)(strlit "bs")=Some(ValWord owner))in G;rewrite Bs in G;injection G as <-.
rewrite K in Sk;injection Sk as <-. unfold Yo in Stop;rewrite H in Stop;injection Stop as <-.
assert(Base:sourceBase<=w2n bs)by lia.
destruct(YaJQ s bs(YE bs) (block_rows++[YaC]) (Yaa bs(n2w 80))ltac:(lia)YbbP Records)
as(items & Rep & Layout).
pose proof(YcJ0 s Yvp buf builder Builders)as BuilderEnd.
exists hp,log,builder,buf,items;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Builders|split;[exact ArrBuilder|split;[lia|split;[exact Rep|]]]]]]].
split.
- apply(YeM7 s(Yaa bs(n2w 80)) (YE bs)hp items _ Layout ltac:(lia)).
intros b len[(-> & ->)|[(-> & ->)|[(-> & -> & _)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in *;cbn[YoM Ypo]in *;try(left;lia);try(right;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YH,YbC in *;intuition lia.
- split;[exact(YeM3 _ _ _ _ Layout)|]. intros b len[(-> & ->)|[(-> & ->)|[(-> & -> & Pos)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in *;cbn[YoM Ypo]in *;try(unfold sourceBase in *;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YH,YbC in *;intuition lia.
Qed.
End Qbn.

Module Qb5.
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
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Definition Yda(owns:word 64->N->Prop) (tx b:word 64)(n:N):Prop:=owns b n \/(b=tx /\n=72).
Theorem YbYM {F}(s t:state 64 F)hp stop owns old fresh:
YdC s hp owns old ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp+72<=w2n(Yaa hp(n2w 72)) ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
ordered_instances t(Yaa hp(n2w 72))stop fresh ->
YdC t stop(Yda owns hp)(old++fresh).
Proof.
intros G Limit Step Grow Dom Byte Mem Rows.
assert(Old:YdC t stop owns old).
{ apply(YwA s t hp stop owns old G Grow Dom Byte);intros r b n a InR Seg[A E].
destruct(proj1 G r InR)as(Ready & Sep);destruct Ready as(Base & W & Wide & Contents).
destruct(YgU _ _ _ _ _ _ Contents Base Wide b n Seg)as(Low & _ & High);apply Mem;lia. }
assert(Span:forall r b n,List.In r old ->YV r b n ->w2n b+n<=w2n hp).
{ intros r b n InR Seg;exact(proj2(Yc1 s hp r b n(proj1(proj1 G r InR))Seg)). }
assert(New:YdC t stop(Yda owns hp)fresh).
{ apply(YeM7 t(Yaa hp(n2w 72))stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Limit b n O);lia|exact Step]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yat(YV r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Y8k _ _ _ _ q Rows J)as(top & Low & End & Ready);
pose proof(proj1(Yc1 t top q c k Ready Y));left;lia. }
split.
- intros r InR;apply in_app_or in InR as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Sep);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Sep _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
- intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
+ exact(proj2 Old r q I J Ne).
+ exact(YCx r q(Cross r q I J)).
+ exact(Cross q r J I).
+ exact(proj2 New r q I J Ne).
Qed.
End Qb5.

Module Qfv.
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
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Theorem Yapa {F}(s t:state 64 F)hp owns prefix r suffix key value ret:
YdC s hp owns(prefix++r::suffix) ->List.NoDup(map Yv(prefix++r::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns(prefix++suffix)b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop owns(prefix++Ydt r new::suffix) /\
forall b n a,Ymx owns(prefix++suffix)b n ->YA b n a ->memory t a=memory s a.
Proof.
intros G Unique Bounds Query Fit H Al High M T K V Run.
assert(Front:YdC s hp owns(r::prefix++suffix)).
{ apply(YahB s hp owns(prefix++r::suffix));[intros q X;apply middle_members;exact X|exact G]. }
assert(Ne:forall q,List.In q(prefix++suffix) ->Yv r<>Yv q).
{ intros q Q Eq;rewrite map_app in Unique;cbn[map]in Unique.
pose proof(List.NoDup_remove_2(map Yv prefix)(map Yv suffix)(Yv r)Unique)as N.
apply N;rewrite <-map_app,Eq;apply in_map;exact Q. }
destruct(Ybga s t hp owns r(prefix++suffix)key value ret Front Ne Bounds Query Fit H Al High M T K V Run)
as(stop & new & P & A & Span & Group & Frame).
exists stop,new;split;[exact P|split;[exact A|split;[exact Span|split;[|exact Frame]]]].
apply(YahB t stop owns(Ydt r new::prefix++suffix));[intros q Q;apply middle_members;exact Q|exact Group].
Qed.
End Qfv.

Module Qbm.
Import Qas.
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
Definition Yne {F}(s t:state 64 F)base width:=
memaddrs t=memaddrs s /\forall a,YA base width a ->memory t a=memory s a.
Lemma transfer_table_bindings {F}(s t:state 64 F)base rows items width:
w2n base+width<=dimword 64 ->(forall row,List.In row rows ->record_offset row+8<=width) ->
Yne s t base width ->List.Forall2(YaP s base)rows items ->
List.Forall2(YaP t base)rows items.
Proof.
intros Fit Sizes(Dom & Keep)B;induction B as[|row item more tail Entry Rest IH];[constructor|constructor].
- destruct Entry as((D & W) & Len & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Len Str)].
unfold Yj;rewrite Keep;[exact W|unfold YA;specialize(Sizes row(or_introl eq_refl));rewrite Yq;lia].
- apply IH;intros r I;apply Sizes;now right.
Qed.
Lemma Yxd bs pl rows n log bo arr builder tx key width:
96<=w2n key ->w2n key+width<=w2n bs ->w2n bs+80<=dimword 64 ->
forall a,Yct key width a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a.
Proof.
intros Low End Fit cell(j & J & ->);exists(n2w 88),(w2n bs+80-88);split.
- left;unfold Ybp;right;right;right;right;right;auto.
- unfold YA;rewrite(Ynn key width j)by lia;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Ybg {F}(s:state 64 F)base specs items row:
List.Forall2(YaP s base)specs items ->List.In row specs ->
exists pre r post,items=pre++r::post /\YaP s base row r.
Proof.
intros H;induction H as[|q item rs tail B H IH];intros InR;[contradiction|].
destruct InR as[<-|InR];[exists[],item,tail;auto|].
destruct(IH InR)as(pre & r & post & -> & K);exists(item::pre),r,post;auto.
Qed.
Lemma YSN {F}(s:state 64 F)base specs pre r post a:
List.Forall2(YaP s base)specs(pre++r::post) ->
List.Forall2(YaP s base)specs(pre++Ydt r a::post).
Proof.
revert specs;induction pre as[|item ps IH];intros specs B;inversion B;subst;constructor;auto.
Qed.
End Qbm.

Module QCt.
Import Qbd.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import extra.
Import QapA QbI Qda Qac Qbz.
Import alignment.
Import Qao7 Qq8 QaO QaI Qad Qat Qg7 Qco.
Definition warm_final_fields:=match YbA4 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YKZ warm_final_fields.
Lemma storage_constructor_shape:YbA4=DecCall(strlit "ak")One(strlit "htab_new")(YGh 52 4)warm_final_fields /\YcFo=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Import Qai QbG QaN.
Import SourceSemantics.
Import QT8 Qco.
Lemma YlKN {F}(s last:state 64 F)msg tab ak:
YbSn s msg tab ak ->sourceBase<=w2n tab ->follows_route YcFo YbA4 s Yg0 last ->
exists u stop,Yyf u ak stop 52 56 /\YyJ u ak tab 20 24 YzC /\
Ya u(strlit "ak")ak /\Ya u(strlit "m")msg /\follows_route warm_final_steps warm_final_fields u Yg0 last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4k ent fin ak 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[exact(conj H(conj Align(conj Range New)))|split;[|split;[apply YaS|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact Rest]]]];
apply(YMd s u ak ak tab 20 24 YzC Empty(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ B)));
intros off Fit;unfold Yj;exact(Ybfa ent fin ak _(tab+n2w off)%w M Heap(proj2 Room)ltac:(pose proof(proj1 Room);rewrite Yq by(pose proof(w2n_lt ak);lia);lia)B)end end end.
Qed.
Lemma YlKn {F}(s last:state 64 F)msg tab ak stop:
Yyf s ak stop 52 56 ->YyJ s ak tab 20 24 YzC ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->
Ya s(strlit "ak")ak ->Ya s(strlit "m")msg ->follows_route warm_final_steps warm_final_fields s Yg0 last ->
Yyf last ak stop 52 56 /\YyJ last ak tab 20 24 YzC.
Proof.
intros(H & Al & Room & New)Old Low Gap Ak Msg Route.
rewrite(proj1 Yd4A),(proj2 Yd4A)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybi _ _ _ _ W)as(L & G).
destruct(YaR4 s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybc s _ msg(n2w 160)Msg)Ak W)as(Access & Written & Same).
assert(Keep:forall base,w2n msg+176<=w2n base ->w2n base+88<=w2n stop ->forall off,off<=80 ->Yj u base off=Yj s base off).
{ intros base BTop End off Size;unfold Yj;apply Same;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia. }
split;[split;[unfold Yo;rewrite G;exact H|split;[exact Al|split;[exact Room|]]]|].
- apply(YMd s u stop stop ak 52 56 YzC New(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
- apply(YMd s u ak ak tab 20 24 YzC Old(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
Qed.
Theorem Yada input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yg0 last ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->
exists tab ak stop,Yaj last msg 152 tab /\Yaj last msg 160 ak /\sourceBase<=w2n tab /\
w2n msg+176<=w2n tab /\w2n tab+88<=w2n ak /\YyJ last ak tab 20 24 YzC /\Yyf last ak stop 52 56.
Proof.
intros D start Site U P Time Msg.
destruct(YkkL last msg(YktQ input ctxt s0 k last msg lower D Site U P Time Msg)Msg)
as(s & tab & ak & M & W & Slot & Base & Low & New & Route).
assert(Init:YbSn s msg tab ak)by(exact(conj M(conj W(conj Slot(conj Low New))))).
destruct(YlKN s last msg tab ak Init Base Route)as(z & stop & Storage & Old & Ak & Zmsg & Rest).
assert(Gap:w2n tab+88<=w2n ak)by exact(proj1(proj1(proj2(proj2 New)))).
destruct(YlKn z last msg tab ak stop Storage Old Low Gap Ak Zmsg Rest)as(Final & Other).
destruct(YlKj s last msg tab ak Init Base Route)as(u & bound & Own & Key & Ext & End).
destruct(YlKk u last msg tab bound ak Own Key End)as((_ & _ & Field & _) & Pub).
exists tab,ak,stop;exact(conj Field(conj Pub(conj Base(conj Low(conj Gap(conj Other Final)))))).
Qed.
End QCt.

Module QbC.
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
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Definition Yag(owns:word 64->N->Prop)(lo hi b:word 64)n:=owns b n \/(b=lo /\n=w2n hi-w2n lo).
Lemma Yesk {F}(s t:state 64 F)hp first stop owns old fresh:
YdC s hp owns old ->List.NoDup(map Yv old) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp<=w2n first ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->ordered_instances t first stop fresh ->
YdC t stop(Yag owns hp first)(old++fresh) /\List.NoDup(map Yv(old++fresh)).
Proof.
intros G ND Bound Lo Dom Byte Mem Rows;pose proof(Ygvb _ _ _ _ Rows)as End.
assert(Span:forall r b n,List.In r old ->YV r b n ->w2n b+n<=w2n hp)
by(intros r b n I Sg;exact(proj2(Yc1 s hp r b n(proj1(proj1 G r I))Sg))).
assert(Old:YdC t stop owns old).
{ apply(YwA s t hp stop owns old G ltac:(lia)Dom Byte);intros r b n a I Seg[L E];specialize(Span r b n I Seg);apply Mem;lia. }
assert(New:YdC t stop(Yag owns hp first)fresh).
{ apply(YeM7 t first stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Bound b n O);lia|lia]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yat(YV r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Y8k _ _ _ _ q Rows J)as(top & Low & E & Ready).
pose proof(proj1(Yc1 t top q c k Ready Y));left;lia. }
split.
- split.
+ intros r R;apply in_app_or in R as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready & Apart);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Apart _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
+ intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
* exact(proj2 Old r q I J Ne).
* exact(YCx r q(Cross r q I J)).
* exact(Cross q r J I).
* exact(proj2 New r q I J Ne).
- rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(YeM3 _ _ _ _ Rows).
intros addr InO InN;apply in_map_iff in InO as(p & <- & P);apply in_map_iff in InN as(q & Eq & Q).
destruct(Y8k _ _ _ _ q Rows Q)as(limit & Lower & _);rewrite Eq in Lower.
specialize(Span p(Yv p)88 P ltac:(left;split;reflexivity));lia.
Qed.
End QbC.

Module QI9.
Import Qas.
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
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Lemma Ybn8 {F}(s t:state 64 F)bs hp items:
88<=w2n bs ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->older_words s t hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])items ->
List.Forall2(YaP t bs)(block_rows++[YaC])items.
Proof.
intros Low End Dom Cells H;set(rs:=block_rows++[YaC])in *.
assert(B:forall row,List.In row rs ->record_offset row+8<=80).
{ unfold rs;intros row InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity]. }
clearbody rs;induction H as[|r item rs items Pair Tail IH];[constructor|constructor].
- destruct Pair as((D & Slot) & Size & Str);split;[split;[rewrite Dom;exact D|]|exact(conj Size Str)].
specialize(B r(or_introl eq_refl));unfold Yj;rewrite Cells;[exact Slot| |];rewrite Yq;pose proof(w2n_lt hp);lia.
- apply IH;intros r' InR;apply B;now right.
Qed.
Theorem YiRR {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YEJ s bs pl rows n bo arr ->
exists hp stop log builder old fresh,Yo s hp /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy /\
List.Forall2(YaP t bs)(block_rows++[YaC])old /\List.Forall2(YaP t hp)tx_rows fresh /\
List.NoDup(map Yv(old++fresh)) /\YdC t stop(Yda(Ybp bs pl rows n log bo arr builder hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp /\w2n hp+72<=w2n stop /\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,Yda(Ybp bs pl rows n log bo arr builder hp)hp b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp & log & builder & buf & old & H & J & Buf & Builders & ArrBuilder & Space & Bind & Group & Unique & Bounds).
destruct(YtK start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & (Bg & Dom & Byte & Cells)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YaJQ t hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh & Slots & Layout).
exists hp,stop,log,builder,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(Ybn8 s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(Ydc0 s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+ apply(YbYM s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+ split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
End QI9.

Module QbX.
Import Qas.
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
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9.
Definition YaV {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\w2n bs+80<=w2n tx /\w2n tx+72<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.NoDup(map Yv(old++fresh)) /\YdC s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Theorem YkP5 {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YEJ s bs pl rows n bo arr ->exists tx log builder,YaV t bs pl rows n bo arr tx log builder.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(YiRR start s t lower bs pl rows n bo arr M Base At U P Cut Run Low Init)
as(tx & hp & log & builder & old & fresh & _ & Ts & Hp & Al & Hi & Block & Tx & Unique & Group & Bfit & Tfit & G & Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,log,builder,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
End QbX.

Module QaA.
Import Qas.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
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
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Definition YR bs pl rows n bo arr tx log builder fence first:=
Yag(Yda(Ybp bs pl rows n log bo arr builder tx)tx)fence first.
Definition YcR {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=YR bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YdC s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma YaHT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak stop:
YaV s bs pl rows n bo arr tx log builder ->Yo s fence ->w2n fence<=w2n msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yaj t msg 152 first ->Yaj t msg 160 ak ->sourceBase<=w2n first ->w2n msg+176<=w2n first ->
w2n first+88<=w2n ak ->YyJ t ak first 20 24 YzC ->Yyf t ak stop 52 56 ->
YcR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & H & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & ND & Gr & Bounds)Ptr Fence Dom Byte Keep BG TG One Two Low Msg Gap E1(Stop & An & Room & E2).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
set(a:=Build_record_table 152 20 24 4);set(k:=Build_record_table 160 52 56 4).
assert(Ca:YMH a)by(unfold a,YMH,YkQ;cbn;intuition(vm_compute;congruence)).
assert(Ck:YMH k)by(unfold k,YMH,YkQ;cbn;intuition(vm_compute;congruence)).
destruct(YaNF t first ak a Low Ca E1)as(r & Ar & Sr & Wr & Ready).
destruct(YaNF t ak stop k ltac:(lia)Ck E2)as(q & Aq & Sq & Wq & Ready2).
assert(Ord:ordered_instances t first stop[r;q]).
{ exists ak;rewrite Ar;split;[lia|split;[exact Gap|split;[exact Ready|]]].
exists stop;rewrite Aq;split;[lia|split;[exact(proj1 Room)|split;[exact Ready2|apply N.le_refl]]]. }
destruct(Yesk s t fence first stop _(old++fresh)[r;q]Gr ND(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)Dom Byte Keep Ord)as(Group & Unique).
exists stop,old,fresh,[r;q];split;[exact Stop|split;[exact An|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Fence|split;[exact Msg|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* change(List.Forall2(YaP t msg)[a;k][r;q]);constructor;[unfold YaP;rewrite Ar;auto|constructor;[unfold YaP;rewrite Aq;auto|constructor]].
* split;[exact Group|split;[exact Unique|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O);lia|].
assert(Base:88<=w2n bs)by(exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))));lia.
Qed.
End QaA.

Module QaG.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA Qe0.
Definition Ybb {F}(s:state 64 F)hp r:=
sourceBase<=w2n(Yv r) /\YkQ(Yas r) /\8<=table_stride r /\
YWK s hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r).
Definition YcS {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:=
(forall r,List.In r rows ->Ybb s hp r /\Yat owns r) /\
forall r q,List.In r rows ->List.In q rows ->Yv r<>Yv q ->Yat(YV q)r.
Definition Yak {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=YR bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YcS s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem Y2c {F}(s:state 64 F)hp owns rows:
YdC s hp owns rows ->YcS s hp owns rows.
Proof.
intros(Items & Pairs);split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Stride & Contents) & Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Stride|now apply YJM]]]|exact Apart].
Qed.
Theorem Y84 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & B & T & W & Group & ND & Owned).
exists hp,old,fresh,warm;repeat first[assumption|apply Y2c;exact Group|split].
Qed.
End QaG.

Module QaJa.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnG Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 Qak QY.
Import Qad Qae.
Record deposit_buffer_bounds(floor base used cap hp:word 64):Prop:={
deposit_base_above_floor:w2n floor<=w2n base;
deposit_used_within_capacity:w2n used<=w2n cap;
deposit_capacity_allocated:w2n base+w2n cap<=w2n hp;
deposit_heap_bounded:w2n hp<=w2n Yy
}.
Definition YaXj(used:word 64):=(used+n2w 192)%w.
Definition YbKz(cap:word 64):=(cap*n2w 2+n2w 1024)%w.
Lemma YfOa floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(YaXj used)=w2n used+192 /\w2n(YbKz cap)=2*w2n cap+1024.
Proof.
intros[F U C Top];change(w2n hp<=2952790016)in Top.
unfold YaXj,YbKz,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 192:word 64))with 192;change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1024:word 64))with 1024.
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma YiqI floor base used cap hp next:
deposit_buffer_bounds floor base used cap hp ->w2n hp+w2n(YbKz cap)<=w2n next ->w2n next<=w2n Yy ->
deposit_buffer_bounds floor hp used(YbKz cap)next /\ w2n(YaXj used)<=w2n(YbKz cap).
Proof.
intros Inv Room Bound;destruct(YfOa _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv;split;[constructor|];lia.
Qed.
Lemma YiqH floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(YaXj used)<=w2n cap ->
let dst:=(base+used)%w in w2n dst=w2n base+w2n used /\w2n floor<=w2n dst /\w2n dst+192<=w2n hp /\
deposit_buffer_bounds floor base(YaXj used)cap hp.
Proof.
intros Inv Room dst;destruct(YfOa _ _ _ _ _ Inv)as(Sz & Capacity);destruct Inv.
assert(Addr:w2n dst=w2n base+w2n used)by(unfold dst,word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
split;[exact Addr|split;[lia|split;[lia|constructor;lia]]].
Qed.
End QaJa.

Module QSi.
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
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Lemma Yevt {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->88<=w2n bo ->YHV s bo arr idx ->YHV t bo arr idx.
Proof.
intros M B At U P Time Run BoLow(hp & buf & bs & tab & H & Sk & Low & Gap & Fields & Rows).
destruct(YtK start s t lower M B At U P Time Run)as(base & Ptr & Ts & Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Ycxn start s t M B At Run)as(owner & stop & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
exists stop,buf,bs,tab;split;[exact Q|split;[rewrite(Yao _ _ Stable(_,s)(YN _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydm Qc1.fresh_tx_call=true)_ _ Run);exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo & Ends & (base & Pr & Fits & Hi) & Cells);rewrite H in Pr;injection Pr as <-.
split;[rewrite(Yao _ _(proj1 output_tail_keeps_record) (_,s)(YN _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "bo")YbLq Qc1.fresh_tx_call=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+ exists stop;split;[exact Q|lia].
+ intros j v Member;destruct(Cells _ _ Member)as(Size & Dom & W);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
destruct Frame as(_ & _ & _ & Keep);unfold Yj;rewrite Keep;[exact W| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YaNI t hp stop bs tab _);[exact(Yc2f s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
Qed.
End QSi.

Module QaF5.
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
Import QbbU QaGs QaB Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import QSi Qc1 QaN Qai.
Import SourceSemantics Parameters.

Import lemmas.
Lemma YhBe {F}(s:state 64 F)bo arr idx:
mapped s ->YHV s bo arr idx ->88<=w2n bo.
Proof.
intros M(hp & buf & bs & tab & Pt & K & Low & Gap & (Bo & End & (h & P & Fits & Hi) & Cells) & Rows).
destruct(Cells 56 arr(or_introl eq_refl))as(_ & D & W);rewrite(proj2 M)in D.
assert(Addr:w2n(bo+n2w 56)%w=w2n bo+56)by(apply Yq;pose proof(w2n_lt h);lia).
unfold ordinaryDomain in D;apply pan_globalsProof.in_addresses in D as(i & E & Range).
change(i<3888119741)in Range;change((bo+n2w 56)%w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
apply(f_equal w2n)in E;rewrite Addr,word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in E;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Yksy {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YHV s bo arr idx ->YHV t bo arr idx.
Proof. intros M B At U P Cut Run O;exact(Yevt start s t lower bo arr idx M B At U P Cut Run(YhBe _ _ _ _(path_mapped _ _ _ _ M At)O)O). Qed.
End QaF5.

Module QT9.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Local Abbreviation find_body:=(Yh guestFn_htab_find_leaf).
Lemma YfS3 {F}(s t:state 64 F)tab key ret:
code s=Yi ->FLOOKUP(locals s)(strlit "key")=Some key ->Ya s(strlit "t")tab ->
Yd5 s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in * end.
pose proof(Yavo en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in * end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;
cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return YcrT,cont)=(Some(panSem.Return ret),u))in Tail || idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition Y02 {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yaj s ts 32 tab /\Yd5 s tab.
Lemma YQn {F}(s t:state 64 F)ret:
mapped s ->Y02 s ->evaluate(destroy,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros M(ts & tab & Ts & (Slot & Stored) & Empty)Run.
change destroy with(Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 32)]))
(match destroy with Dec _ _ _ q=>q|_=>Skip end))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & LoadedValue & Tail & ->).
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & rt & old & z & fin & A & L & Get & Rest & ->).
change(extra.OPT_MMAP(eval entry)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS);rewrite T in A.
destruct(eval entry(Var Local(strlit "addr")))as[a|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;change(lookup_code(code s)(strlit "htab_get")[ValWord tab;a]=Some(pc,(ls,rt)))in LL;rewrite(proj1 M)in LL;pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity) [ValWord tab;a]pc ls rt LL(set_locals ls(dec_clock entry))z _(proj1 M)Get)as Data.
unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool eqn:Shape in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Get with evaluate(_,?en)=_=>assert(Eq:old=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])by
(apply(YfS3 en z tab a old(proj1 M));[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Empty|exact Get])end;subst old.
lazymatch type of Rest with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body eval]in Rest;rewrite Miss in Rest.
rewrite(evaluate_eqn(panLang.Return _))in Rest.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals cont)=(Some(panSem.Return ret),fin))in Rest.
injection Rest as _ <-;exact Data.
Qed.
End QT9.

Module QaEV.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QT9 QaL QdD QaT Qc1 QJ QG QdR QaO QbI Qco.
Definition YfTi(ts tab:word 64):=Yayp
(Yij(ts+n2w 32)%w(Word tab)) (Yij(tab+n2w 56)%w(Word(n2w 0))).
Lemma Yf1O {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists ts tab,FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\ memaddrs t(ts+n2w 32)%w /\ holds(YfTi ts tab)(memory t).
Proof.
intros M B At Run;destruct(YMe start s t M B At Run)as(ts & hp & Low & Step & Ts & H & A & Bound & Rows).
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YaCE _ _ _ _ _ row Member Rows)as(tab & stop & Gap & ((Dom & Val) & Size & ks & ns & ord & half & Layout & Head & Root & Rest) & Limit).
change(memory t(ts+n2w 32)%w=Word tab)in Val;change(memory t(tab+n2w 56)%w=Word(n2w 0))in Root.
exists ts,tab;split;[exact Ts|split;[exact Dom|]];split;[|exact(conj Val Root)].
intros a E1 E2;change(a=(ts+n2w 32)%w)in E1;change(a=(tab+n2w 56)%w)in E2;rewrite <-E1 in Val;rewrite <-E2 in Root;rewrite Val in Root;injection Root as Eq;rewrite Eq,Step in Gap;change(w2n ts+72<=0)in Gap;lia.
Qed.
End QaEV.

Module QaFP.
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
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Definition YlOB {F}(s:state 64 F) (log hp ts tab:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\memaddrs s(ts+n2w 32)%w /\holds(YfTi ts tab)(memory s) /\
w2n log+YH<=w2n ts /\w2n ts+72<=w2n tab /\w2n tab+88<=w2n hp.
Theorem Yjek {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YEB s bo arr idx ->
YEB t bo arr idx /\exists log hp ts storage,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
Yo t hp /\YlOB t log hp ts storage.
Proof.
intros M B At U P Cut Run S;pose proof(Yksy start s t lower bo arr idx M B At U P Cut Run(YanA _ _ _ _ S))as Weak.
destruct S as(hp & buf & log & bs & tab & H & Sk & J & Cap & Low & Before & Past & Gap & Fields & Rows).
destruct(YtK start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
destruct Weak as(old & key & b & bt & Oh & Ok & _ & _ & Out & _).
pose proof(proj1 Rows)as Bs.
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Qc1.fresh_tx_call=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k(_ & Closed)Check;exact(Yao _ _ Closed(_,s)(YN _ _(proj1 M)_ _ At)Check _ _ Run). }
destruct journal_globals_fixed as[J0 Cap0];assert(Jt:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Stable _ J0 eq_refl);exact J).
split.
- exists stop,buf,log,bs,tab;split;[exact Q|split;[|split;[exact Jt|split;[rewrite(Stable _ Cap0 eq_refl);exact Cap|split;[exact Low|split;[exact Before|split;[exact Past|split;[exact Gap|split;[exact Out|]]]]]]]]].
+ destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _);rewrite(Yao _ _ Closed(_,s)(YN _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydm Qc1.fresh_tx_call=true)_ _ Run);exact Sk.
+ apply(YaNI t hp stop bs tab _);[exact(Yc2f s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
- set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YaCE _ _ _ _ _ row Member New)as(storage & sz & L & ((Dom & Read) & Size & ks & ns & ord & half & _ & _ & Root & _) & Limit).
destruct(Yf1O start s t M B At Run)as(ts' & tab' & Ts' & _ & Cells).
rewrite Ts in Ts';injection Ts' as <-;pose proof(proj1(proj2 Cells))as Val;change(memory t(hp+n2w 32)%w=Word tab')in Val;change(memory t(hp+n2w 32)%w=Word storage)in Read;rewrite Read in Val;injection Val as <-.
destruct Fields as(_ & _ & (h & P0 & Fit & Hi) & _);rewrite H in P0;injection P0 as <-.
exists log,stop,hp,storage;split;[exact Jt|split;[exact Q|]];split;[exact Ts|split;[exact Dom|split;[exact Cells|lia]]].
Qed.
End QaFP.

Module QaDi.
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
Import alignment.
Import Qds QcD Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Import Qar QjW QaO Qco.
Import Qbx Qck QaD Qfy QYX QdD QdR QaT.
Definition YaLP buf log bs bo arr ts storage b n:=
journal_output_regions buf log bo arr b n \/ (b=bs /\n=80) \/(b=ts /\n=72) \/(b=storage /\n=88) \/
(b=n2w sourceBase /\n=w2n bs-sourceBase).
Lemma Ygai {F}(s:state 64 F)buf log bs bt bo arr ts hp:
Yxu s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(Yaa ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yaa ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,Yaj s ts 8 rd /\Yaj s ts 16 wr /\Yaj s ts 32 storage /\
w2n ts+72<=w2n rd /\w2n rd+88<=w2n wr /\w2n wr+88<=w2n storage /\w2n storage+88<=w2n hp /\
YdC s hp(YaLP buf log bs bo arr ts storage)[YlX bt a;YlX rd d;YlX wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct Rows as(rd & endr & Rlo & Read & Rtop & wr & endw & Wlo & Write & Wtop & More).
set(r:=Build_record_table 32 20 24 8).
assert(I:List.In r(List.tl(List.tl tx_rows)))by(unfold r;cbn[tx_rows List.In List.tl];tauto).
destruct(YaCE _ _ _ _ _ r I More)as(storage & ends & Slo & (Slot & Sl & _) & Stop).
destruct Read as(Rslot & Rsize & Rt);destruct Write as(Wslot & Wsize & Wt).
destruct(Yedn _ _ _ _ _ Block)as(a & A & AS).
pose proof Block as(_ & _ & BLow & BGap & BTop & _).
change(w2n YF)with 2701132496 in BLow.
assert(Lr:sourceBase<=w2n rd)by(unfold sourceBase;lia);assert(Lw:sourceBase<=w2n wr)by(unfold sourceBase;lia).
destruct(YcT8 _ _ _ _ Rt Lr)as(d & R & _);destruct(YcT8 _ _ _ _ Wt Lw)as(e & W & _).
set(block:=YlX bt a)in *;set(read:=YlX rd d)in *;set(write:=YlX wr e)in *.
assert(Span:forall b n,YV block b n ->w2n bt<=w2n b /\w2n b+n<=w2n ts)by(intros;apply(Yc1 _ _ _ _ _ A);assumption).
assert(Sr:forall b n,YV read b n ->w2n rd<=w2n b /\w2n b+n<=w2n endr)by(intros;apply(Yc1 _ _ _ _ _ R);assumption).
assert(Sw:forall b n,YV write b n ->w2n wr<=w2n b /\w2n b+n<=w2n endw)by(intros;apply(Yc1 _ _ _ _ _ W);assumption).
assert(Bbase:sourceBase<=w2n bs)by(unfold sourceBase;lia).
assert(Sbase:w2n(n2w sourceBase:word 64)=sourceBase)by reflexivity.
assert(Ab:Yat(YaLP buf log bs bo arr ts storage)block).
{ intros b n c k[J|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;[exact(AS _ _ _ _ J C)| | | |];destruct(Span c k C);unfold YS;lia. }
assert(Ar:Yat(YaLP buf log bs bo arr ts storage)read).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;
destruct(Sr c k C);unfold YS;lia. }
assert(Aw:Yat(YaLP buf log bs bo arr ts storage)write).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;
destruct(Sw c k C);unfold YS;lia. }
assert(BR:Yat(YV block)read)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sr _ _ Y);left;lia).
assert(BW:Yat(YV block)write)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sw _ _ Y);left;lia).
assert(RW:Yat(YV read)write)by(intros b n c k X Y;destruct(Sr _ _ X);destruct(Sw _ _ Y);left;lia).
exists rd,wr,storage,a,d,e;split;[exact Rslot|split;[exact Wslot|split;[exact Slot|split;[lia|split;[lia|split;[lia|split;[lia|]]]]]]].
split;[intros q[<-|[<-|[<-|[]]]];split;first[apply(Yawl s _ hp block A);lia|apply(Yawl s _ hp read R);lia|apply(Yawl s _ hp write W);lia|assumption]|].
intros p q[<-|[<-|[<-|[]]]][<-|[<-|[<-|[]]]]Ne;first[contradiction|assumption|apply YCx;assumption].
Qed.
End QaDi.

Module QCp.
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
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Record withdrawal_addresses:= {w_buf:word 64;w_log:word 64;w_bs:word 64;w_bt:word 64;w_ts:word 64;w_rd:word 64;w_wr:word 64;w_storage:word 64}.
Definition YVn w bo arr:=YaLP(w_buf w)(w_log w)(w_bs w)bo arr(w_ts w)(w_storage w).
Definition withdrawal_tables {F}(s:state 64 F)bo arr idx w:=
exists hp a d e,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals s)sk_key=Some(ValWord(w_buf w)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord(w_log w)) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord(w_bs w)) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord(w_ts w)) /\
88<=w2n(w_buf w) /\w2n(w_buf w)+64<=w2n(w_log w) /\w2n(w_log w)+YH<=w2n bo /\
w2n bo+88<=w2n arr /\w2n arr+128<=w2n(w_ts w) /\w2n YF<=w2n(w_bs w) /\
w2n(w_bs w)+80<=w2n(w_bt w) /\w2n(w_bt w)+88<=w2n(w_ts w) /\
w2n(w_ts w)+72<=w2n(w_rd w) /\w2n(w_rd w)+88<=w2n(w_wr w) /\
w2n(w_wr w)+88<=w2n(w_storage w) /\w2n(w_storage w)+88<=w2n hp /\
YnG s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yaj s(w_bs w)72(w_bt w) /\
Yaj s(w_ts w)8(w_rd w) /\Yaj s(w_ts w)16(w_wr w) /\
Yaj s(w_ts w)32(w_storage w) /\(Yd5 s(w_storage w) /\Yj s(w_storage w)24=Word(n2w 0)) /\
(forall b n,journal_output_regions(w_buf w)(w_log w)bo arr b n ->YS b n(w_bs w)80) /\
YdC s hp(YVn w bo arr)[YlX(w_bt w)a;YlX(w_rd w)d;YlX(w_wr w)e].
Theorem YiSN {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YEB s bo arr idx ->
exists w,withdrawal_tables t bo arr idx w.
Proof.
intros M B At U P Cut Run S;pose proof(Yjek start s t lower bo arr idx M B At U P Cut Run S)as(Post & _).
destruct S as(hp & buf & log & bs & bt & H & Sk & J & Cap & Low & Key & Past & Gap & Fields & Rows).
destruct(YtK start s t lower M B At U P Cut Run)as(base & Ptr & Ts & Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M B At Run)as(owner & stop & Lo & Step & Tx & Q & Al & Span & New).
rewrite Ts in Tx;injection Tx as <-.
pose proof(Yc2f s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_ & _ & (h & Ph & Fit & Hi) & _);rewrite H in Ph;injection Ph as <-.
destruct(Ygai t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New)
as(rd & wr & storage & a & d & e & Sr & Sw & Ss & LR & LW & LS & Upper & Group).
destruct(Yf1O start s t M B At Run)as(ts' & tab & T0 & _ & _ & V0 & Root).
rewrite Ts in T0;injection T0 as <-;change(Yj t hp 32=Word tab)in V0;rewrite(proj2 Ss)in V0;injection V0 as <-.
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YaCE _ _ _ _ _ row Member New)as(tab0 & frontier & Gap0 & ((Dom & Slot) & Size & ks & ns & ord & half & Layout & Head & Empty & Rest) & Limit0).
change(Yj t hp 32=Word tab0)in Slot;rewrite(proj2 Ss)in Slot;injection Slot as <-.
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Count) & _).
assert(EmptyCount:Yd5 t storage /\Yj t storage 24=Word(n2w 0))by(exact(conj Root Count)).
destruct Post as(h' & k & j & b & tab & H' & Sk' & J' & Cap' & _ & _ & _ & _ & Out & _).
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Closed & _).
assert(Sk1:FLOOKUP(globals t)sk_key=Some(ValWord buf))by(rewrite(Yao _ _ Closed(_,s)(YN _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydm Qc1.fresh_tx_call=true)_ _ Run);exact Sk).
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(J1:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Yao _ _ Fixed(_,s)(YN _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Run);exact J).
destruct Old as(Bs & Bslot & Floor & Bgap & BTend & Apart & _).
exists(Build_withdrawal_addresses buf log bs bt hp rd wr storage);exists stop,a,d,e.
cbn[w_buf w_log w_bs w_bt w_ts w_rd w_wr w_storage YVn].
pose proof(proj2 Span)as Limit.
repeat first[exact Group|exact EmptyCount|exact Root|exact Apart|split;[assumption|]].
Qed.
End QCp.

Module QfS.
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
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Definition Yv2:=List.map strlit["sk_buf";"journal";"journal_cap";"bs";"ts";"bo"].
Definition Y0y {F}(s t:state 64 F):=forall k,List.In k Yv2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Example setter_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k setter_family)(functions guestAst) && keeps_key k setter_family(Yh guestFn_htab_set))Yv2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YaKP {F}(s t:state 64 F)rv:code s=Yi ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Y0y s t.
Proof. intros C Run k In;pose proof setter_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All k In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,s)C Check _ _ Run). Qed.
Definition header_segment w bo b n:=(b=w_bs w /\n=80) \/(b=w_ts w /\n=72) \/(b=bo /\n=72) \/(b=w_storage w /\n=88).
Definition Ydy2 {F}(s t:state 64 F)w bo:=forall b n a,header_segment w bo b n ->YA b n a ->memory t a=memory s a.
Lemma YdyT w bo arr b n:header_segment w bo b n ->YVn w bo arr b n.
Proof. intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YVn,YaLP,journal_output_regions,YJu;auto 8. Qed.
Definition Yain w a d e:=[YlX(w_bt w)a;YlX(w_rd w)d;YlX(w_wr w)e].
Lemma Yfjt {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
Y0y s t ->memaddrs t=memaddrs s ->Ydy2 s t w bo ->
(exists a d e,YdC t next(YVn w bo arr)(Yain w a d e)) ->
withdrawal_tables t bo arr idx w.
Proof.
intros(old & aa & dd & ee & Hold & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & St & (Root & Count) & Sep & Gr)Hp Ht At Span Gl D W(a & d & e & New).
unfold Yo in Hold,Hp;rewrite Hp in Hold;injection Hold as <-.
assert(Word:forall b n i,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yj t b i=Yj s b i).
{ intros b n i H Off Bound;unfold Yj;apply(W b n _ H);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Slot:forall b n i v,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yaj s b i v ->Yaj t b i v).
{ intros b n i v H Off Bound(Dom & V);split;[now rewrite D|rewrite(Word b n i H Off Bound);exact V]. }
assert(O:YnG t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ destruct Out as(Bo & Limit & _ & Fields);split;[rewrite(Gl(strlit "bo")ltac:(cbv[Yv2 List.map List.In];tauto));exact Bo|split;[exact Limit|split;[exists next;split;[exact Ht|lia]|]]].
intros i v In;destruct(Fields _ _ In)as(Sz & X);split;[exact Sz|apply(Slot bo 72 i v);[unfold header_segment;auto|destruct In as[[= <- <-]|[[= <- <-]|[]]];lia|lia|exact X]]. }
assert(B':Yaj t(w_bs w)72(w_bt w))by(apply(Slot _ 80);[unfold header_segment;auto|lia|lia|exact Bslot]).
assert(R':Yaj t(w_ts w)8(w_rd w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Rd]).
assert(W':Yaj t(w_ts w)16(w_wr w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Wr]).
assert(S':Yaj t(w_ts w)32(w_storage w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact St]).
assert(E':Yd5 t(w_storage w))by(unfold Yd5;rewrite(Word _ 88 56);[exact Root|unfold header_segment;auto|lia|lia]).
assert(C':Yj t(w_storage w)24=panSem.Word(n2w 0))by(rewrite(Word _ 88 24);[exact Count|unfold header_segment;auto|lia|lia]).
assert(EmptyCount:Yd5 t(w_storage w) /\Yj t(w_storage w)24=panSem.Word(n2w 0))by(exact(conj E' C')).
exists next,a,d,e;pose proof(proj2 Span)as Top;assert(Limit:w2n(w_storage w)+88<=w2n next)by lia.
repeat first[exact New|exact Sep|exact EmptyCount|exact E'|split;[assumption|]|split;[rewrite Gl by(cbv[Yv2 sk_key List.map List.In];tauto);assumption|]].
Qed.
End QfS.

Module QuA.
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
Definition Ybyr(r q:table_instance):=Yv r=Yv q /\Yas r=Yas q /\table_stride r=table_stride q.
Lemma YbxC pre r post a:
List.Forall2 Ybyr(pre++r::post)(pre++Ydt r a::post).
Proof.
induction pre as[|h ps IH];cbn[app];constructor;try(red;repeat split;reflexivity);try assumption.
induction post as[|h ps IH];constructor;[red;repeat split;reflexivity|exact IH].
Qed.
Lemma Ya9T(xs ys:list table_instance):forall zs,List.Forall2 Ybyr(xs++ys)zs ->
exists a b,zs=a++b /\List.Forall2 Ybyr xs a /\List.Forall2 Ybyr ys b.
Proof.
induction xs as[|h xs IH];intros zs H.
- exists[],zs;split;[reflexivity|split;[constructor|exact H]].
- inversion H as[|p q rest tail B More];subst;destruct(IH tail More)as(a & b & -> & X & Y).
exists(q::a),b;split;[reflexivity|split;[constructor;assumption|exact Y]].
Qed.
Lemma Y81 {F}(s:state 64 F)base specs items:
List.Forall2(YaP s base)specs items ->forall ys,List.Forall2 Ybyr items ys ->
List.Forall2(YaP s base)specs ys.
Proof.
intros H;induction H as[|r p rs ps B More IH];intros ys Eq;inversion Eq;subst;constructor.
- match goal with S:Ybyr _ _ |- _=>destruct S as(A & L & W);unfold YaP in *;rewrite <-A,<-L,<-W;exact B end.
- apply IH;assumption.
Qed.
Lemma YkXT xs ys:List.Forall2 Ybyr xs ys ->map Yv xs=map Yv ys.
Proof. induction 1 as[|p q ps qs(A & _)More IH];[reflexivity|cbn;now rewrite A,IH]. Qed.
End QuA.

Module QcP.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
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
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Definition YaR {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YdC s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Lemma YaKa {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YaR s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp+24<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaR t bs tx msg fence first(Yag owns hp stop).
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* destruct(Yesk s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G & _).
rewrite app_nil_r in G;split;[exact G|split;[exact Unique|]].
intros b l[O|(-> & ->)];[specialize(Bounds b l O);lia|lia].
Qed.
End QcP.

Module Qk2.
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
Import QHy Qh6 Qe0 Qa4 Qra.
Theorem Ylh {F}(s t:state 64 F)hp stop tab size stride lanes a:
YWK s hp tab size stride a ->w2n hp<=w2n stop ->YkQ size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,YJE tab stride a b n ->YA b n cell ->memory t cell=memory s cell) ->
YWK t stop tab size stride a.
Proof.
intros(Min & Al & An & Ao & End & pos & next & live & slots & Layout & Head & Pool & Balance & Nx & Bound & Shape)Grow Width Step Dom Endian Same.
set(ks:=array_keys a)in *;set(ns:=array_nodes a)in *;set(ord:=array_order a)in *;set(cap:=YcT a)in *.
change(forall b n cell,Ytq tab ks ns ord cap stride b n ->YA b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbJ ns i(n2w off))=memory s(YbJ ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YA;rewrite(YqO ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbJ ns i(n2w off))=memory s(YbJ ns i(n2w off)))by(intros;eapply AnyNode;auto).
split;[exact Min|split;[exact Al|split;[exact An|split;[exact Ao|split;[change(w2n ord+(cap+1)*8<=w2n stop);lia|]]]]].
exists pos,next,live,slots;split.
- pose proof(proj1 Layout)as Range;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YakF s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Zero & Empty & None)|(Pos & root & tag & Idx & Part & Prefix)].
{ left;split;[exact Zero|split;[|exact None]];unfold Yd5,Yj in *.
rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|unfold YA;rewrite Yq by(pose proof(w2n_lt ns);lia);lia]. }
right;split;[exact Pos|exists root,tag].
{ change(YyW t tab ns ord root size pos cap live tag(fun i=>QkU.slot_address ks i stride)).
pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y0j s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YA;rewrite(YMs ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64)in *.
assert(Tree0:Yqv s ns bits live tag)by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(YccZ s t ns ns bits live tag Tree0(fun i=>QkU.slot_address ks i stride)(fun i=>QkU.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold YjY;destruct side;rewrite Node by(assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbOW ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_ & Cells).
assert(A:QkU.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QkU.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc6,Yg7,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
Qed.
End Qk2.

Module Qaz1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qcf7 QbA QazC QazY Qavi Qawh.
Definition YSl(m:YCi)tab leaf:=
let nodes:=Y8 m tab 40 in let pos:=theWord(m(YbJ nodes leaf(n2w 16)))in
let last:=(Y8 m tab 24-n2w 1)%w in YOt(Ya9B m tab nodes pos last)(tab+n2w 24)%w last.
Lemma YgFM m tab leaf:
Y8(YSl m tab leaf)tab 24=(Y8 m tab 24-n2w 1)%w.
Proof. unfold YSl,Y8;rewrite put_at;reflexivity. Qed.


Lemma Yf06 m tab nodes leaf:
(tab+n2w 24)%w<>YbJ nodes leaf(n2w 0) ->Y8(YUz m tab nodes leaf)tab 24=Y8 m tab 24.
Proof. intro Away;unfold Y8,YUz;rewrite Yxe by frame_offsets;rewrite Yxe by exact Away;reflexivity. Qed.


Lemma Ya7j(w:word 64):0<w2n w ->w2n(w-n2w 1)%w<w2n w.
Proof. intro H;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n w);lia);change(w2n w-1<w2n w);lia. Qed.
End Qaz1.

Module QaBU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Lemma YhOD m tab nodes parent grand sibling cap:
YuJ tab nodes cap ->w2n parent<=cap ->w2n grand<=cap ->w2n sibling<=cap ->
Y8(Yaho m tab nodes parent grand sibling)tab 24=Y8 m tab 24.
Proof.
intros Sep P G S.
assert(Apart:forall i off,w2n i<=cap ->w2n off<32 ->(tab+n2w 24)%w<>YbJ nodes i off).
{ intros i off B O;exact(Yyl tab nodes cap i off 24 Sep B O ltac:(reflexivity)). }
unfold Y8,Yaho;rewrite Yxe by frame_offsets;rewrite Yxe by(apply Apart;[exact P|reflexivity]).
rewrite Yxe;[rewrite Yxe by(apply Apart;[exact S|reflexivity]);reflexivity|].
unfold YaJ6;destruct(bool_decide(grand=n2w 0));[frame_offsets|destruct(bool_decide _);apply Apart;[exact G|reflexivity|exact G|reflexivity]].
Qed.
Definition Ya2w m nodes leaf cap:=
let p:=Yfz m nodes leaf 0 in let g:=Yfz m nodes p 0 in
let l:=Yfz m nodes p 8 in
let sib:=if bool_decide(l=leaf)then Yfz m nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap.
Theorem YhOz m tab leaf cap:
let nodes:=Y8 m tab 40 in let ready:=YSl m tab leaf in
YuJ tab nodes cap ->w2n leaf<=cap ->
(leaf<>Y8 ready tab 56 ->Ya2w ready nodes leaf cap) ->
Y8(YGM m tab leaf)tab 24=(Y8 m tab 24-n2w 1)%w.
Proof.
intros nodes ready Sep B Path.
assert(A:(tab+n2w 24)%w<>YbJ nodes leaf(n2w 0))by
(apply(Yyl tab nodes cap leaf(n2w 0)24 Sep B);reflexivity).
change(Y8(YapW ready tab nodes leaf)tab 24=(Y8 m tab 24-n2w 1)%w).
unfold YapW;destruct(bool_decide(leaf=Y8 ready tab 56))eqn:R.
- rewrite Yf06 by exact A;unfold Y8 at 1;rewrite Yxe by frame_offsets;apply YgFM.
- assert(D:leaf<>Y8 ready tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 ready tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P & G & S);unfold YbTy;rewrite Yf06 by exact A.
rewrite(YhOD _ _ _ _ _ _ cap Sep P G S);apply YgFM.
Qed.
End QaBU.

Module QNQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Lemma Y8G tab nodes order cap:
YlR tab nodes order cap ->YuJ tab nodes cap.
Proof. intros(A & B & C);unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]. Qed.
Lemma YeSH m tab leaf cap i off:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
let moved:=theWord(m(Ye8 order last))in
YlR tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
Yfz(YSl m tab leaf)nodes i off=Yfz m nodes i off \/
(off=16 /\Yfz(YSl m tab leaf)nodes i off=pos).
Proof.
intros nodes order pos last moved R P M I O.
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(Yyl tab nodes cap i(n2w off)24(Y8G _ _ _ _ R)I ltac:(lia)ltac:(lia))as Away.
destruct(YaNa _ _ _ _ _ _ _ _ R I M P O)as(Order & Lane).
unfold YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
unfold Yfz;rewrite Yxe by congruence.
unfold Ya9B;fold order moved;unfold YaKZ;destruct(bool_decide(pos=last));[auto|].
destruct(classical_dec(YbJ nodes i(n2w off)=YbJ nodes moved(n2w 16)))as[Eq|Ne].
- right;assert(H:off=16)by(destruct(N.eq_dec off 16);[auto|exfalso;exact(Lane n Eq)]);split;[exact H|rewrite Eq,put_at;reflexivity].
- rewrite Yxe by exact Ne;rewrite Yxe by exact Order;auto.
Qed.
Theorem YeSJ m tab leaf cap:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
YlR tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Ye8 order last)))<=cap ->
w2n leaf<=cap ->Ya2w m nodes leaf cap ->
Ya2w(YSl m tab leaf)nodes leaf cap.
Proof.
intros nodes order pos last R P M L Bound.
assert(V:forall i off,w2n i<=cap ->off<32 ->off<>16 ->
Yfz(YSl m tab leaf)nodes i off=Yfz m nodes i off).
{ intros i off I O Ne;destruct(YeSH m tab leaf cap i off R P M I O)as[E|[E _]];[exact E|contradiction]. }
unfold Ya2w in *;cbv zeta in *;rewrite(V leaf 0 L ltac:(lia)ltac:(lia)).
set(p:=Yfz m nodes leaf 0)in *;destruct Bound as(Parent & Grand & Sibling).
rewrite(V p 0 Parent ltac:(lia)ltac:(lia)),(V p 8 Parent ltac:(lia)ltac:(lia)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(Yfz m nodes p 8=leaf));[|exact Sibling].
destruct(YeSH m tab leaf cap p 16 R P M Parent ltac:(lia))as[E|[_ E]];fold nodes in E;rewrite E;assumption.
Qed.
End QNQ.

Module QaCB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Lemma Ycwd m tab leaf cap:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
YlR tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Ye8 order last)))<=cap ->
Y8(YSl m tab leaf)tab 56=Y8 m tab 56.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Ye8 order last)))in *.
pose proof(Yyl tab nodes cap moved(n2w 16)56(Y8G _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 56)%w<>Ye8 order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YMs _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
unfold Y8 at 1;rewrite Yxe by frame_offsets;unfold Ya9B;fold order moved;unfold YaKZ;
destruct(bool_decide(pos=last));[reflexivity|rewrite Yxe by exact A;rewrite Yxe by exact B;reflexivity].
Qed.
Theorem Yf9N {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
YFk s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
Y8(YGM(memory s)tab leaf)tab 24=(current-n2w 1)%w.
Proof.
intros(R & C & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots)L Tag Pos.
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8(memory s)tab 48=order)by(unfold Y8,Yj in *;rewrite Ord;reflexivity).
assert(K:Y8(memory s)tab 24=current)by(unfold Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8(memory s)tab 56=root)by(unfold Y8,Yj in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag)as(P & _).
pose proof(Ya7j current Pos)as Last.
destruct(Slots _ Last)as(moved & Cell & LiveMoved).
assert(M:w2n(theWord(memory s(Ye8 order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx moved LiveMoved)).
assert(PP:w2n(Yfz(memory s)nodes leaf 16)<=cap)by exact P.
rewrite <-K;eapply YhOz with(cap:=cap);rewrite ?N.
- exact(Y8G _ _ _ _ R).
- exact(Idx leaf L).
- intro Nonroot.
assert(A:Y8(YSl(memory s)tab leaf)tab 56=root).
{ rewrite <-H;apply(Ycwd _ _ _ cap);rewrite ?N,?O,?K;assumption. }
rewrite A in Nonroot;rewrite <-N;apply(YeSJ _ _ _ cap);rewrite ?N,?O,?K;try assumption.
+ exact(Idx leaf L).
+ exact(Yc6Z s nodes root _ cap live tag leaf Tree L Tag Nonroot).
Qed.
End QaCB.

Module QayK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import QazX Qawh Qaz1 QbA QazC QazY Qavi QaAL QayJ Qd0.
Definition YcyM(m:YCi)tab nodes leaf:list(word 64):=
let p:=YdRy m nodes leaf in let g:=YdRy m nodes p in let sib:=YaoJ m nodes leaf p in
let addr:=YbJ nodes sib(n2w 0)in
let branch:=if bool_decide(leaf=Y8 m tab 56)then[(tab+n2w 56)%w]else
[addr;YaJ6(YOt m addr g)tab nodes p g;YbJ nodes p(n2w 0);(tab+n2w 72)%w]in
YbJ nodes leaf(n2w 0)::(tab+n2w 72)%w::branch.
Lemma YkGS m tab nodes leaf cell:~List.In cell(YcyM m tab nodes leaf) ->
YapW m tab nodes leaf cell=m cell.
Proof.
unfold YcyM,YapW;cbv zeta;destruct(bool_decide(leaf=Y8 m tab 56));cbn[List.In];intro Apart.
- unfold YUz;repeat(rewrite Yxe by(intuition congruence));reflexivity.
- unfold YbTy,YUz,Yaho,YdRy,YaoJ in *;
repeat(rewrite Yxe by(intuition congruence));reflexivity.
Qed.
Definition YbXC(m:YCi)tab leaf:list(word 64):=
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let last:=(Y8 m tab 24-n2w 1)%w in
let pos:=theWord(m(YbJ nodes leaf(n2w 16)))in let moved:=theWord(m(Ye8 order last))in
let shuffle:=if bool_decide(pos=last)then[]else[Ye8 order pos;YbJ nodes moved(n2w 16)]in
(tab+n2w 24)%w::(shuffle++YcyM(YSl m tab leaf)tab nodes leaf).
Lemma Ydrm m tab leaf cell:~List.In cell(YbXC m tab leaf) ->YGM m tab leaf cell=m cell.
Proof.
set(nodes:=Y8 m tab 40);set(order:=Y8 m tab 48);set(last:=(Y8 m tab 24-n2w 1)%w);
set(pos:=theWord(m(YbJ nodes leaf(n2w 16))));set(moved:=theWord(m(Ye8 order last))).
set(ready:=YSl m tab leaf).
unfold YbXC;fold nodes order last pos moved ready;cbn[List.In];rewrite List.in_app_iff;intro Apart.
change(YapW ready tab nodes leaf cell=m cell);rewrite YkGS by tauto.
change(YOt(YaKZ m nodes order pos last moved)(tab+n2w 24)%w last cell=m cell).
rewrite Yxe by(intuition congruence).
unfold YaKZ;destruct(bool_decide(pos=last));[reflexivity|].
cbn[List.In]in Apart;repeat(rewrite Yxe by(intuition congruence));reflexivity.
Qed.
End QayK.

Module QWX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Definition YarG tab nodes order cap(a:word 64):Prop:=
(exists off, (off=24 \/off=56 \/off=72) /\a=(tab+n2w off)%w) \/
(exists(i:word 64)off,w2n i<=cap /\(off=0 \/off=8 \/off=16) /\a=YbJ nodes i(n2w off)) \/
(exists i,w2n i<=cap /\a=Ye8 order i).
Lemma journal_header tab nodes order cap off:off=24 \/off=56 \/off=72 ->YarG tab nodes order cap(tab+n2w off)%w.
Proof. intro H;left;exists off;auto. Qed.
Lemma YcVb tab nodes order cap i off:w2n i<=cap ->off=0 \/off=8 \/off=16 ->YarG tab nodes order cap(YbJ nodes i(n2w off)).
Proof. intros I O;right;left;exists i,off;auto. Qed.
Lemma YhOE m tab nodes order leaf cap:
w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
List.Forall(YarG tab nodes order cap)(YcyM m tab nodes leaf).
Proof.
intros L Path;unfold YcyM;cbv zeta.
constructor;[apply YcVb;auto|constructor;[apply journal_header;auto|]].
destruct(bool_decide(leaf=Y8 m tab 56))eqn:E.
- constructor;[apply journal_header;auto|constructor].
- assert(D:leaf<>Y8 m tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P & G & S).
constructor;[apply YcVb;[exact S|auto]|].
constructor.
+ unfold YaJ6;lazymatch goal with |- YarG _ _ _ _(if ?g then _ else _)=>destruct g end;[apply journal_header;auto|].
lazymatch goal with |- YarG _ _ _ _(if ?b then _ else _)=>destruct b end;apply YcVb;first[exact G|auto].
+ constructor;[apply YcVb;[exact P|auto]|constructor;[apply journal_header;auto|constructor]].
Qed.
Theorem YhOo m tab leaf cap:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
YlR tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Ye8 order last)))<=cap ->
w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
Yva(YarG tab nodes order cap)m(YGM m tab leaf).
Proof.
intros nodes order pos last R P M L Path.
assert(H:Y8(YSl m tab leaf)tab 56=Y8 m tab 56)by(exact(Ycwd _ _ _ cap R P M)).
assert(B:forall cell,List.In cell(YbXC m tab leaf) ->YarG tab nodes order cap cell).
{ apply List.Forall_forall;unfold YbXC;fold nodes order last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
constructor;[apply journal_header;auto|];apply List.Forall_app;split.
- destruct(bool_decide(pos=last));[constructor|constructor].
+ right;right;exists pos;auto.
+ constructor;[apply YcVb;[exact M|auto]|constructor].
- apply YhOE;[exact L|rewrite H;intro D;exact(YeSJ _ _ _ cap R P M L(Path D))]. }
intros a Away;apply Ydrm;intro In;exact(Away(B a In)).
Qed.
Theorem YdAe {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf(frame:heap_assertion):
YFk s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
Yh8(cells frame)(YarG tab nodes order cap) ->holds frame(memory s) ->
holds frame(YGM(memory s)tab leaf).
Proof.
intros T L Tag Pos Sep Held;eapply(Y1c frame(YarG tab nodes order cap) (memory s));[|exact Sep|exact Held].
pose proof T as(R & _ & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8(memory s)tab 48=order)by(unfold Y8,Yj in *;rewrite Ord;reflexivity).
assert(K:Y8(memory s)tab 24=current)by(unfold Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8(memory s)tab 56=root)by(unfold Y8,Yj in *;rewrite Root;reflexivity).
pose proof Tree as(_ & _ & Idx & Leaves);destruct(Leaves leaf L Tag)as(P & _).
destruct(Slots _(Ya7j current Pos))as(moved & Cell & LiveMoved).
rewrite <-N,<-O;apply YhOo;rewrite ?N,?O,?H,?K;try assumption.
- rewrite Cell;exact(Idx moved LiveMoved).
- exact(Idx leaf L).
- exact(Yc6Z s nodes root _ cap live tag leaf Tree L Tag).
Qed.
End QWX.

Module QaDj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Fixpoint covered_lookup_leaves(depth:nat)(m:YCi)nodes bits(accept:word 64->Prop)i:Prop:=
if bool_decide(i=n2w 0)then True else
if bool_decide(Yfz m nodes i 24=bits)then accept i else
match depth with O=>False | S d=>
covered_lookup_leaves d m nodes bits accept(Yfz m nodes i 8) /\
covered_lookup_leaves d m nodes bits accept(Yfz m nodes i 16)end.
Lemma YicH depth m nodes bits(accept:word 64->Prop)(visit:word 64->option nat)budget:
forall i,covered_lookup_leaves depth m nodes bits accept i ->
(forall leaf,accept leaf ->exists n,visit leaf=Some n /\(n<=budget)%nat) ->
exists n,lookup_max depth m nodes bits visit i=Some n /\(n<=budget)%nat.
Proof.
induction depth as[|d IH];intros i Cover Pay;cbn[covered_lookup_leaves]in Cover;cbn[lookup_max];
destruct(bool_decide(i=n2w 0));try(exists O;split;[reflexivity|lia]);
destruct(bool_decide(Yfz m nodes i 24=bits));try exact(Pay i Cover);try contradiction.
destruct Cover as(L & R);destruct(IH _ L Pay)as(a & A & LA);destruct(IH _ R Pay)as(b & B & LB).
rewrite A,B;exists(Nat.max a b);split;[reflexivity|lia].
Qed.
Theorem Ylsh depth tab saved(Inv:YCi->Prop):
(forall m,Inv m ->w2n saved<w2n(Y8 m tab 24) ->
covered_lookup_leaves depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w
(fun leaf=>Inv(YGM m tab leaf) /\ w2n(Y8(YGM m tab leaf)tab 24)<w2n(Y8 m tab 24))
(Y8 m tab 56)) ->
forall fuel m,Inv m ->(N.to_nat(w2n(Y8 m tab 24)-w2n saved)<=fuel)%nat ->
exists n,rollback_pass_bound fuel depth m tab saved=Some n /\N.of_nat n<=w2n(Y8 m tab 24)-w2n saved.
Proof.
intros Preserve;induction fuel as[|fuel IH];intros m Good Fit;cbn[rollback_pass_bound].
all:destruct(w2n(Y8 m tab 24)<=?w2n saved)eqn:Stop;[exists O;split;[reflexivity|lia]|apply N.leb_gt in Stop].
- lia.
- destruct(YicH depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w _(fun leaf=>rollback_pass_bound fuel depth(YGM m tab leaf)tab saved)
(N.to_nat(w2n(Y8 m tab 24)-w2n saved)-1)%nat _(Preserve m Good Stop))
as(n & Run & Bound).
+ intros leaf(New & Drop);destruct(IH(YGM m tab leaf)New ltac:(lia))as(k & R & K).
exists k;split;[exact R|lia].
+ rewrite Run;exists(S n);split;[reflexivity|lia].
Qed.
End QaDj.

Module QaAx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QaDj QgP.
Lemma Y4c {F} (s:state 64 F)nodes i off w:
Ykm s nodes i off w ->Yfz(memory s)nodes i off=w.
Proof. intros[H _];unfold Yfz,Yfa in *;rewrite H;reflexivity. Qed.
Theorem Ygvd {F} (s:state 64 F)nodes bits live tag(accept:word 64->Prop):
Yqv s nodes bits live tag ->
(forall i,live i ->tag i=bits ->accept i) ->
forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->
covered_lookup_leaves depth(memory s)nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;
destruct(Ordered i L)as(T & Le & Branch);cbn[covered_lookup_leaves];
destruct(bool_decide(i=n2w 0));try exact I;
rewrite(Y4c _ _ _ _ _ T);
destruct(bool_decide(tag i=bits))eqn:E;try solve[exact(Pay i L(proj1(bool_decide_spec _)E))].
all:assert(D:tag i<>bits)by(intro Eq;assert(bool_decide(tag i=bits)=true)by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D)as(l & h & A & B & LL & HH & U & V).
- destruct(Ordered l LL)as(_ & Bound & _);lia.
- rewrite(Y4c _ _ _ _ _ A),(Y4c _ _ _ _ _ B);
split;apply IH;auto;lia.
Qed.
End QaAx.

Module QaK6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Lemma Yicq depth m nodes bits test i:
covered_lookup_leaves depth m nodes bits(fun leaf=>test leaf=true)i ->
check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn[covered_lookup_leaves check_lookup_tree];
destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(Yfz m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem Yez5 {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:
YFk s tab nodes order root bytes current cap live tag ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(bytes*n2w 8)%w /\leaf<>n2w 0 /\memory t=YGM(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(Ye5Q s t tab C Table Run)as(u & v & leaf & Tab & Frame & NZ & Find & Effect).
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
pose proof T as(_ & _ & [_ Bytes] & _ & [_ Nodes] & _ & [_ Root] & (Ord & Live & _) & _).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i /\tag i=bits)then true else false).
assert(Chk:YbDZ(N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold YbDZ,Y8;unfold Yj in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply Yicq;eapply(Ygvd s nodes bits live tag(fun leaf=>test leaf=true)Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(Yehw u v tab _ _ test Tab Chk Find)as(i & V & [Z|Test]);injection V as <-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf /\tag leaf=bits))as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem Yf9y {F}(s t:state 64 F)tab nodes order root bytes current cap live tag(p:heap_assertion):
YFk s tab nodes order root bytes current cap live tag ->0<w2n current ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yh8(cells p)(YarG tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(Yez5 _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run)as(i & L & Leaf & _ & ->).
exact(YdAe s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End QaK6.

Module Qii.
Import Qas.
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
Import QuA.
Theorem Yba7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds)
Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YbxC pre item post a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ rewrite <-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem Yfnl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. exact(Yba7 s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End Qii.

Module QaMf.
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
Import QaB QU Qbd Qdl QfZ QQ Qat QJ Qac Qe4 QN Qik Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycqg:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition Ycjh Ya74:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq Ycqg Ya74).
Lemma YbpC {F} Ya74 root(start s t:state 64 F)hp bytes ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "klen")bytes ->
reached root start(Ycjh Ya74)s ->evaluate(Ycjh Ya74,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start Ya74 z /\evaluate(Ya74,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\locals z=locals s |+(strlit "kc",ValWord hp) /\
(globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s /\be z=be s /\
w2n hp+w2n bytes<=w2n(Yaa hp bytes)<=w2n Yy.
Proof.
intros M Hp Fit Size At Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & fin & Args & L & Enter & Alloc & Next & Body & Frame & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st mid bytes v(proj1 M)eq_refl Alloc)as(base & Ptr & Room & Limit & -> & Mem & G)end.
change(Yo s base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
change(evaluate(Seq Ycqg Ya74,en)=(Some(panSem.Return ret),fin))in Body.
destruct(YaB Ycqg Ya74 en fin ret eq_refl Body)as(z & Copy & Tail).
assert(Dst:Ya en(strlit "kc")hp)by(apply YaS).
assert(N:Ya en(strlit "klen")bytes)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(QfZ.copy_call_range en z(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)C Dst ltac:(rewrite n2w_w2n;exact N)
ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yaa hp bytes));lia)Copy)as(Lz & W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ YzT Ycqg eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm & _ & Bm & _);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz & _ & Bz & _).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End QaMf.

Module QazD.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis same_data:forall(s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.


Lemma inv_frame(s t:state 64 F):Yl t=Yl s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.










End ReturningInvariant.
End QazD.

Module Q0d.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbB QlA QbG QBB Qabe QYs QjZ QY QBU.
Import QbM7 QbJ QeM Qbt QaP Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Import Qb1M QbJ Qabe QjZ QaP.
Import QbM7 QcCs QaUq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qac Qdy QYW QbD QZ.
Import extra.
Example actual_system_out_bind:Yat7=Yg0 /\Yat7=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu.
Proof. split;reflexivity. Qed.
Theorem YltD {F}(start before:state 64 F)out:
code start=Yi ->reached QG.entry_call start YeX before ->Ya before(strlit "out")out ->
exists caller entry returned msg,
reached QG.entry_call start Yg0 caller /\Ya caller(strlit "m")msg /\
reached QG.entry_call start Ybe entry /\Ya entry(strlit "msg")msg /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\
Yl entry=Yl caller /\memory before=memory returned /\clock before=clock returned /\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_ & SeqC & Bind).
destruct(Yks _ _ _ _ _ SeqC C P0 eq_refl)as(cont & P1 & X1).
destruct(Yks _ _ _ _ _ Bind C P1 eq_refl)as(call & P2 & X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(YN _ _ C _ _ P2)as Cc.
destruct(Ybn2 _ _ _ _ _ _ _ _ X2)as[(ls & rt & Entry & _)|(body & ls & rt & value & returned & Entry & Exec & _ & ->)].
{ destruct Entry as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_ && _)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(Ye4 v(eq_sym Eq))as[msg ->].
unfold Ya in Out;cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as <-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite <-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End Q0d.

Module Qo8.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Definition system_fields:=match Yah6 with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YKZ system_fields.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Theorem YJC {F}(start last:state 64 F)msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists ptr,sourceBase<=w2n ptr /\Yra last msg /\Yj last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(Yc3T start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
destruct(YaSc start sys ptr C Root Target)as(key & Member & Actual).
destruct(Yd1c start sys key Map0 B Root Member)as(other & G & Low & Floor);rewrite Actual in G;injection G as <-.
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YN _ _ C _ _ Root)Route);exact Target. }
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(Yd3 _ _ _ _ _ Steps)as Reach.
pose proof(YaH _ _ _ _ Reach)as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & -> & Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(Ygcs ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;exists ptr;auto.
Qed.
End Qo8.

Module QtI.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi9 Qdb Qhj Qe7.
Lemma Y7p {F} mark goal(u:state 64 F)p s:
caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque YdI evaluate guestAst Yi.
Lemma YPy {F}(s t:state 64 F)q msg ptr:
code s=Yi ->Ya s(strlit "msg")msg ->Yra s msg ->Yj s msg 24=panSem.Word ptr ->
follows_route YqV Yjo s q t ->q=YdI /\Ya t(strlit "msg")msg /\Yj t msg 24=panSem.Word ptr /\
exists out,Ya t(strlit "out")out /\w2n out+96<=w2n Yy.
Proof.
intros C Msg(hp & fp & sp & P & O & End)Gas H;rewrite YbOS in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Ybu7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(YAB _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> & Room & New & Order & Mem)end.
change(w2n hp+96<=w2n(Yaa hp(n2w 96)))in Room.
unfold Ybnk in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(Ya6S,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YNX st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 96)));lia)E)as(Loc & Glob & Clean)end.
unfold YbrO in Decl;inversion Decl;subst;split;[reflexivity|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+ split.
* unfold Yj in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in *;rewrite Mem;exact Gas.
-- left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold YbK in Order;lia.
Qed.
End QtI.

Module QEM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QJX QaY QpH.
Local Opaque create_branch YFH Yua evaluate Yi.
Import QOW QanP Qanu Qae.
Import QajC QaL Qg0 QG QMi QbK Qaj Qg7 QfO.
Import SourceSemantics Parameters.
Import alignment.
Import QcQ Qac Qaf Qad Qrv Qau QaL.
Import ffi.
Import Qf0 QaZ Qdy QiH QtI Qi9 Qnc Qdb QjZ.
Definition YX3:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w 24)]).
Lemma YblK {F}(s t:state 64 F)msg ptr ret:
Ya s(strlit "msg")msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(YdI,s)=(Some(panSem.Return ret),t) ->eval s YKa=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 Ytt),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If YKa create_branch YII)in Run.
assert(G:exists w,eval s YKa=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YKa)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w & G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal YX3(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem YjVU {F}(s t:state 64 F)msg ptr out:
code s=Yi ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord out)),t) ->
(forall en mid frame,reached Ybe s Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->
Yatl t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe s)Run)as(route & last & Path & Visit & _ & R).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route YqV Yjo s YdI route)in Steps.
destruct(YPy s route YdI msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & base & Out & Fit).
destruct(YgvV route last _(YN _ _ C _ _ Visit) (YblK route last msg ptr _ Arg Read Bound R)R)
as(en & mid & base' & frame & Out' & Sub & Call & Fields);unfold Ya in Out,Out';rewrite Out in Out';injection Out' as <-.
pose proof(Yn _ _ _ _ _ _ Visit Sub)as RR;pose proof(YBe _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low & End & sp & fp & X & Y & Top & Al & Safe).
destruct(Fields sp fp X Y(Ye6l _ _ Fit Low End)Al Safe)as(E & S & published & Fm & Ordered);injection E as <-.
destruct(YrI _ _ _ _ _ Path _ _ R)as(fin & Entire & Memory);rewrite Run in Entire;injection Entire as <-.
exists sp,published;split;[|auto];lazymatch goal with |- holds(YWM ?b _ _)_=>apply(proj2(Ye4b t b sp published ltac:(pose proof(w2n_lt Yy);lia)))end.
unfold Yj in *;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End QEM.

Module Qit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qfc QdE QZ Qap QY QaL QN QT QaQ QhJ QdH QbU Qbw Qay QaH Qag QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcQ3 child sp fp:heap_assertion:=
Yayp(Yij(child+n2w 208)%w(Word sp))
(Yij(child+n2w 224)%w(Word fp)).
Lemma Ydwl {F}(s:state 64 F)child sp fp: YG child ->
holds(YcQ3 child sp fp)(memory s) <->
Yj s child 208=Word sp /\ Yj s child 224=Word fp.
Proof.
intros(_ & Fit & _);change(w2n child+280<=2965299200)in Fit.
cbn[YcQ3 Yayp Yij holds cells];split;[tauto|].
intros H;split;[|exact H];intros a -> Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qit.

Module QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU QZ Qap QY Qit QdE Qel QcZ Qbq Qak QaL Qa2 QhJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YD {F}(s:state 64 F)child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma Yd8w child sp fp a i:
YG child ->cells(YcQ3 child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_ & Fit & _) [->| ->]Small Eq;change(w2n child+280<=2965299200)in Fit;
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YBw {F}(s:state 64 F)child i:
mapped s ->YG child ->YD s child ->i<280 ->i mod 8=0 ->
exists w,eval s(Ya7(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(Yj s child i)as[w]eqn:V;exists w.
exact(YeC s child i w Ev(Yca s child i M Fr Bound Al)V).
Qed.
Theorem YkBj {F}(s t:state 64 F)child ret:
mapped s ->YG child ->YD s child ->Ylw s child ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
YD t child /\Ylw t child.
Proof.
intros M Fr Ev(sp & fp & X & Y & Bound & Al & Safe)Run.
destruct(YBw s child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L).
destruct(YBw s child 192 M Fr Ev ltac:(lia)eq_refl)as(spill & S).
assert(Check:call_global_check(strlit "ev")(enabled(YEu(strlit "ev")))(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold YD;rewrite(YbD _ _(@Yms F _)_ Check s t _(proj1 M)Run);exact Ev|].
assert(H:holds(YcQ3 child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Ydwl s child sp fp Fr));auto].
intros a In;apply(Ycyn s t child left spill ret Ev L S Run).
intros i I;apply(Yd8w child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Ydwl t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
Theorem YiZx {F}(s t:state 64 F)child err ret:
mapped s ->YG child ->YD s child ->Ya s(strlit "err")err ->Ylw s child ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->Ylw t child.
Proof.
intros M Fr Ev Err(sp & fp & X & Y & Bound & Al & Safe)Run.
destruct(YBw s child 64 M Fr Ev ltac:(lia)eq_refl)as(left & L).
destruct(YBw s child 184 M Fr Ev ltac:(lia)eq_refl)as(spent & S).
assert(H:holds(YcQ3 child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Ydwl s child sp fp Fr));auto].
intros a In;apply(Ycon s t child spent left err ret Ev Err S L Run).
intros i I;apply(Yd8w child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Ydwl t child sp fp Fr))in H as(P & Q);exists sp,fp;auto.
Qed.
End QaE.

Module QlK.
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
Import QnT Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qah.
Import QmT QdW.
Example closed_active_frame:forallb(entry_ok(strlit "ev")YaB9)(functions guestAst)=true /\forallb(entry_ok(strlit "cur_cont")YaB9)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")YaB9 prologue=true /\keeps_key(strlit "cur_cont")YaB9 prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yb7a {F}(s t:state 64 F)r:code s=Yi -> evaluate(prologue,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yao _ _(proj1 closed_active_frame)(prologue,s)C(proj1 prologue_keeps_active)r t E)|exact(Yao _ _(proj2 closed_active_frame)(prologue,s)C(proj2 prologue_keeps_active)r t E)].
Qed.
End QlK.

Module Qm3.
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
Import QkO QLG Qb1.
Import QlK Qd1 Qbr Qbe Qcv QEw.




Definition Y9F {F}(s:state 64 F)ev rec a(w:word_lab 64):=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma YceN {F}(s t:state 64 F)ev rec a w:Yx t=Yx s ->Y9F s ev rec a w ->Y9F t ev rec a w.
Proof. intro Eq;unfold Y9F;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma YaPj {F}(s t:state 64 F)ev rec err ret a w:
mapped s ->Ybd s ->Y9F s ev rec a w ->w2n rec+104<=w2n ev ->YdJ ev ->
Yen ev rec a ->Ya s(strlit "err")err ->evaluate(Ymd,s)=(Some(panSem.Return ret),t) ->Y9F t ev rec a w.
Proof.
intros M[empty Empty] (Ev & Rec & Tag)Sep(Room & Access)Outside Err Run.
pose proof(proj1 M)as C.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeC s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YcSn s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YJQ s t ev rec ret C Ev Rec Run)as(Et & Ct & Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End Qm3.

Module Qiy.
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
Definition YaIr(a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End Qiy.

Module QeG.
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
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbq Qbh.
Import QaAK QVj QUz QeO.
Import Qa7V.
Import Qbtx Qa3Y QEw Qap.
Import Q9k Qiy Qfc.



Import QiH Qre QdE QY.
Definition YjC {F}(s:state 64 F)child:=exists msg addr,
Yj s child 112=panSem.Word msg /\Yj s msg 136=panSem.Word(n2w 0) /\
Yj s msg 104=panSem.Word addr /\
(addr=n2w 0 \/YPk s addr \/Yj s msg 168=panSem.Word(n2w 1)).


Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
End QeG.

Module QawI.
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

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Theorem YeuI {F} (s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\YdS(w2n child) (globals t) /\ YdJ child /\Yj t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & m & u & last & _ & _ & Mark & Next & ->).
assert(Mu:mapped u)by exact(YP _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' & pc' & ls' & rt' & m' & v & last' & _ & _ & Mark' & Next' & ->).
assert(Mv:mapped v)by exact(YP _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args & b & locals' & sh & child & z & last'' & Args & Look & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YyY in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
pose proof(YP _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(Yya(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p & low & _ & Fl & Above & _ & -> & _ & G).
set(child:=Ypx(n2w 280)p)in *.
assert(Order:YdS(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:YdJ child).
{ apply YkS.
+ exact(YbcS _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+ exact(YbcS _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(YWH _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(Yeji(w2n child)en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(Yh8m en last'' child msg ret Mz Order Base K(proj1 Cells)Rest).
Qed.
Theorem YiP9 {F} (s t:state 64 F)parent kind msg ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\ YdJ child /\Yj t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YeuI entry u msg val Map eq_refl New)as(child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply(YcRe v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(Position & Keep).
destruct Position as(ptr & Cur & Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite Yq by(pose proof(proj1 Cells);lia);lia].
Qed.
End QawI.

Module Q1i.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Import Qid QbD QdQ.
Import QbF Q2k QXk.
Definition YbPf {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma Yfdl {F} keys off rhs p: off<>n2w 136 ->scalar_field keys rhs ->@YbPf F keys p ->
@YbPf F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Ycah _ _ _ _ K Empty Field V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _ off Ptr)V Store)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Store)as(L & G).
rewrite(Next u t fp e a ret(YP _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;rewrite(proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.

Lemma YgWg {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v :
k<>strlit "e" ->@YaBc F f args ->@YbPf F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e<=w2n a /\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia)V L B)as(Au & Eu & Mem & w & ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in *.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YP _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma YhJV {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@YbPf F(k::keys)p ->@YbPf F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(YgWg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma YhEi {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@YbPf F(k::keys)p ->@YbPf F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(YlT c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
exact(YgWg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition Ydcg:=QXk.pointer_suffix 2 YfoF.
Definition Yauv:=match Ydcg with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YdUv {F}:@YbPf F[strlit "msg"]Yauv.
Proof.
do 2(apply Yfdl;[vm_compute;discriminate|cbn;auto 10|]).
apply(YhJV _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
apply Yfdl;[vm_compute;discriminate|cbn;auto 10|].
apply(YhEi _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
do 4(apply Yfdl;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLD in Run;subst;reflexivity.
Qed.
Theorem Yb92 {F}:@Ybyx F 96 Yauv.
Proof.
do 2(apply Ycad;[split;vm_compute;congruence|]).
apply(Ye4t(strlit "acc_n")_ _ _ ltac:(discriminate) (@YcMr F _)).
apply Ycad;[split;vm_compute;congruence|].
apply Yg0Z;[discriminate|].
do 4(apply Ycad;[split;vm_compute;congruence|]).
apply Yg00.
Qed.
End Q1i.

Module QcK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QEU Q1i QQ QY QaF Qak Qat Qgn Qap QdW QaJ QbA.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition account_snapshot:=match Yauv with Seq _(Seq _ p)=>p|_=>Skip end.
Definition YdZZ:=match account_snapshot with DecCall _ _ _ _(Seq _ p)=>p|_=>Skip end.

Lemma Ygkk {F}(s:state 64 F)key msg off v:
Ya s key msg ->
eval s(panLang.Load One(QU.increment key(n2w off)))=Some v ->
v=ValWord(Y8(memory s)msg off).
Proof.
intros M;cbn[eval];rewrite(Ybc _ _ _ _ M).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold Y8;rewrite Read;reflexivity.
Qed.

Lemma YeGr {F}(s:state 64 F)msg off v:
Ya s(strlit "msg")msg ->
eval s(panLang.Load One(source_slot off))=Some v ->
v=ValWord(Y8(memory s)msg off).
Proof. apply Ygkk. Qed.

Lemma YfH2 {F}(s z:state 64 F)tab p ls sh ret:
code s=Yi ->
lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->
ret=ValWord(Y8(memory s)tab 24) /\ memory z=memory s /\globals z=globals s /\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_ && _)%bool in Lookup;[|discriminate Lookup];injection Lookup as <- <- <-.
change(Yh guestFn_htab_count)with(panLang.Return(YeB 24))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls(dec_clock s)]=>set(entry:=set_locals ls(dec_clock s))in Run end.
assert(T:Ya entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(Ya44 entry _ _(Ybc entry _ _(n2w 24)T)No)as Absent.
change(eval entry(YeB 24)=None)in Absent;change(eval entry(YeB 24)=Some v)in V;congruence. }
pose proof(Ygkk entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;repeat split;assumption ||reflexivity.
Qed.

Theorem YflO {F}(s t:state 64 F)e msg ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
memaddrs s(Y8(memory s)msg 152+n2w 24)%w /\exists u last:state 64 F,Yj u e 264=panSem.Word(Y8(memory s)(Y8(memory s)msg 152)24) /\
(forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\
mapped u /\globals u=globals s /\Ya u(strlit "msg")msg /\Ya u(strlit "e")e /\
evaluate(YdZZ,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & sh & v & mid & last & Args & Look & Count & Next & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(YeGr s msg _ _ M Read)in Look.
destruct(YfH2 s mid _ _ _ _ v(proj1 Map)Look Count)as(-> & Mem & G & Dom).
destruct(YcM _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_ & Field & Keep).
destruct(Ybi _ _ _ _ Write)as(L & Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(YP _ _ _ _ Write);exact(YP _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold Ya;rewrite L;exact Ptr|auto].
Qed.

Import Qfe Qav QcW.
Definition Yd9g:=match YdZZ with Seq _(Seq _ q)=>q|_=>Skip end.
Theorem YhbC {F}(s t:state 64 F)e msg ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(YdZZ,s)=(Some(panSem.Return ret),t) ->
memaddrs s(Y8(memory s)msg 160+n2w 24)%w /\exists u,Yj u e 272=panSem.Word(Y8(memory s)(Y8(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\
Ya u(strlit "e")e /\globals u=globals s /\
evaluate(Yd9g,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(YdZZ)with
(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)])
(Seq(Store(YaUO 272)(Var Local(strlit "acc_n")))Yd9g))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(Ydl p q s t ret(YlT p eq_refl)Run)as(v & Call & Next)end.
destruct(YqM _ _ _ _ _ Call)as(vs & b & ls & sh & w & mid & Args & Look & Count & ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as <-;rewrite(YeGr s msg _ _ M Read)in Look.
destruct(YfH2 s mid _ _ _ _ w(proj1 Map)Look Count)as(-> & Mem & G & Dom).
destruct(YcM _ _ _ _ _ _ Next)as(u & Write & Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_ & Field & Keep).
destruct(Ybi _ _ _ _ Write)as(L & G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold Ya;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.

Import QbF Qi3.
Lemma YeuR {F}(s t:state 64 F)e off rhs:
Ya s(strlit "e")e ->Ybd s ->scalar_field[]rhs ->
evaluate(Store(YaUO off)rhs,s)=(None,t) ->
Ya t(strlit "e")e /\ Ybd t /\
(forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(Yuk _ _ _ _ Put)as(v & V).
destruct(Ycah[]s rhs v ltac:(intros k Bad;inversion Bad)Empty Scalar V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ E)V Put)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Put)as(L & G).
split;[unfold Ya;rewrite L;exact E|split;[unfold Ybd;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma YfoW {F}(s t:state 64 F)e a ret:
Ya s(strlit "e")e ->Ybd s ->
a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->
evaluate(Yd9g,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & P & R).
destruct(YeuR _ _ e 120(Var Global(strlit "evm_empty"))E Empty eq_refl P)as(Eu & Hu & Ku).
destruct(YcM _ _ _ _ _ _ R)as(v & Q & T).
destruct(YeuR _ _ e 144(Var Global(strlit "evm_empty"))Eu Hu eq_refl Q)as(Ev & Hv & Kv).
destruct(YcM _ _ _ _ _ _ T)as(z & W & End).
destruct(YeuR _ _ e 216(panLang.Const(n2w 0))Ev Hv Logic.I W)as(_ & _ & Kz).
apply YLD in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.

Import QiG.
Theorem YkkK {F}(s t:state 64 F)e msg ret:
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
(msg+n2w 160)%w<>(e+n2w 264)%w ->
(Y8(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
(forall i,i=152 \/i=160 ->memaddrs t(Y8(memory s)msg i+n2w 24)%w) /\
Yj t e 264=panSem.Word(Y8(memory s)(Y8(memory s)msg 152)24) /\
Yj t e 272=panSem.Word(Y8(memory s)(Y8(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->
a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(YflO s t e msg ret Map E Msg Run)
as(D1 & u & last & Acc & K1 & Mu & Gu & Ms & Eu & R1 & Mem).
destruct(YhbC u last e msg ret Mu Eu Ms R1)
as(D2 & v & Stor & K2 & Ev & Gv & R2).
assert(EmptyV:Ybd v)by(unfold Ybd in *;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(YfoW v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:Y8(memory u)msg 160=Y8(memory s)msg 160)by(unfold Y8;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i[->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite <-Handle;change(memaddrs t((Y8(memory u)msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold Yj in *;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold Y8 at 1;rewrite K1 by exact St;reflexivity.
Qed.

Import QaL.
Definition YaIW(e a:word 64):=forall off,List.In off[168;176;264;272;120;144;216] ->
a<>(e+n2w off)%w.
Lemma Ydoj {F}(s t:state 64 F)e msg dst src:
Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Store(YaUO dst)(panLang.Load One(source_slot src)),s)=(None,t) ->
Yj t e dst=panSem.Word(Y8(memory s)msg src) /\
(forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(Yuk _ _ _ _ Run)as(v & V).
rewrite(YeGr s msg src v Msg V)in V.
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ E)V Run)as(_ & Eq & Keep);auto.
Qed.
Lemma Ybo {F}(s:state 64 F)tab off:Yj s tab off=panSem.Word(Y8(memory s)tab off).
Proof. unfold Y8,Yj;destruct(memory s _);reflexivity. Qed.
Definition YbcX {F}(s:state 64 F)msg(t:state 64 F)e:=
Y8(memory t)e 168=Y8(memory s)msg 152 /\
Y8(memory t)e 176=Y8(memory s)msg 160.
Theorem Yh8n {F}(s t:state 64 F)e msg ret:
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
(forall i,i=152 \/ i=160 ->
YaIW e(msg+n2w i)%w /\
YaIW e(Y8(memory s)msg i+n2w 24)%w) ->
evaluate(Yauv,s)=(Some(panSem.Return ret),t) ->
(forall frame:heap_assertion,(forall a,cells frame a ->YaIW e a) ->holds frame(memory s) ->holds frame(memory t)) /\
YbcX s msg t e /\ YOB t e 168 264 /\ YOB t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change Yauv with
(Seq(Store(YaUO 168)(panLang.Load One(source_slot 152)))
(Seq(Store(YaUO 176)(panLang.Load One(source_slot 160)))account_snapshot))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & U & R).
destruct(YcM _ _ _ _ _ _ R)as(v & V & Tail).
destruct(Ybi _ _ _ _ U)as(Lu & Gu).
destruct(Ybi _ _ _ _ V)as(Lv & Gv).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Msg).
destruct(Ydoj s u e msg 168 152 E Msg U)as(A & K1).
destruct(Ydoj u v e msg 176 160 Eu Mu V)as(B & K2).
assert(Pre:forall a,YaIW e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/ i=160 ->Y8(memory v)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160(or_intror eq_refl)).
assert(Ev:Ya v(strlit "e")e)by(unfold Ya;rewrite Lv;exact Eu).
assert(Mv:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Lv;exact Mu).
assert(SM:Y8(memory u)msg 160=Y8(memory s)msg 160).
{ unfold Y8;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(YkkK v t e msg ret(YP _ _ _ _ V(YP _ _ _ _ U Map))
ltac:(unfold Ybd;rewrite Gv,Gu;exact Empty)Ev Mv
ltac:(apply(proj1 S160);cbn;tauto)
ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto)Tail)as(Accessible & C & D & Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->
Y8(memory t)(Y8(memory s)msg i)24=Y8(memory v)(Y8(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold Y8 at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(Y8(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite <-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame(memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold YbcX;split;unfold Y8 at 1.
- rewrite Keep,K2 by frame_offsets;unfold Yj in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold Yj in B;rewrite B;reflexivity. }
split.
- exists(Y8(memory s)msg 152),(Y8(memory v)(Y8(memory s)msg 152)24),(Y8(memory t)(Y8(memory s)msg 152)24).
split;[unfold Yj;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply Ybo|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(Y8(memory s)msg 160),(Y8(memory v)(Y8(memory s)msg 160)24),(Y8(memory t)(Y8(memory s)msg 160)24).
split;[unfold Yj;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply Ybo|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.

Lemma YlfJ {F}(s t:state 64 F)e msg ret:
mapped s ->Ybd s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Yauv,s)=(Some(panSem.Return ret),t) ->
forall a,YaIW e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(YcM _ _ _ _ _ _ Run)as(u & First & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(v & Second & Tail).
destruct(Ybi _ _ _ _ First)as(L & G).
destruct(Ybi _ _ _ _ Second)as(L' & G').
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite L;exact Msg).
destruct(Ydoj s u e msg 168 152 E Msg First)as(_ & K1).
destruct(Ydoj u v e msg 176 160 Eu Mu Second)as(_ & K2).
destruct(YflO v t e msg ret(YP _ _ _ _ Second(YP _ _ _ _ First Map))
ltac:(unfold Ya;rewrite L';exact Eu)ltac:(unfold Ya;rewrite L';exact Mu)Tail)
as(_ & q & last & _ & K3 & Mq & Gq & Mmsg & Eq & Body & End).
destruct(YhbC q last e msg ret Mq Eq Mmsg Body)as(_ & z & _ & K4 & Ez & Gz & Done).
assert(EmptyZ:Ybd z)by(unfold Ybd;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(YfoW z last e a ret Ez EmptyZ),K4,K3,K2,K1 by(exact Done || (apply Out;cbn;tauto));reflexivity.
Qed.
End QcK.

Module QcVe.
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
Import Qag6 Qbtd Qbhr.
Definition after_bitmap:=match YY0 with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem YiPB {F} (s t:state 64 F)e msg fp sp len gas bank ret :
code s=Yi -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas -> Yj s e 72=panSem.Word bank ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
Yj u e 80=panSem.Word bm /\ Ya u(strlit "e")e /\ Ya u(strlit "msg")msg /\
w2n fp<=w2n bm /\ w2n bm+YLZ len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e /\ Ya next(strlit "msg")msg /\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE next u _(local_arg "jd")_ bm(Ybc next _ _(n2w 80)En)Jd Put)as(_ & New & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
assert(Transfer:forall i,i<80 -> Yj u e i=Yj s e i).
{ intros i Small;unfold Yj;rewrite Other;[change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(MapU:mapped s -> mapped u)by(intro Map;apply(YP _ _ _ _ Put);exact(YP _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite Yq in Above by lia;lia]. }
exists u,last,bm;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End QcVe.

Module QcVf.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Import Qid QbD QdQ.
Import QbF.
Definition Ycr2 {F} f args:=forall(s t:state 64 F)vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->Ybd s ->w2n a<w2n fp ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\Ybd t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma Ygl8 {F} (s t:state 64 F)fp sp e bytes a v:
w2n sp<=w2n e ->w2n a<w2n fp ->YcAH s t fp sp bytes v ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->Ybd s ->
scratch_below t fp e /\Ybd t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp(w & Empty);destruct Post as(base & low & R & Order & Alloc & End & Gl & Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma Yjz7 {F} : @Ycr2 F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Ygl8 entry t fp sp e 24 a ret Below Hi
(Ye5p entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma YjAl {F} : @Ycr2 F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Ygl8 entry t fp sp e 88 a ret Below Hi
(Ycaq entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp Empty).
Qed.

Lemma Ygma {F} args:@Ycr2 F(strlit "htab_count")args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
pose proof(Lookup)as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(Yuw _ _ _ _ Run)as R;destruct(YPI _ _ _ R)as([w] & ->).
rewrite evaluate_eqn in Run;cbn[Yh guestFn_htab_count body evaluate_body]in Run;cbv[Yh guestFn_htab_count body]in R;rewrite R in Run.
destruct(_<=?_)in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition YbJS {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma YdFm {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@YbJS F keys p ->
@YbJS F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Ycah _ _ _ _ K Empty Field V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _ off Ptr)V Store)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Store)as(L & G).
rewrite(Next u t fp e a ret(YP _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp & _ & _ & Ord & Below);destruct Sep as(Room & Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.

Lemma Ygmk {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v :
k<>strlit "e" ->@Ycr2 F f args ->@YbJS F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e+280<=dimword 64 /\w2n a<w2n fp) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto)V L B)as(Au & Eu & Mem & w & ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in *.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YP _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma YeHN {F} keys k f args p:k<>strlit "e" ->@Ycr2 F f args ->
@YbJS F(k::keys)p ->@YbJS F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(Ygmk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma YjzH {F} keys k f args p:k<>strlit "e" ->@Ycr2 F f args ->
@YbJS F(k::keys)p ->@YbJS F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(YlT c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
exact(Ygmk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem YjzY {F}:@YbJS F[strlit "msg"]after_bitmap.
Proof.
apply(YeHN _(strlit "logs")_ _ _ ltac:(discriminate) (@Yjz7 F)).
do 3(apply YdFm;[vm_compute;reflexivity|cbn;auto 10|]).
apply(YeHN _(strlit "del")_ _ _ ltac:(discriminate) (@YjAl F)).
do 3(apply YdFm;[vm_compute;reflexivity|cbn;auto 10|]).
apply(YeHN _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Ygma F _)).
apply YdFm;[vm_compute;reflexivity|cbn;auto|].
apply(YjzH _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Ygma F _)).
do 4(apply YdFm;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLD in Run;subst;reflexivity.
Qed.
End QcVf.

Module QcDp.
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
Import QT QN QU QY QRS QZI Qmo QQ QZ Qap Qkw QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcpr.
Import QbF QXi QcVe QcVf Qaw QacA QbP.
Theorem Yf0m {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Y7 s ->Ybd s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(YcQ7 s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0 & f0 & s0 & (_ & F0 & _) & (_ & _ & Floor0 & _)).
change(FLOOKUP(globals s)Yzw=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as <-.
destruct Final as(h1 & f1 & s1 & (_ & F1 & _) & (_ & _ & Floor1 & _)).
destruct(YcQ6 s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len).
destruct(YgaI u last e msg lo hi len gas bank ret(MapU Map)Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(_ & _ & _ & _ & spare & LastFloor & _).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as <-.
destruct(YiPB u last e msg lo hi len gas bank ret(proj1(MapU Map))Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)
as(v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e)by(exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:Ybd v)by(unfold Ybd;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals[strlit "msg"]v)by(intros k[<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(YjzY v endstate lo e a ret(MapV(MapU Map))Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia)Tail),Far',Far by lia;reflexivity.
Qed.
End QcDp.

Module QjN.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM QJ Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yjy {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\Yl t=Yl last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite H0;destruct(bool_decide _)eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End)as(t & Tail & Mem).
destruct H0 as(vs & Args & Look & Cl).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End QjN.

Module QBi.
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
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_ =>match YyK(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yauv.
Proof. vm_compute;reflexivity. Qed.
Lemma YkjM {F}(s t:state 64 F)ret:
evaluate(Yauv,s)=(Some(panSem.Return ret),t) ->
exists child,Ya s(strlit "e")child /\ret=ValWord child.
Proof.
intro Run;destruct(YcM _ _ _ _ _ _ Run)as(u & Put & _).
change(evaluate(Store(YaUO 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
unfold YaUO,QU.increment in Put;cbn[eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(YWH(strlit "e")Yauv eq_refl s t child ret E Run)].
Qed.

Local Transparent Yi.
Theorem Ygcg input ctxt s0 k s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists u child,reached QG.entry_call start Yauv u /\ret=ValWord child /\
Ya u(strlit "e")child /\Ya u(strlit "msg")msg /\
(forall a,YaIW child a ->memory t a=memory u a) /\
((forall i,i=152 \/i=160 ->YaIW child(msg+n2w i)%w /\
YaIW child(Y8(memory u)msg i+n2w 24)%w) ->
(forall frame:heap_assertion,(forall a,cells frame a ->YaIW child a) ->holds frame(memory u) ->holds frame(memory t)) /\
YbcX u msg t child /\YOB t child 168 264 /\ YOB t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(YgP _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)
as(u & last & Path & At & Slots & Run).
destruct(YkjM u last ret Run)as(e & E & Ret).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ u(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
destruct(Yjy _ _ _ _ _ Path _ _ Run)as(z & End & Same);rewrite Whole in End;injection End as <-.
assert(Mem:memory t=memory last)by exact(f_equal(@memory 64 _)Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal(@memaddrs 64 _)Same).
split;[rewrite Mem;exact(YlfJ u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Run)|].
intro Sep.
destruct(Yh8n u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Sep Run)as(Frame & Handles & A & B).
split;[rewrite Mem;exact Frame|split;[unfold YbcX in *;rewrite Mem;exact Handles|split;apply(YlB4 last t);assumption]].
Qed.

Import Parameters.
Import QZ Qaw Qaf QXi QY.
Lemma YdJR e a:w2n e+280<=dimword 64 ->
(w2n a<w2n e \/w2n e+280<=w2n a) ->YaIW e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(Yq e off ltac:(lia))in Sep;lia.
Qed.

Theorem YjQJ input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbK hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(Y8(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\YbcX s msg t child /\YOB t child 168 264 /\YOB t child 176 272.
Proof.
intros D start At Msg(_ & Fp & Sp) (_ & _ & Floor & Order & Upper & _)Older Room Run FitCode Tables.
destruct(Ygcg input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YN _ _ C _ _ At).
destruct(YcQ8 s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
pose proof(YiP4 s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At)Empty Msg Fp Sp Order Older Room
(Ybo s msg 120)FitCode(Ybo s msg 40)(Ybo s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->Y8(memory u)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;rewrite <-(Suffix _(YdJR e(msg+n2w i)%w ltac:(lia) (or_intror(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->YaIW e(msg+n2w i)%w /\YaIW e(Y8(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply YdJR;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold YbcX in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End QBi.

Module QAX.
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
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QBi QgB Qkw QcW QY Qdr Qat QaX QhP Qmo QO4 QZ Qap QhI Qaw QaJ QiG QaF QbD Qa7 QXi QaC.
Theorem Yejm {F} (s t:state 64 F)child parent kind msg ret :
code s=Yi -> child_arena s child -> YpE s ->
Ya s(strlit "parent")parent -> Ya s(strlit "child")child ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(YaBd,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child /\
(forall a,w2n a<w2n rec \/ w2n rec+104<=w2n a -> memory t a=memory s a).
Proof.
intros C(fp & sp & Fp & Sp & Order & Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as <-.
specialize(Room Order);set(rec:=Ypx(n2w 104)sp)in *.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
destruct(Y2T v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev & Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YcUA entry z rec parent prev child kind msg ret)as(_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(destruct Above;[left|right];lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.

Lemma YdQo {F}(s t:state 64 F)(e rec tab:word 64)field saved:
w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->
field<280 ->saved<280 ->w2n tab+32<=scratchStart ->
Y8(memory s)e field=tab ->YOB s e field saved ->memaddrs t=memaddrs s ->
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->
Y8(memory t)e field=tab /\ YOB t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle(ptr & n & current & P & N & Count & Dom & Le)Domain Keep.
assert(Ptr:ptr=tab)by(unfold Y8 in Handle;unfold Yj in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->Yj t e i=Yj s e i).
{ intros i I;unfold Yj;apply Keep;right;rewrite Yq by lia;lia. }
assert(C:Yj t tab 24=Yj s tab 24).
{ unfold Yj;apply Keep;left;rewrite Yq by
(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold Y8;change(theWord(Yj t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.

Import QacA QbF Qaf Qdd QdQ Qde QY QbP QbK QcW.
Local Transparent Yi.
Theorem YbKK input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbK hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
YbcX s msg t child /\YOB t child 168 264 /\YOB t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeD input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:YpE s)by exact(YeD input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(Yarc s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=YYy _ _ _ _ _ _ _ _ Body).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(YjQJ input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(YeuG entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=YWH _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:Y7 v)by exact(YcQ7 entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:YpE v)by exact(Yai4 _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent /\Ya v(strlit "kind")kind /\Ya v(strlit "msg")msg)
by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(Yejm v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(Ydwq v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(Y8(memory v)e 168=Y8(memory s)msg 152)in Addr.
change(Y8(memory v)e 176=Y8(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(YdQo v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' & A').
destruct(YdQo v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.

Import Qag Qay QaH.
End QAX.

Module QaEv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Definition Y7m(p sibling child:word 64):=if bool_decide(child=p)then sibling else child.
Definition YS1(live:word 64->Prop)p leaf i:=live i /\i<>p /\i<>leaf.
Definition Yfw1(m:YCi)nodes bits(live:word 64->Prop)(tag:word 64->word 64):=
forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->
Yfz m nodes(Yfz m nodes i off)0=i.
Theorem YjTt {F}(s:state 64 F) (after:YCi)nodes bits live tag parent sibling leaf:
Yqv s nodes bits live tag ->
Yfw1(memory s)nodes bits live tag ->Yfz(memory s)nodes leaf 0=parent ->
YS1 live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) ->
(forall i,live i ->Yfz after nodes i 24=tag i) ->
(forall i off,YS1 live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->
Yfz after nodes i off=Y7m parent sibling(Yfz(memory s)nodes i off)) ->
Yqv(set_memory after s)nodes bits(YS1 live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L & NP & NL);pose proof(Ordered i L)as(T & Bound & Branch).
assert(Valid:forall j off value,Ykm s nodes i off j ->Yfz after nodes i off=value ->
Ykm(set_memory after s)nodes i off value).
{ intros j off v[_ Dom]Eq;split;[|exact Dom];unfold Yfa;change(after(YbJ nodes i(n2w off))=Word v).
rewrite <-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T(Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal)as(l & h & LL & HH & VL & VH & SL & SH).
assert(Next:forall j off,Ykm s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->
Ykm(set_memory after s)nodes i off(Y7m parent sibling j) /\
YS1 live parent leaf(Y7m parent sibling j) /\w2n(tag i)<w2n(tag(Y7m parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(Y4c _ _ _ _ _ Slot)as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off(conj L(conj NP NL))Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf)by(intro Eq;pose proof(Parents i off L Internal Lane)as P;rewrite Read,Eq,Back in P;congruence).
unfold Y7m;destruct(bool_decide(j=parent))eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent)by(intro X;assert(bool_decide(j=parent)=true)by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL(or_introl eq_refl)VL SL)as(A & B & C).
destruct(Next h 16 HH(or_intror eq_refl)VH SH)as(D & E & G).
exists(Y7m parent sibling l),(Y7m parent sibling h);auto 7.
Qed.
End QaEv.

Module QbWL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Lemma YeMW tab nodes order cap(j:word 64)off:
YlR tab nodes order cap ->w2n j<=cap ->off<88 ->Ye8 order j<>(tab+n2w off)%w.
Proof. intros(A & B & C)J O E;apply(f_equal w2n)in E;rewrite(YMs _ _ _ C J),Yq in E;pose proof(w2n_lt order);lia. Qed.
Lemma YguR tab nodes order cap(i j:word 64)off:
YlR tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->
Ye8 order j<>YbJ nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(YaNa _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma YhOF m tab nodes order leaf cap j:
YlR tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap ->
(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
YapW m tab nodes leaf(Ye8 order j)=m(Ye8 order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->Ye8 order j<>(tab+n2w off)%w)by(exact(fun off=>YeMW _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->Ye8 order j<>YbJ nodes i(n2w off))
by(intros i off I O;exact(YguR _ _ _ _ _ _ _ R I J O)).
unfold YapW;destruct(bool_decide(leaf=Y8 m tab 56))eqn:E.
- unfold YUz;rewrite Yxe by(apply H;lia);rewrite Yxe by(apply N;lia);rewrite Yxe by(apply H;lia);reflexivity.
- assert(D:leaf<>Y8 m tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P & G & S);unfold YbTy,YUz,Yaho.
rewrite Yxe by(apply H;lia);rewrite Yxe by(apply N;[exact L|lia]).
rewrite Yxe by(apply H;lia);rewrite Yxe by(apply N;[exact P|lia]).
rewrite Yxe;[rewrite Yxe by(apply N;[exact S|lia]);reflexivity|].
unfold YaJ6;lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem YfFZ m tab leaf cap j:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
let moved:=theWord(m(Ye8 order last))in
YlR tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->
w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
YGM m tab leaf(Ye8 order j)=
if bool_decide(pos=last)then m(Ye8 order j)else
if bool_decide(j=pos)then Word moved else m(Ye8 order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=YSl m tab leaf).
assert(Head:Y8 ready tab 56=Y8 m tab 56)by(exact(Ycwd _ _ _ cap R P M)).
lazymatch goal with |- _ = ?rhs =>change(YapW ready tab nodes leaf(Ye8 order j)=rhs)end.
rewrite(YhOF ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(YeSJ _ _ _ cap R P M L(Path Ne)))).
unfold ready,YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
rewrite Yxe by(exact(YeMW tab nodes order cap j 24 R J ltac:(lia))).
unfold Ya9B;fold order moved;unfold YaKZ;destruct(bool_decide(pos=last));[reflexivity|].
rewrite Yxe by(exact(YguR tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos))eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply Yxe;intro Same;apply(f_equal w2n)in Same;destruct R as(_ & _ & OR).
rewrite(YMs _ _ _ OR J),(YMs _ _ _ OR P)in Same.
assert(Eq:j=pos)by(apply w2n_11;lia);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End QbWL.

Module Qbk8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Lemma Yb4l nodes cap(i j:word 64)x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
YbJ nodes i(n2w x)=YbJ nodes j(n2w y) ->i=j /\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n)in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n)by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(YqO nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)),
(YqO nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition YaAh off:=off=8 \/off=16.
Theorem YkGT m tab nodes p g sib leaf cap i off:
YuJ tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->YaAh off ->
let changed:=if bool_decide(g=n2w 0)then false else
if bool_decide(theWord(m(YbJ nodes g(n2w 8)))=p)then
bool_decide(i=g) && bool_decide(off=8)else bool_decide(i=g) && bool_decide(off=16)in
Yfz(YUz(Yaho m tab nodes p g sib)tab nodes leaf)nodes i off=
if changed then sib else Yfz m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T & Safe & R).
assert(O:off<32)by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32)by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->YbJ nodes i(n2w off)<>(tab+n2w field)%w)
by(intros field B Eq;exact(Yyl tab nodes cap i(n2w off)field(conj T(conj Safe R))I Off B(eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->YbJ nodes i(n2w off)<>YbJ nodes j(n2w 0))
by(intros j J Eq;destruct(Yb4l nodes cap i j off 0 Safe I J O ltac:(lia)Eq);unfold YaAh in Lane;lia).
assert(Left:theWord(YOt m(YbJ nodes sib(n2w 0))g(YbJ nodes g(n2w 8)))=theWord(m(YbJ nodes g(n2w 8)))).
{ rewrite Yxe;[reflexivity|intro Eq;destruct(Yb4l nodes cap g sib 8 0 Safe G S ltac:(lia)ltac:(lia)Eq);lia]. }
unfold Yfz,YUz,Yaho;rewrite Yxe by(apply H;lia);rewrite Yxe by(apply A;exact L);
rewrite Yxe by(apply H;lia);rewrite Yxe by(apply A;exact P).
unfold changed,YaJ6;destruct(bool_decide(g=n2w 0)).
- rewrite Yxe by(apply H;lia);rewrite Yxe by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(YbJ nodes g(n2w 8)))=p)).
all:lazymatch goal with |- context[bool_decide(?a = ?b) && bool_decide(?o = ?x)]=>destruct(bool_decide(a=b))eqn:Ei;destruct(bool_decide(o=x))eqn:Eo end.
all:cbn[andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite Yxe;[rewrite Yxe by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _ = YbJ ?ns ?gr(n2w ?x) =>destruct(Yb4l nodes cap i g off x Safe I G O ltac:(lia)Eq)as[Di Do]end;
assert(bool_decide(i=g)=true)by(apply bool_decide_spec;assumption);
match type of Do with ?o = ?x =>assert(bool_decide(off=x)=true)by(apply bool_decide_spec;assumption)end;congruence.
Qed.
End Qbk8.

Module Qaja.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Definition YaHN(m:YCi)nodes order(current:word 64) (live:word 64->Prop) (tag:word 64->word 64)bits:=
forall j,w2n j<w2n current ->exists i,m(Ye8 order j)=Word i /\live i /\tag i=bits /\Yfz m nodes i 16=j.
Theorem Yh7a m tab leaf cap current live tag bits(parent:word 64):
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Yfz m nodes leaf 16 in
Y8 m tab 24=current ->0<w2n current ->w2n current<=cap ->
YlR tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->
(forall i,live i ->w2n i<=cap) ->tag parent<>bits ->
YaHN m nodes order current live tag bits ->
(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
forall j,w2n j<w2n(current-n2w 1)%w ->exists k,
YGM m tab leaf(Ye8 order j)=Word k /\live k /\tag k=bits /\k<>parent /\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w)in *.
assert(Small:w2n last<w2n current)by exact(Ya7j current Positive).
destruct(Entries last Small)as(moved & Last & ML & MT & MP).
destruct(Entries j ltac:(lia))as(old & Old & OL & OT & OP).
assert(M:w2n(theWord(m(Ye8 order(Y8 m tab 24-n2w 1)%w)))<=cap)by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(YfFZ m tab leaf cap j R P M ltac:(lia)L Path)as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+ intro Eq;subst old;contradiction.
+ intro Eq;subst old;change(pos=j)in OP;assert(j=last)by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos))eqn:At.
+ apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last)in MP;assert(j=last)by congruence;rewrite H in J;lia.
+ exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos)by(symmetry;exact OP);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;assumption);congruence.
Qed.
End Qaja.

Module Qbv3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Import Qbk8 Qaja.
Lemma YdNa m tab leaf cap i off:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Yfz m nodes leaf 16 in
let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(Ye8 order last))in
YlR tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
(i<>moved \/off<>16) ->Yfz(YSl m tab leaf)nodes i off=Yfz m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(Y8G _ _ _ _ R)as Sep.
assert(Width:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
pose proof(Yyl tab nodes cap i(n2w off)24 Sep I Width ltac:(lia))as Head.
unfold YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
unfold Yfz;rewrite Yxe by congruence;unfold Ya9B;fold order moved;unfold YaKZ.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite Yxe;[rewrite Yxe by(exact(proj1(YaNa _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(Yb4l nodes cap i moved off 16(proj1(proj2 Sep))I M O ltac:(lia)Eq);tauto.
Qed.
Theorem YgFU m tab leaf cap current bits live tag i:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Yfz m nodes leaf 16 in
Y8 m tab 24=current ->0<w2n current ->
YlR tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits ->
(forall j,live j ->w2n j<=cap) ->YaHN m nodes order current live tag bits ->
forall off,YaAh off ->
Yfz(YSl m tab leaf)nodes i off=Yfz m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _(Ya7j current Positive))as(moved & Cell & L & Tag & _).
apply(YdNa m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End Qbv3.

Module QbCr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Import Qbk8.
Definition Ye9w(m:YCi)nodes p g i off:=
if bool_decide(g=n2w 0)then false else
if bool_decide(Yfz m nodes g 8=p)then bool_decide(i=g) && bool_decide(off=8)
else bool_decide(i=g) && bool_decide(off=16).
Lemma YlgH m nodes p g i off:
YaAh off ->i<>n2w 0 ->
(Yfz m nodes i off=p ->i=g) ->
(g<>n2w 0 ->Yfz m nodes g 8<>Yfz m nodes g 16 /\
(Yfz m nodes g 8=p \/Yfz m nodes g 16=p)) ->
Ye9w m nodes p g i off=bool_decide(Yfz m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold Ye9w;destruct(bool_decide(g=n2w 0))eqn:G.
- symmetry;destruct(bool_decide(Yfz m nodes i off=p))eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0)by(intro Eq;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live)as(Dist & Edge).
destruct(bool_decide(i=g))eqn:I.
+ apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];
destruct(bool_decide(Yfz m nodes g 8=p))eqn:A;
destruct(bool_decide(Yfz m nodes g 16=p))eqn:B;try reflexivity;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true)by(apply bool_decide_spec;exact H)end;congruence.
+ destruct(bool_decide(Yfz m nodes i off=p))eqn:Found.
* apply bool_decide_spec in Found;assert(bool_decide(i=g)=true)by(apply bool_decide_spec;auto);congruence.
* destruct(bool_decide(Yfz m nodes g 8=p));reflexivity.
Qed.
End QbCr.

Module QbCs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Lemma YlvJ tab nodes order cap i:
YlR tab nodes order cap ->w2n i<=cap ->
~YarG tab nodes order cap(YbJ nodes i(n2w 24)).
Proof.
intros R I[(off & F & E)|[(j & off & J & F & E)|(j & J & E)]].
- apply(Yyl tab nodes cap i(n2w 24)off(Y8G _ _ _ _ R)I ltac:(reflexivity)ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T & N & O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
apply(f_equal w2n)in E;rewrite(YqO nodes i(n2w 24)cap Safe I ltac:(reflexivity))in E.
assert(S:w2n(n2w off:word 64)<24)by(destruct F as[->|[->| ->]];reflexivity).
rewrite(YqO nodes j(n2w off)cap Safe J ltac:(lia))in E;change(w2n(n2w 24:word 64))with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];lia.
- exact(proj1(YaNa _ _ _ _ i i j 24 R I I J ltac:(lia))E).
Qed.
Theorem Yi9z {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf i:
YFk s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->
YGM(memory s)tab leaf(YbJ nodes i(n2w 24))=memory s(YbJ nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=YbJ nodes i(n2w 24)).
apply(YdAe s tab nodes order root bytes current cap live tag leaf
(Yij a(memory s a))Table L T Positive).
- intros b Eq W;change(b=a)in Eq;subst b;exact(YlvJ _ _ _ _ _(proj1 Table)I W).
- reflexivity.
Qed.
End QbCs.

Module QaCe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Record journal_parent_links(m:YCi)nodes root bits(live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;
journal_root_parent:Yfz m nodes root 0=n2w 0;
journal_children_back:Yfw1 m nodes bits live tag;
journal_children_distinct:forall i,live i ->tag i<>bits ->Yfz m nodes i 8<>Yfz m nodes i 16;
journal_parent_edge:forall i,live i ->i<>root -> let p:=Yfz m nodes i 0 in
live p /\tag p<>bits /\(Yfz m nodes p 8=i \/Yfz m nodes p 16=i)
}.
Lemma Ycqm {F}(s:state 64 F)nodes root bits live tag leaf:
Yqv s nodes bits live tag ->
journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->
let p:=Yfz(memory s)nodes leaf 0 in let sibling:=YaoJ(memory s)nodes leaf p in
live p /\tag p<>bits /\YS1 live p leaf sibling /\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot)as(P & Internal & Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P)as(_ & _ & Kids);destruct(Kids Internal)as(l & h & A & B & LL & HH & SL & SH).
pose proof(Y4c _ _ _ _ _ A)as Left;pose proof(Y4c _ _ _ _ _ B)as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,YaoJ;change(theWord(memory s(YbJ nodes p(n2w 8))))with(Yfz(memory s)nodes p 8);
change(theWord(memory s(YbJ nodes p(n2w 16))))with(Yfz(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf)by(intro X;assert(bool_decide(l=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End QaCe.

Module QaA2.
Import Base Classical.
Import words.
Import panSem.
Import QaCe QgP QaAx Q80 QLr Qea QaEv.
Open Scope N_scope.

Theorem YcyE {F} (s:state 64 F) (m:YCi)nodes moved root bits live tag :
journal_parent_links(memory s)nodes root bits live tag ->
Yqv s nodes bits live tag ->live root ->
(forall i off,live i ->off<32 -> m(YbJ moved i(n2w off))=memory s(YbJ nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->Yfz m moved i off=Yfz(memory s)nodes i off).
{ intros i off L Fit;unfold Yfz;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_ & _ & Edges);destruct(Edges Int)as(l & h & A & B & LL & HH & _).
assert(Child:live(Yfz(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A);exact LL|
rewrite(Y4c _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End QaA2.

Module QbNn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Import Qbk8.
Lemma Yhlp m tab nodes p g sib leaf cap i off:
YuJ tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) ->
(g=n2w 0 \/i<>g \/(off<>8 /\off<>16)) ->
Yfz(YUz(Yaho m tab nodes p g sib)tab nodes leaf)nodes i off=
Yfz(YOt m(YbJ nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep))as Safe.
assert(W:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->YbJ nodes i(n2w off)<>(tab+n2w field)%w)
by(intros f F Eq;exact(Yyl tab nodes cap i(n2w off)f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->
YbJ nodes i(n2w off)<>YbJ nodes j(n2w y))
by(intros j y J Y Ne Eq;destruct(Yb4l nodes cap i j off y Safe I J O Y Eq);tauto).
unfold Yfz,YUz,Yaho.
rewrite Yxe by(apply H;lia);rewrite Yxe by(apply N;[exact L|lia|exact NL]).
rewrite Yxe by(apply H;lia);rewrite Yxe by(apply N;[exact P|lia|exact NP]).
rewrite Yxe;[reflexivity|];unfold YaJ6;destruct(bool_decide(g=n2w 0))eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0)by(intro X;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with |- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem YkGW m tab nodes p g sib leaf cap i:
YuJ tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
i<>p ->i<>leaf ->
Yfz(YUz(Yaho m tab nodes p g sib)tab nodes leaf)nodes i 0=
if bool_decide(i=sib)then g else Yfz m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(Yhlp _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold Yfz;destruct(bool_decide(i=sib))eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite Yxe;[reflexivity|intro Eq;destruct(Yb4l nodes cap i sib 0 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq)as[D _];
assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem YkGU m tab nodes p g sib leaf cap i:
YuJ tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
(g=n2w 0 \/i<>g) ->
Yfz(YUz(Yaho m tab nodes p g sib)tab nodes leaf)nodes i 16=Yfz m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(Yhlp _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia)ltac:(right;discriminate)ltac:(right;discriminate)ltac:(tauto)).
unfold Yfz;rewrite Yxe;[reflexivity|intro Eq;destruct(Yb4l nodes cap i sib 16 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq);lia].
Qed.
End QbNn.

Module QbJe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL.
Import Qbk8.
Theorem YkGX m tab nodes p g sib leaf cap:
YuJ tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->
Y8(YUz(Yaho m tab nodes p g sib)tab nodes leaf)tab 56=
if bool_decide(g=n2w 0)then sib else Y8 m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 ->
(tab+n2w 56)%w<>YbJ nodes i off)
by(intros i off I O;exact(Yyl tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold Y8,YUz,Yaho.
rewrite Yxe by frame_offsets;rewrite Yxe by(apply A;[exact L|reflexivity]);
rewrite Yxe by frame_offsets;rewrite Yxe by(apply A;[exact P|reflexivity]).
unfold YaJ6;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with |- context[YOt _(if ?e then _ else _)_ _]=>destruct e end;
rewrite Yxe by(apply A;[exact G|reflexivity]);rewrite Yxe by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem YiRL m tab nodes leaf cap:
YuJ tab nodes cap ->w2n leaf<=cap ->
Y8(YUz(YOt m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold Y8,YUz;rewrite Yxe by frame_offsets;
rewrite Yxe by(exact(Yyl tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity)ltac:(lia)));
rewrite put_at;reflexivity. Qed.
End QbJe.

Module QbFV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe.
Definition YbVc(root p sibling:word 64):=if bool_decide(root=p)then sibling else root.
Definition Ya8o(sibling grand i old:word 64):=if bool_decide(i=sibling)then grand else old.
Lemma Ydle p sibling:Y7m p sibling p=sibling.
Proof. unfold Y7m;destruct(bool_decide(p=p))eqn:E;[reflexivity|assert(bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma YcJ5 p sibling c:c<>p ->Y7m p sibling c=c.
Proof. intro D;unfold Y7m;destruct(bool_decide(c=p))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem YhRO m after nodes root bits live tag leaf p sib g:
journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->
Yfz m nodes leaf 0=p ->Yfz m nodes p 0=g ->
YS1 live p leaf sib ->Yfz m nodes sib 0=p ->
((Yfz m nodes p 8=leaf /\Yfz m nodes p 16=sib) \/
(Yfz m nodes p 8=sib /\Yfz m nodes p 16=leaf)) ->
(forall i off,live i ->tag i<>bits ->YaAh off ->live(Yfz m nodes i off)) ->
(forall i,YS1 live p leaf i ->Yfz after nodes i 0=Ya8o sib g i(Yfz m nodes i 0)) ->
(forall i off,YS1 live p leaf i ->tag i<>bits ->YaAh off ->
Yfz after nodes i off=Y7m p sib(Yfz m nodes i off)) ->
journal_parent_links after nodes(YbVc root p sib)bits(YS1 live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR)as(P & PI & AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL & SP & SD).
assert(Grole:p<>root ->YS1 live p leaf g /\tag g<>bits /\(Yfz m nodes g 8=p \/Yfz m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne)as(GL & GI & E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);
destruct Pair as[(A & B')|(A & B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,YS1 live p leaf i ->tag i<>bits ->YaAh off ->
Yfz m nodes i off<>leaf /\Yfz m nodes i off<>sib).
{ intros i off(V & Ne & _)Internal Lane;pose proof(Back i off V Internal Lane)as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,YS1 live p leaf i ->tag i<>bits ->YaAh off ->
let c:=Yfz m nodes i off in
YS1 live p leaf(Y7m p sib c) /\ Yfz after nodes(Y7m p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane)as(NL & NS).
pose proof(Back i off(proj1 Keep)Internal Lane)as B;fold c in B,NL,NS.
destruct(classical_dec(c=p))as[Eq|D].
- rewrite Eq,Ydle in *;split;[exact Sib|rewrite(Par sib Sib);unfold Ya8o;destruct(bool_decide(sib=sib))eqn:S].
+ congruence.
+ assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence.
- rewrite YcJ5 by exact D;assert(K:YS1 live p leaf c)by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold Ya8o;destruct(bool_decide(c=sib))eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold YbVc;destruct(bool_decide(root=p))eqn:E.
+ apply bool_decide_spec in E;rewrite(Par sib Sib);unfold Ya8o;destruct(bool_decide(sib=sib))eqn:D;[congruence|assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence].
+ assert(K:YS1 live p leaf root)by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold Ya8o;destruct(bool_decide(root=sib))eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl))as(_ & A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl))as(_ & B).
pose proof(Dist i(proj1 K)Internal);unfold Y7m;destruct(bool_decide(Yfz m nodes i 8=p))eqn:X;destruct(bool_decide(Yfz m nodes i 16=p))eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V & NP & NL);rewrite(Par i K);unfold Ya8o.
destruct(bool_decide(i=sib))eqn:E.
+ apply bool_decide_spec in E;assert(D:p<>root)by(intro X;unfold YbVc in NotRoot;assert(bool_decide(root=p)=true)as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D)as(GK & GI & GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite Ydle;auto.
+ assert(NS:i<>sib)by(intro X;assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold YbVc in NotRoot;destruct(bool_decide(root=p))eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR)as(Q & QI & Edge);set(q:=Yfz m nodes i 0)in *.
assert(QP:q<>p)by(intro X;rewrite X in Edge;destruct Pair as[(A & B)|(A & B)];destruct Edge;congruence).
assert(QK:YS1 live p leaf q)by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply YcJ5;exact NP.
Qed.
End QbFV.

Module QbWM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Theorem YcT1 {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Yfz m nodes leaf 0 in let sib:=YaoJ m nodes leaf p in
YFk s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->YaHN m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
let g:=Yfz m nodes p 0 in let after:=YGM m tab leaf in
Y8 after tab 56=YbVc root p sib /\
(forall i,YS1 live p leaf i ->Yfz after nodes i 0=Ya8o sib g i(Yfz m nodes i 0)) /\
(forall i,live i ->tag i=bits ->Yfz after nodes i 16=Yfz(YSl m tab leaf)nodes i 16) /\
(forall i off,YS1 live p leaf i ->tag i<>bits ->YaAh off ->
Yfz after nodes i off=Y7m p sib(Yfz m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yj in *;rewrite Ord;reflexivity).
assert(K:Y8 m tab 24=current)by(unfold m,Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yj in *;rewrite Root;reflexivity).
destruct(Ycqm s nodes root bits live tag leaf Order Links L Nonroot)as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=Yfz m nodes p 0).
set(ready:=YSl m tab leaf).
destruct(Leaves leaf L Leaf)as(PB & _);change(w2n(Yfz m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Ya7j current Pos))as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(Ye8 order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Y8 ready tab 56=root)by(rewrite <-H;apply(Ycwd _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->Yfz ready nodes i 0=Yfz m nodes i 0).
{ intros i I;rewrite <-N;apply(YdNa _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->YaAh off ->Yfz ready nodes i off=Yfz m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(YgFU _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YaoJ ready nodes leaf p=sib).
{ unfold sib,YaoJ;change(theWord(ready(YbJ nodes p(n2w 8))))with(Yfz ready nodes p 8);
change(theWord(ready(YbJ nodes p(n2w 16))))with(Yfz ready nodes p 16);
rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(Yfz m nodes g 8=p \/Yfz m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YGM m tab leaf=YUz(Yaho ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(YapW ready tab(Y8 m tab 40)leaf=rhs)end;rewrite N;unfold YapW;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YbTy;fold(Yfz ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));
fold p;fold(Yfz ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(YUz(Yaho ready tab nodes p g(YaoJ ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(YkGX _ _ _ _ _ _ _ cap(Y8G _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L)),Head.
unfold YbVc;destruct(bool_decide(root=p))eqn:B;destruct(bool_decide(g=n2w 0))eqn:E;try reflexivity.
+ apply bool_decide_spec in B;assert(Q:g=n2w 0)by(unfold g;rewrite <-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;exact Q);congruence.
+ apply bool_decide_spec in E;assert(D:p<>root)by(intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D)as(GV & _);exfalso;apply(NZ g GV);exact E.
- split.
+ intros i(V & NP & NL);rewrite Final,(YkGW _ _ _ _ _ _ _ cap i(Y8G _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib))(Idx _ L)(Idx _ V)NP NL),(Pr i(Idx _ V));reflexivity.
+ split.
* intros i V It;rewrite Final;apply(YkGU _ _ _ _ _ _ _ cap i(Y8G _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n)as(_ & GI & _);congruence].
* intros i off(V & _ & _)Internal Lane;rewrite Final.
rewrite(YkGT ready tab nodes p g sib leaf cap i off(Y8G _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)Lane).
change((if Ye9w ready nodes p g i off then sib else Yfz ready nodes i off)=Y7m p sib(Yfz m nodes i off));rewrite(YlgH ready nodes p g i off Lane(NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane)as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G)as(GV & GI & Edge);rewrite(Kid g 8 GV GI(or_introl eq_refl)),(Kid g 16 GV GI(or_intror eq_refl));auto.
Qed.
Theorem Yjaf {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Yfz m nodes leaf 0 in let sib:=YaoJ m nodes leaf p in
YFk s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->YaHN m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
Yqv(set_memory(YGM m tab leaf)s)nodes bits(YS1 live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Order & _ & Bounds & _) & _).
destruct(Ycqm s nodes root bits live tag leaf Order Links L D)as(_ & _ & S & Strict).
destruct(YcT1 s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_ & _ & _ & Kids).
apply(YjTt s _ nodes bits live tag p sib leaf Order(journal_children_back _ _ _ _ _ _ Links)eq_refl S Strict).
- intros i V;unfold Yfz,m;rewrite(Yi9z s tab nodes order root bytes current cap live tag leaf i T L Tag Pos(Bounds i V)).
exact(Y4c _ _ _ _ _(proj1(Order i V))).
- exact Kids.
Qed.
End QbWM.

Module Qal3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QbWL Qa7.
Lemma Yliz tab nodes order cap f:
YlR tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 ->
~YarG tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C[(off & D & E)|[(j & off & J & D & E)|(j & J & E)]].
- destruct D as[->|[->| ->]];apply Ydg in E;try congruence;change(dimword 64)with 18446744073709551616;lia.
- exact(Yyl tab nodes cap j(n2w off)f(Y8G _ _ _ _ R)J ltac:(destruct D as[->|[->| ->]];reflexivity)F E).
- exact(YeMW tab nodes order cap j f R J F(eq_sym E)).
Qed.
Theorem Yf9k {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:
YFk s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
f<88 ->f<>24 ->f<>56 ->f<>72 ->
YGM(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(YdAe s tab nodes order root bytes current cap live tag leaf(Yij a(memory s a))T L Tag Pos).
- intros b Eq Inside;change(b=a)in Eq;subst b;exact(Yliz tab nodes order cap f(proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End Qal3.

Module QcqP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.

Import Qbk8 Qaja.
Import Qbv3 QbWL.
Lemma Yke5 m tab leaf cap:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Yfz m nodes leaf 16 in
let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(Ye8 order last))in
YlR tab nodes order cap ->w2n moved<=cap ->pos<>last ->
Yfz(YSl m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(Yyl tab nodes cap moved(n2w 16)24(Y8G _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as H.
unfold YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
unfold Yfz;rewrite Yxe by congruence;unfold Ya9B;fold order moved;unfold YaKZ.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem Yh69 m tab leaf current cap live tag bits j k:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Yfz m nodes leaf 16 in
Y8 m tab 24=current ->0<w2n current ->w2n current<=cap ->YlR tab nodes order cap ->
w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->
YaHN m nodes order current live tag bits ->
(leaf<>Y8 m tab 56 ->Ya2w m nodes leaf cap) ->
w2n j<w2n(current-n2w 1)%w ->YGM m tab leaf(Ye8 order j)=Word k ->
Yfz(YSl m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w)in *.
pose proof(Ya7j current Pos)as Last;fold last in Last.
destruct(Entries last Last)as(moved & End & ML & MT & MP).
destruct(Entries j ltac:(lia))as(old & Pre & OL & OT & OP).
assert(M:w2n(theWord(m(Ye8 order(Y8 m tab 24-n2w 1)%w)))<=cap)by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved)by(intro E;rewrite E,MP in OP;rewrite <-OP in J;lia).
pose proof(YfFZ m tab leaf cap j R P M ltac:(lia)L Path)as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:Yfz(YSl m tab leaf)nodes old 16=j).
{ rewrite <-OP;unfold nodes;apply(YdNa _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last))eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos))eqn:At.
+ apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(Yke5 m tab leaf cap R M)as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true)by(apply bool_decide_spec;exact E);congruence.
+ rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End QcqP.

Module QcDq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QbWM.
Theorem Yjae {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Yfz m nodes leaf 0 in
YFk s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->YaHN m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
journal_parent_links(YGM m tab leaf)nodes(Y8(YGM m tab leaf)tab 56)
bits(YS1 live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(YcT1 s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(R & Par & _ & Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=YaoJ m nodes leaf p);set(g:=Yfz m nodes p 0).
pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & Root & _) & _).
destruct(Ycqm s nodes root bits live tag leaf Ord Links L D)as(P & PI & S & _).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D)as(_ & _ & E);fold p in E.
assert(Pair:(Yfz m nodes p 8=leaf /\Yfz m nodes p 16=sib) \/
(Yfz m nodes p 8=sib /\Yfz m nodes p 16=leaf)).
{ unfold sib,YaoJ;change(theWord(m(YbJ nodes p(n2w 8))))with(Yfz m nodes p 8).
destruct(bool_decide(Yfz m nodes p 8=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:Yfz m nodes p 8<>leaf)by(intro X;assert(bool_decide(Yfz m nodes p 8=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(YhRO m(YGM m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite <-A;apply Back;first[assumption|right;reflexivity]|rewrite <-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V)as(_ & _ & Next);destruct(Next Int)as(l & h & A & B & LL & HH & _).
unfold m;destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A)|rewrite(Y4c _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End QcDq.

Module QcDr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QbWM.
Import QcqP.
Theorem YjOc {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Yfz m nodes leaf 0 in
YFk s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->YaHN m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
YaHN(YGM m tab leaf)nodes order(current-n2w 1)%w(YS1 live p leaf)tag bits /\
forall i,YS1 live p leaf i ->tag i=bits ->w2n(Yfz(YGM m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & _).
pose proof Tree as(_ & _ & Idx & Leaves).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yj in *;rewrite Ord;reflexivity).
assert(C:Y8 m tab 24=current)by(unfold m,Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yj in *;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag))as P;change(w2n(Yfz m nodes leaf 16)<=cap)in P.
pose proof(Yc6Z s nodes root bits cap live tag leaf Tree L Tag D)as Path;change(Ya2w m nodes leaf cap)in Path.
destruct(YcT1 s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_ & _ & LeafPos & _);fold m bits in LeafPos.
destruct(Entries _(Ya7j current Pos))as(moved & End & ML & MT & MP).
assert(M:w2n(theWord(m(Ye8 order(current-n2w 1)%w)))<=cap)by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D)as(_ & PI & _);fold p in PI.
split.
- intros j J.
pose proof(Yh7a m tab leaf cap current live tag bits p)as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R(Idx _ L)P Idx PI Entries(fun _=>Path)j J)as(k & Read & Alive & Terminal & NP & NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(Yh69 m tab leaf current cap live tag bits j k)as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R(Idx _ L)P Idx Entries(fun _=>Path)J Read).
- intros i(V & _ & _)It;rewrite(LeafPos i V It).
pose proof(YeSH m tab leaf cap i 16)as Field;rewrite N,O,C in Field.
destruct(Field R P M(Idx _ V)ltac:(lia))as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End QcDr.

Module QVm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QbWM.
Import Qal3 QcqP QcDq QcDr.
Definition YHM {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=
YFk s tab nodes order root bytes current cap live tag /\
journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag /\
YaHN(memory s)nodes order current live tag(bytes*n2w 8)%w.
Theorem Yenm {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let p:=Yfz m nodes leaf 0 in let after:=YGM m tab leaf in
YHM s tab nodes order root bytes current cap live tag ->0<w2n current ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->
YHM(set_memory after s)tab nodes order(Y8 after tab 56)bytes(current-n2w 1)%w cap(YS1 live p leaf)tag.
Proof.
intros m p after(T & Links & Entries)Pos L Leaf D;set(bits:=(bytes*n2w 8)%w)in *.
pose proof T as(R & Size & Bytes & Count & Nodes & OrderSlot & Root & Tree & _).
pose proof Tree as(Ord & RootLive & Idx & _).
pose proof(Yjae s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as Parents.
destruct(YjOc s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(Items & Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->
Yaj s tab off v ->Yaj(set_memory after s)tab off v).
{ intros off v Small A B C[Dom Old];split;[exact Dom|].
change(YGM(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(Yf9k s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':Yaj(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(Yf9N s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':Yaj(set_memory after s)tab 56(Y8 after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(Ya7j current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(Yjaf s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+ destruct(YcT1 s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(New & _).
fold m after p in New;rewrite New;unfold YbVc;destruct(bool_decide(root=p))eqn:Same.
* exact(proj1(proj2(proj2(Ycqm s nodes root bits live tag leaf Ord Links L D)))).
* split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;exact X);congruence|congruence]].
+ split;[intros i(V & _);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot)as(Q & Internal & Edge).
set(q:=Yfz after nodes i 0)in *.
split;[exact Q|split;[exact Internal|]].
change(w2n(Yfz after nodes q 0)<=cap).
destruct(classical_dec(q=Y8 after tab 56))as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _(proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J)as(i & Read & V & _);exists i;auto.
Qed.
End QVm.

Module QcDs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QnO QOV QlD Q2i QgP QwX.
Import Q4T QVm QaCe QaA2 Q80 Qaja.
Definition Ydax {F} (s:state 64 F)tab nodes order root bytes pos nl cap live tag :=
YMK s tab nodes order root bytes pos nl cap live tag /\
journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag /\
forall j,w2n j<w2n(pos+n2w 1)%w -> exists i,memory s(Ye8 order j)=Word i /\
((live i /\ tag i=(bytes*n2w 8)%w) \/ i=nl) /\ Yfz(memory s)nodes i 16=j.
End QcDs.

Module Qdlz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import Base Classical.
Import words.
Import panSem.
Import QaCe QgP QaAx Q80 QLr Qea QaEv.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:YCi)nodes moved root bits live tag :
journal_parent_links(memory s)nodes root bits live tag ->
Yqv s nodes bits live tag ->live root ->
(forall i off,live i ->(off=0 \/ off=8 \/ off=16) -> m(YbJ moved i(n2w off))=memory s(YbJ nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/ off=8 \/ off=16) ->Yfz m moved i off=Yfz(memory s)nodes i off).
{ intros i off L Fit;unfold Yfz;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/ off=8 \/ off=16)by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L)as(_ & _ & Edges);destruct(Edges Int)as(l & h & A & B & LL & HH & _).
assert(Child:live(Yfz(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A);exact LL|
rewrite(Y4c _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D)as(P & I & Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem YiXr {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
YMK s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
(journal_parent_links(memory s)old root(n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory s(Ye8 order j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ Yfz(memory s)old i 16=j)) ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,YdP t tab heap nodes ord count size stride(2*cap) /\
YMK t tab nodes ord root(n2w size)pos nl(2*cap)live tag /\insertion_parent live tag(YlN t nodes)root d p n /\ journal_parent_links(memory t)nodes root(n2w size*n2w 8)%w live tag /\
(forall j,w2n j<w2n count ->exists i,memory t(Ye8 ord j)=Word i /\((live i /\ tag i=(n2w size*n2w 8)%w) \/ i=nl) /\ Yfz(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large(Links & Inverse)Run.
destruct Lay as(R & KLo & KEnd & P & Width & Len & Str & K & N & Count & O).
pose proof R as(Lo & NR & OR).
destruct(YcR3 s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn & oo & PN & PO & AN & _ & Above & R2 & Root & Copy & OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YgSa s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YP _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2 & Par2).
assert(Slots:YaHB s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yy)with 2952790016 in Lim.
destruct(YbHz s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)
as(nodes & ord & stop & Layout & _).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & [_ Node] & _ & [_ Order]).
rewrite Node in PN;injection PN as <-;rewrite Order in PO;injection PO as <-.
split;[exact(proj1(YaSt s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_ & Tree & _);destruct Tree as(Ordered & Top & Bounds & _).
apply(copied_journal_parents s(memory t)old nodes root(n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V[->|[->| ->]];first[exact(Copy i 0(Bounds i V)eq_refl)|exact(Copy i 1(Bounds i V)eq_refl)|exact(Copy i 2(Bounds i V)eq_refl)].
- intros j J;destruct(Inverse j J)as(i & Entry & Leaf & Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap)by(destruct Leaf as[(V & _)| ->];[destruct Stage as(_ & (_ & _ & B & _) & _);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl)as Lane;change(memory t(YbJ nodes i(n2w 16))=memory s(YbJ old i(n2w 16)))in Lane;unfold Yfz;rewrite Lane;exact Ordinal.
Qed.
End Qdlz.

Module QdlA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import Q80 QcfO QcDs Qdlz QaA2.
Theorem YiXt {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
Ydax s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
YjO cap stride ->YjW cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,YaBR t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag /\ Ydax t tab nodes ord root(n2w size)pos nl(2*cap)live tag.
Proof.
intros count M Base Layout(Stage & Links & Inverse)Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXr entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large(conj Links Inverse)Call)as(-> & nodes & ord & Layout2 & Stage2 & Parent & Links2 & Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
pose proof(YZS pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(YeAY pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaS _ _ _)ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit])Tail)as(Ret & Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(Ydax fin tab nodes ord root(n2w size)pos nl(2*cap)live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as(Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(YdAA pre fin tab nodes ord idx(2*cap)d ret Ranges BI(YaS _ _ _)ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit])Ns Tail)as(_ & _ & Header & Other & Order).
pose proof Stage2 as(_ & (Ordered & Top & B & _) & _).
assert(Field:forall i off,live i ->off<32 ->memory fin(YbJ nodes i(n2w off))=memory pre(YbJ nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(YcyE pre(memory fin)nodes nodes root(n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count)in J;destruct(Inv2 j J)as(i & E & Leaf & Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold Yfz;destruct Leaf as[(V & _)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia)ltac:(congruence)ltac:(lia));exact Slot.
Qed.
End QdlA.

Module QdlB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe QbFV QJ1 Q1h.
Theorem YjfZ m after nodes root bits live tag n p ni nl d:
journal_parent_links m nodes root bits live tag ->live root ->live n ->Yfz m nodes n 0=p ->
~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
(forall i off,live i ->tag i<>bits ->YaAh off ->live(Yfz m nodes i off)) ->
(forall i,live i ->Yfz after nodes i 0=Ya8o n ni i(Yfz m nodes i 0)) ->
Yfz after nodes ni 0=p ->Yfz after nodes nl 0=ni ->
(forall i off,live i ->tag i<>bits ->YaAh off ->
Yfz after nodes i off=Y7m n ni(Yfz m nodes i off)) ->
((Yfz after nodes ni 8=n /\Yfz after nodes ni 16=nl) \/
(Yfz after nodes ni 8=nl /\Yfz after nodes ni 16=n)) ->
journal_parent_links after nodes(Yr2 p ni root)bits(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=YkM live ni nl);set(tag':=Ymu tag ni nl d bits).
assert(VI:live' ni)by(unfold live',YkM;auto).
assert(VL:live' nl)by(unfold live',YkM;auto).
assert(V:forall i,live i ->live' i)by(unfold live',YkM;auto).
assert(OT:forall i,live i ->tag' i=tag i)by(intros i L;unfold tag',Ymu;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d)by(unfold tag',Ymu;destruct(decide _);congruence).
assert(TL:tag' nl=bits)by(unfold tag',Ymu;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0 <->n=root).
{ split;[intros Z;destruct(classical_dec(n=root))as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite <-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:Yfz after nodes n 0=ni)by(rewrite(OldP n N);unfold Ya8o;destruct(bool_decide(n=n))eqn:E;[reflexivity|assert(bool_decide(n=n)=true)by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->Yfz after nodes i 0=Yfz m nodes i 0)
by(intros i L D;rewrite(OldP i L);unfold Ya8o;destruct(bool_decide(i=n))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i[L|[->| ->]];auto.
- unfold Yr2;destruct(decide(p=n2w 0))as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off[L|[->| ->]]Int Lane.
+ rewrite(OT i L)in Int;rewrite(Edge i off L Int Lane);set(c:=Yfz m nodes i off).
assert(LC:live c)by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane)as B;fold c in B.
destruct(classical_dec(c=n))as[Eq|D];[rewrite Eq,Ydle,NewP;congruence|rewrite YcJ5 by exact D;rewrite Other by assumption;exact B].
+ destruct Branch as[(A & B)|(A & B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+ contradiction.
- intros i[L|[->| ->]]Int.
+ rewrite(OT i L)in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold Y7m;destruct(bool_decide(Yfz m nodes i 8=n))eqn:A;destruct(bool_decide(Yfz m nodes i 16=n))eqn:B;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+ destruct Branch as[(A & B)|(A & B)];congruence.
+ contradiction.
- intros i[L|[->| ->]]Nonroot.
+ destruct(classical_dec(i=n))as[->|D].
* rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A & _)|(_ & B)];auto]].
* rewrite Other by assumption.
assert(IR:i<>root)by(intro X;unfold Yr2 in Nonroot;destruct(decide(p=n2w 0))as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR)as(Q & QI & E);set(q:=Yfz m nodes i 0)in *.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply YcJ5;exact D.
+ rewrite NewP;assert(D:p<>n2w 0)by(intro Eq;unfold Yr2 in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root)by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR)as(Q & QI & E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply Ydle.
+ rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_ & B)|(A & _)];auto]].
Qed.
End QdlB.

Module QdlC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbd QU Qgn Qad Qea QsR QgP QaAx Q80 QHa QcpF QcpE QcTb Q27 QiL QaCe Qbk8 QdlB QbFV QaEv QJ1 Q1h Qvx.
Open Scope N_scope.

Lemma YkkA left right n ni off :
left<>right -> (left=n \/ right=n) ->YaAh off ->
(if decide(off=YasE left n)then ni else if decide(off=8)then left else right)
=Y7m n ni(if decide(off=8)then left else right).
Proof.
intros Dist Side[->| ->];unfold YasE,Y7m;
repeat destruct(decide _);repeat destruct(bool_decide _)eqn:H;try reflexivity;
repeat match goal with H:bool_decide _=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>assert(~P)by(intro E;apply(proj2(bool_decide_spec P))in E;congruence);clear H end;
intuition congruence.
Qed.

Theorem Yjha {F}(s t:state 64 F)tab nodes order cap root bits live tag n p ni nl d ret :
YlR tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->Yqv s nodes bits live tag ->
live root -> live n ->Yfz(memory s)nodes n 0=p ->
(forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl -> ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
Ya s(strlit "t")tab -> eval s(YeB 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
journal_parent_links(memory t)nodes(Yr2 p ni root)bits(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as[NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/ live p).
{ destruct(classical_dec(n=root))as[->|Other];[left;congruence|right;rewrite <-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap)by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p)by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(YeBC s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence)ltac:(congruence)IP T Read I L Sub P Run)
as(A & B & C & Branch & _).
assert(Convert:forall i off v,Yfa t nodes i off v -> Yfz(memory t)nodes i off=v)
by(intros i off v E;unfold Yfa,Yfz in *;rewrite E;reflexivity).
apply(YjfZ(memory s) (memory t)nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int[->| ->];destruct(Tree i V)as(_ & _ & Children);
destruct(Children Int)as(l & h & Left & Right & LL & HH & _);
first[rewrite(Y4c _ _ _ _ _ Left);exact LL|rewrite(Y4c _ _ _ _ _ Right);exact HH].
- intros i V;unfold Ya8o;destruct(bool_decide(i=n))eqn:Eq.
+ apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+ assert(Ne:i<>n)by(intro E;apply(proj2(bool_decide_spec _))in E;congruence).
unfold Yfz;rewrite(Yg9h s t tab nodes order cap ni nl n p ret i Range BI BL BN BP(Bound i V)ltac:(congruence)ltac:(congruence)Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p))as[->|Other].
+ assert(Nonzero:=NZ p V).
assert(NR:n<>root)by(intro E;subst n;congruence).
destruct(Up n N NR)as(_ & _ & Edge);rewrite Parent in Edge.
destruct(Tree p V)as(_ & _ & Kids);destruct(Kids Int)as(l & h & Left & Right & _).
pose proof(Y4c _ _ _ _ _ Left)as Lo;pose proof(Y4c _ _ _ _ _ Right)as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int)as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(YeBo s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence)Nonzero T Read I L Sub P Left Run)off Lane)as Write.
pose proof(YkkA l h n ni off Ne Edge Lane)as Eq.
assert(At:Yfz(memory s)nodes p off=if decide(off=8)then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold Yfz at 1;rewrite Write.
destruct(decide(off=YasE l n));[exact Eq|rewrite <-At in Eq|-*;exact Eq].
+ assert(Small:off<32)by(destruct Lane;subst;lia).
assert(Nonzero:off<>0)by(destruct Lane;subst;lia).
assert(Diff:Yfz(memory s)nodes i off<>n)by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite YcJ5 by exact Diff;unfold Yfz;rewrite(YdYv s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP(Bound i V)Small Nonzero(or_intror(conj(fun E:i=ni=>FI(eq_rect i live V ni E))Other))T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X & Y)|(X & Y)];[right|left];split;apply Convert;assumption.
Qed.
End QdlC.

Module QcVg.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import Q1h QJ1 QYM QYB QcpF.
Import QdlC Q5B QVm QaCe Qaja Q80 QaAx.
Theorem Yf25 {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzb s tab ni size stride keys nodes order count cap ->Yaj s tab 56 root ->
YIN s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Ykm s nodes ni 24 d ->Ykm s nodes nl 24 bits ->w2n(YjY s nodes nl 16)<=cap ->
memaddrs s(YbJ nodes ni(n2w 8)) ->memaddrs s(YbJ nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(Ye8 order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ Yfz(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as(Ordered & Top & Bound & _);pose proof Ordered as OrderInfo.
pose proof Lay as(Range & BI & Size & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof Links as[NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits)by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:Yfz(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V & Cut & [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold Yfz,Yfa in *;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold Yfz,Yfa in *;rewrite Right in B;exact B. }
split.
- apply(YcRO s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);
try assumption. intros j J;destruct(Entries j J)as(i & Cell & V & Pos);exists i;tauto.
- split.
+ exact(Yjha s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+ assert(Cases:p=n2w 0 \/ (live p /\ tag p<>bits)).
{ destruct Par as[(Z & _)|(V & Cut & _)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap)by(destruct Cases as[->|(V & _)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J)as(i & Cell & Kind & Pos).
assert(Live:YkM live ni nl i)by(unfold YkM;tauto).
assert(Tag:Ymu tag ni nl d bits i=bits)
by(unfold Ymu;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap)by(destruct Kind as[(V & _)| ->];auto).
assert(Other:i<>ni /\ i<>p).
{ destruct Kind as[(V & It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV & PT)];split;intuition congruence. }
exists i;rewrite(YgR7 s t tab nodes order cap ni nl n p ret j Range BI BL(Bound n N)BP ltac:(lia)T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold Yfz in *;rewrite(YdYv s t tab nodes order cap ni nl n p ret i 16 Range BI BL(Bound n N)BP BoundI eq_refl ltac:(discriminate) (or_intror Other)T Read I L Sub P Run);exact Pos.
Qed.
End QcVg.

Module QdlD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.
Import Q2y.
Import QcW.
Import QU Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import QkN.
Import QwW.
Import QaU1 QiL Q1E QyN.
Import Qea QaZG QaHj.
Import QiG Qa0O.
Import QaXC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q1E QaHj Q2y QcW QfZ.
Import Parameters SourceSemantics.
Import QAb QbcW Qbea QwW Qad Qja QQ QZ.
Import Qbhu Qbhv QkN Qd0 QaI.
Import Qid.
Import Qds Qk9 QbbG QlN.
Import Qc9.
Import QbmN QbvV Q4T QYM QYB.
Import QLC Qah5 QbB6 Q2i.
Import QsR QIC QcpY Q5B QJ1 Q1h.
Import QcDs QdlA QcVg QVm.
Theorem YiXu {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdP s tab keys old order count size stride cap ->
Ydax s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(YlN s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yy ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
YjO cap stride ->YjW cap stride ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,YHM t tab nodes ord(Yr2 p idx root)(n2w size)count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof(proj1 Stage)as(_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YiXt entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> & moved & ord & (Layout & (Root & Tree & Leaf & Back & Entries) & Parent & Internal & D8 & D16) & (_ & Links & Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
exists moved,ord;change(YHM fin tab moved ord(Yr2 p idx root)(n2w size)count(2*cap)(YkM live idx nl)(Ymu tag idx nl d(n2w size*n2w 8)%w)).
apply(Yf25 pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(YjY z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.
End QdlD.

Module QcDt.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Q80 QaA2 QcDs QdlD QVm QiL.
Theorem Ygf9 {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->
YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->Yo s heap ->w2n heap<=w2n Yy ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->YjO cap stride ->YjW cap stride ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists moved ord,YHM t tab moved ord(Yr2 p ni root)(n2w size)count(2*cap)(YkM live ni next)(Ymu tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items)Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbR8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
assert(Full:Ydax pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(YcyE s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field)|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+ destruct(Items j Prior)as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold Yfz;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold Yfz,Yfa in *;change(memory pre)with(memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre)by exact(YP _ _ _ _ Call M).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
change(exists moved ord,YHM fin tab moved ord(Yr2 p ni root)(n2w size)count(2*cap)(YkM live ni next)(Ymu tag ni next d bits)).
exact(YiXu pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr
ltac:(apply Yav;[discriminate|exact T])ltac:(apply Yav;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])Next Hp2 Lim AN AO End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End QcDt.

Module Qa5h.
Import Base Classical.
Import words.
Import panSem.
Import QVm Qja QaI QaAx QgP QHy QJ1 Q1h QkU Q80.
Open Scope N_scope.




Definition YkVD {F} (s:state 64 F)tab keys nodes order root size stride pos cap live tag :=
YyW s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
YHM s tab nodes order root(n2w size)pos cap live tag.
End Qa5h.

Module QaZL.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qds QkN.
Import QbV9 QfJ QBA.
Import QbWa.
Import QcDt Qa5h QVm QiL.
Definition Yaj7 {F} (s:state 64 F)tab keys nodes order size stride cap pos next :=
fresh_layout s tab keys nodes order pos size stride cap next /\ exists root live tag,
YkVD s tab keys nodes order root size stride pos cap live tag /\ forall i,live i ->0<w2n i<w2n next.
End QaZL.

Module QbfG.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaZL Qa5h Qlm.
Definition Yjte {F}(s:state 64 F)tab cap keys nodes order pos next:=
Yaj7 s tab keys nodes order 20 24 cap pos next /\YdiC s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
End QbfG.

Module Qb8L.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import QbRG Qki QiL Q9h.
Import QKv Qja Q8E Qbfy QaJy QmG.
Import QHa QbFs QVm QaCe Qaja Q80 QaAx.
Lemma YfgR {F} (s t:state 64 F)tab nodes order root bytes count cap live tag idx value ret :
YHM s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order root bytes count cap live tag.
Proof.
intros(Index & Links & Items)Li Tag T I V Run.
split;[exact(Yhl1 s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as((Lo & NR & OR) & Cap & Len & Count & Ns & Ord & Root & (Tree & Top & Bound & _) & _).
pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ya09 _ _ _ _ _ _ Read I V Run)as(_ & Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->
Yfz(memory t)nodes i off=Yfz(memory s)nodes i off).
{ intros i off L Small Diff;unfold Yfz;rewrite Mem;[reflexivity|].
intro Eq;destruct(YagN nodes order cap i idx off 8 NR(Bound i L) (Bound idx Li)Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8)by discriminate.
assert(Sixteen:16<>8)by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+ exact NZ.
+ rewrite(Field root 0 Top eq_refl(or_introl Zero));exact RP.
+ intros i off L Int Lane;assert(Small:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Small(or_intror Int)).
destruct(Tree i L)as(_ & _ & Kids);destruct(Kids Int)as(l & h & A & B & LL & HH & _).
assert(Child:live(Yfz(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A);exact LL|rewrite(Y4c _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl(or_introl Zero));exact(Back i off L Int Lane).
+ intros i L Int;rewrite(Field i 8 L eq_refl(or_intror Int)),(Field i 16 L eq_refl(or_intror Int));exact(Dist i L Int).
+ intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl(or_introl Zero)).
destruct(Parent i L Ne)as(P & Internal & Edge);rewrite(Field _ 8 P eq_refl(or_intror Internal)),(Field _ 16 P eq_refl(or_intror Internal));auto.
- intros j Below;destruct(Items j Below)as(i & Entry & L & It & Pos).
exists i;rewrite(Field i 16 L eq_refl(or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(YMs order j cap OR ltac:(lia)),(YqO nodes idx(n2w 8)cap Fit(Bound idx Li)ltac:(reflexivity))in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8)in Eq;pose proof(Bound idx Li);lia.
Qed.
End Qb8L.

Module QbfH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.

Import Qlx Qaec Qaii QBA QfJ.
Import Qa5h QaZL Qb8L QVm.
Definition Ycob {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=
Yaj7 t tab keys nodes order size stride cap pos next \/exists ns ord,
Yaj7 t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w /\YSK t tab(2*cap).
Import Qdk.
End QbfH.

Module QbhG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qds QkN.
Import QbV9 QfJ QBA.
Import QbWa.
Import QcDt Qa5h QVm QiL.
Import Qli QaZL QbfH Qb8L Qad1 Qdk.
Theorem YkKB {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Yaj7 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(YgT5 s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YdBs s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A & B & _);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Fits:YjO cap stride /\YjW cap stride).
{ unfold YjO,YjW;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(Ygf9 s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_ & NR & _);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1 & od1 & J).
pose proof(proj1 J)as(_ & _ & _ & _ & [_ NP] & [_ OP] & _).
rewrite NPtr in NP;injection NP as <-;rewrite OPtr in OP;injection OP as <-.
exists nodes2,order2;split;[exact Layout|exists(Yr2 p ni root),(YkM live ni next),(Ymu tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import QBA Qaii.
Import QcpX Qlx QbWa QfJ.
Import QaZL QVm.

Theorem Yk4s {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Yaj7 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w /\YSK t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as(_ & KL & KR & _ & W & _);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Yawj s t Yka nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 nodes T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Yaj7 fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(YkKB u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdP(Yl u)tab keys nodes order pos size stride cap)|change(YHM(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(YlN(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YEY(Yl u)nodes bits live tag stored i leaf d side)|change(Yc6(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YSK fin tab(2*cap)).
{ apply(YeBI u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(YSK(Yl t)tab(2*cap));rewrite <-Final;exact Frame];change(Yaj7(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.

Import Qlx Qaec Qaii QBA QfJ.
Import Qa5h QaZL Qb8L QVm.

Theorem YkKA {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->YyW s tab nodes order root size pos cap live tag stored ->YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->Ycob t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ycmu pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+ exists root,live,tag;split;[|exact Before];split.
2:{ change(YHM(Yl t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(YfgR pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(YaKv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_ & LK & KN & _ & Size & _).
apply(YcEM pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index & Part & Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YblM _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yk4s pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(YSK(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(Yaj7(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem YgT1 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:
Yaj7 s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->Yoi tab heap keys nodes order cap stride key size ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ycob t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay & Head) & root & live & tag & [Routed Link] & Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in *.
pose proof Routed as((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ycob last tab heap keys nodes order size stride cap pos next).
apply(YkKA st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdP(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YaKv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(YHM(Yl st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydj(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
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
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QbhG.

Module Qa5i.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QaL QlD Qja QVm QaCe Qaja QiL QaAx Qbv3 QgP Qg1 QY QaI Qat Qak QZ QbA QaEv Qbk8 Qki Qea Qd0 Q80.
Open Scope N_scope.

Definition Ygef tab nodes order cap(a:word 64) :=
(exists off,off<64 /\ a=(tab+n2w off)%w) \/
(exists(i:word 64)off,w2n i<=cap /\ off<32 /\ a=YbJ nodes i(n2w off)) \/
(exists i,w2n i<=cap /\ a=Ye8 order i).

Theorem Yjt5 {F} (s:state 64 F)m tab nodes order root bytes current cap live tag :
YHM s tab nodes order root bytes current cap live tag ->
(forall a,Ygef tab nodes order cap a -> m a=memory s a) ->
YHM(set_memory m s)tab nodes order root bytes current cap live tag.
Proof.
intros(Table & Parents & Entries)Same.
destruct Table as(Ranges & Size & Bytes & Count & Nodes & Order & Root & Tree & Slots).
pose proof Tree as(Ord & RootLive & Bound & _).
assert(Header:forall off x,off<64 ->Yaj s tab off x ->
Yaj(set_memory m s)tab off x).
{ intros off x Fit(Dom & Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->
m(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->Yfz m nodes i off=Yfz(memory s)nodes i off).
{ intros i off L Fit;unfold Yfz;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(Ye8 order j)=memory s(Ye8 order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+ apply(Y0j s(set_memory m s)nodes nodes root(bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+ intros j J;destruct(Slots j J)as(i & Read & L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+ change(journal_parent_links m nodes root(bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
* exact NZ.
* rewrite(Field root 0 RootLive eq_refl);exact Top.
* intros i off L Int Lane.
assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(Yfz(memory s)nodes i off)).
{ destruct(Ord i L)as(_ & _ & Edges);destruct(Edges Int)as(l & h & A & B & LL & HH & _).
destruct Lane as[->| ->];[rewrite(Y4c _ _ _ _ _ A);exact LL|
rewrite(Y4c _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
* intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
* intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P & I & Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+ change(YaHN m nodes order current live tag(bytes*n2w 8)%w).
intros j J;destruct(Entries j J)as(i & Cell & L & Tag & Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End Qa5i.

Module QbWN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi QbA.
Import QayJ.
Import QayK QbkZ.
Fixpoint framed_rollback_run(passes depth:nat)(m:YCi)tab(saved:word 64) (owned:word 64->bool):bool:=
if w2n(Y8 m tab 24)<=?w2n saved then true else
match passes with O=>false |S rest=>YbDZ depth m tab(fun leaf=>
List.forallb owned(YbXC m tab leaf) && framed_rollback_run rest depth(YGM m tab leaf)tab saved owned)end.
Lemma Yhkw {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(Yih truncate_body eq_refl _ _ _ Run). Qed.
Lemma Yk5B {F}(s u finish:state 64 F)tab r:
mapped s ->Ya s(strlit "t")tab ->Yal YLK s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YRj,s)=(r,finish) ->r<>Some TimeOut ->
exists(findst z:state 64 F)leaf,locals u=locals s /\memory findst=memory s /\Ya findst(strlit "t")tab /\leaf<>n2w 0 /\
evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\
memory u=YGM(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(Yd8D truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Yfd2 YLK truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(Ye5Q entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem YiRs {F} passes depth(s t:state 64 F)tab saved owned:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(YRj,s)=(None,t) ->
forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While YLK truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
destruct(eval s YLK)as[[[v]| | ]|]eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;try solve[injection Run as <-;reflexivity];
assert(NZ:v<>n2w 0)by(intro D;subst;discriminate Take);cbn[framed_rollback_run]in Check;rewrite(YfTm _ _ _ _ T N G NZ)in Check;try discriminate Check.
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yhkw _ _ Body)|exact(Yddr _ _ Body)]. }
assert(On:Yal YLK s=true)by(unfold Yal;rewrite G;cbn[ValWord];rewrite Take,C;reflexivity).
destruct(Yk5B s u t tab None Map T On Body Loop ltac:(discriminate))as(st & z & leaf & Loc & Mem & Tb & Nonzero & Lookup & Image).
rewrite <-Mem in Check;destruct(Yehw _ _ _ _ depth _ Tb Check Lookup)as(i & E & Paid);injection E as <-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite <-Image in Next.
transitivity(memory u cell).
- apply(IH u(YP _ _ _ _ Body Map));[unfold Ya;rewrite Loc;exact T|unfold Ya;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply Ydrm;intro In;apply List.forallb_forall with(x:=cell)in Slots;congruence || exact In.
Qed.
End QbWN.

Module Qb19.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi QbA.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN Qbeb QatI Qav.
Lemma YhZd depth mem nodes bits(P Q:word 64->bool):
(forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->
check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn[check_lookup_tree]in *;destruct(bool_decide(i=n2w 0));try reflexivity;
destruct(bool_decide(Yfz mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma YiQ0 passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->
check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn[framed_rollback_run]in Good;cbn[check_rollback_run];
destruct(w2n(Y8 m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold YbDZ in *;eapply YhZd;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma Yho3 {F} g p(s t:state 64 F)value:
falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(Yih p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Theorem YiQY {F} (s t:state 64 F)tab saved passes depth owned ret k:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->
k<=YbOJ passes /\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(YgTc s t tab saved depth _ k passes M T N(YiQ0 _ _ _ _ _ _ Check)Run ltac:(discriminate)Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & _ & Tail & ->).
set(entry:=set_var(strlit "stride")v s)in *.
destruct(Ydl YRj(panLang.Return(panLang.Const(n2w 0)))entry fin ret
(fun a b w=>Yho3 YLK truncate_body a b w eq_refl)Tail)as(u & Loop & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
exact(YiRs passes depth entry u tab saved owned M(Yav s(strlit "stride")v(strlit "t")tab ltac:(discriminate)T)
(Yav s(strlit "stride")v(strlit "n")saved ltac:(discriminate)N)Check Loop).
Qed.
End Qb19.

Module QcqQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QbJe.
Theorem YkGQ {F}(s:state 64 F)tab nodes order root bytes current cap live tag:
YFk s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->
Y8(YGM(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_ & Live & Idx & Leaves) & Slots).
set(m:=memory s).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yj in *;rewrite Ord;reflexivity).
assert(C:Y8 m tab 24=current)by(unfold m,Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yj in *;rewrite Root;reflexivity).
destruct(Slots _(Ya7j current Pos))as(i & Entry & LI).
assert(New:Y8(YSl m tab root)tab 56=root).
{ transitivity(Y8 m tab 56);[|exact H];apply(Ycwd _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(Y8(YapW(YSl m tab root)tab(Y8 m tab 40)root)tab 56=n2w 0).
rewrite N;unfold YapW;rewrite New;destruct(bool_decide(root=root))eqn:E.
- exact(YiRL _ tab nodes root cap(Y8G _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End QcqQ.

Module Q4V.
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
Import QU QQ Qgn Qb3 QbWN QbkZ Qb19 QmM QbA Qak QiL Qavi QaL QVm QcqQ QaK6 QWX QaAx QayJ Q80 Qja QaEv QaX QaJ Qat QT QN QsH Qa5 Qav Qbd Qbtv QoZ QY.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_region {F} tab bytes nodes order cap(m:YxR) :=
Y8 m tab 56=n2w 0 \/
exists(s:state 64 F)root current live tag,memory s=m /\
YHM s tab nodes order root bytes current cap live tag.
End Q4V.

Module QbFW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QbWM.
Import Qal3 QcqP QcDq QcDr.
Import QVm QcqQ QaAx QaDj.
Definition Ycqh {F} tab bytes(m:YCi):Prop:=
Y8 m tab 56=n2w 0 \/ exists(s:state 64 F)nodes order root current cap live tag,
memory s=m /\ YHM s tab nodes order root bytes current cap live tag.
Lemma YiAe depth m nodes bits accept:
covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn[covered_lookup_leaves];exact I. Qed.
Theorem YjtE {F} tab bytes saved m:
@Ycqh F tab bytes m ->
exists n,rollback_pass_bound(N.to_nat(w2n(Y8 m tab 24)-w2n saved))
(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n /\
N.of_nat n<=w2n(Y8 m tab 24)-w2n saved.
Proof.
intro Initial;eapply(Ylsh _ tab saved(@Ycqh F tab bytes));[|exact Initial|lia].
intros u[Empty|(s & nodes & order & root & current & cap & live & tag & <- & Linked)]Need.
- rewrite Empty;apply YiAe.
- pose proof Linked as(T & Parents & Entries);pose proof T as(_ & _ & [_ Bytes] & [_ Count] & [_ Nodes] & _ & [_ Root] & (Order & L & _) & _).
assert(B:Y8(memory s)tab 0=bytes)by(unfold Y8,Yj in *;rewrite Bytes;reflexivity).
assert(C:Y8(memory s)tab 24=current)by(unfold Y8,Yj in *;rewrite Count;reflexivity).
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yj in *;rewrite Nodes;reflexivity).
assert(R:Y8(memory s)tab 56=root)by(unfold Y8,Yj in *;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current)by lia.
eapply(Ygvd s nodes(bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+ destruct(classical_dec(i=root))as[Eq|D].
* left;subst i;exact(YkGQ s tab nodes order root bytes current cap live tag T Tag Pos).
* right;set(after:=YGM(memory s)tab i);exists(set_memory after s),nodes,order,(Y8 after tab 56),(current-n2w 1)%w,cap,(YS1 live(Yfz(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(Yenm s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+ rewrite(Yf9N s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(Ya7j current Pos).
Qed.
End QbFW.

Module QbNo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QbWM.
Import Qal3 QcqP QcDq QcDr.
Import QVm QcqQ QaAx QaDj.
Import QbFW Qbeb Q9h Qaa QJ.
Lemma YiAE depth m tab saved:
Y8 m tab 56=n2w 0 ->
exists n,rollback_pass_bound 1 depth m tab saved=Some n /\(n<=1)%nat.
Proof.
intro Empty;cbn[rollback_pass_bound];destruct(w2n(Y8 m tab 24)<=?w2n saved);[exists O;split;[reflexivity|lia]|].
rewrite Empty;destruct depth;exists 1%nat;split;[reflexivity|lia|reflexivity|lia].
Qed.
End QbNo.

Module QAR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbtv Qa0 Qgn Q4V Qa5i QbFW QbNo QWX QbA QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YjkM(F:Type) (tab bytes nodes order:word 64) (cap:N):heap_assertion.
Proof.
refine {|cells:=Ygef tab nodes order cap;holds:=@journal_region F tab bytes nodes order cap|}.
intros m other Same[Empty|(s & root & count & live & tag & <- & T)].
- left;unfold Y8 in *;rewrite Same;[exact Empty|left;exists 56;split;[lia|reflexivity]].
- right;exists(set_memory other s),root,count,live,tag;split;[reflexivity|].
exact(Yjt5 s other tab nodes order root bytes count cap live tag T Same).
Defined.
End QAR.

Module QcqR.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.

Import Qab QbfG.
Import Qea QAR Qa5i QaL Q4V Qki QbA Qfw QaZL Qa5h.

Definition Yhao:=match YhyW with Seq _(DecCall _ _ _ _ b)=>b|_=>panLang.Skip end.
End QcqR.

Module QcVh.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ QvO Qiz.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV Qae QaF QaJ QaX Qav QaC QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qds QkN.
Import Qid.
Import QlN QsR.
Import QuM Qea Qd0.
Import QaI.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t QgP QbFq.
Import Qaar Qvx.
Import Qq8.
Lemma YjC4 {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:
YlR tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yaj s tab 48 order ->
memory s(YbJ nodes idx(n2w 0))=value -> evaluate(YbgC,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YcqZ _ _ _ _ _ _ R Ix P)as(A & B' & C & E & _).
pose proof(YeEM s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply Yb4n;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low & NR & OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(YqO nodes idx(n2w 0)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Ye8,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YcMy tab nodes cap idx(n2w 0));[destruct R as(Lo & NR & OR);unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem Yjrj {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlR tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YanJ one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YanJ u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YanJ pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(YbJ nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(YaR4 u z _ _ _ _(YBj u _ _ _(n2w 8)Bu Iu)Vu S8)as(_ & _ & Keep).
rewrite Keep by(apply Yb4n;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(YbE one u _(panLang.Const(n2w 0))_ _(YBj one _ _ _(n2w 0)B I1)eq_refl S0))). }
destruct(YbE pre endst _(Var Local(strlit "pos"))_ _(YBj pre _ _ _(n2w 16)Bp Ip)P S16)as(_ & _ & Other).
change(memory fin(YbJ nodes idx(n2w 0))=Word(n2w 0)).
eapply(YjC4 endst fin tab nodes idx bytes pos order cap ret(Word(n2w 0))Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply Yb4n;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem YfGu {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzb s tab idx size stride keys nodes order pos cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
memory t(YbJ nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Code T I V(Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YbJe two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu & Hu & _).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Yjrj u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.

Import QwX Q6L.
Theorem Yi8a {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Yfa t nodes next 0(n2w 0).
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yzb pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzb;repeat first[assumption|split|lia]. }
pose proof(YfGu pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
End QcVh.

Module QcqS.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.

Import Qvx QwX Qr4 QcVh Qb1H QVm Q80 QaCe Qaja QiL.
Lemma YgHY {F} (s t:state 64 F)tab nodes order cap idx ret :
YlR tab nodes order cap -> w2n idx<=cap -> Ya s(strlit "t")tab -> Ya s(strlit "nl")idx ->
Yfa s nodes idx 0(n2w 0) -> evaluate(Ybwx,s)=(Some(panSem.Return ret),t) ->Yfa t nodes idx 0(n2w 0).
Proof.
intros(Lo & NR & OR)Ix T I Parent Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate].
change(Yfa u nodes idx 0(n2w 0));unfold Yfa;rewrite Other;[exact Parent|].
intro Eq;apply(Yyl tab nodes cap idx(n2w 0)56);[unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma YiMO {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> Yfa t nodes idx 0(n2w 0).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
pose proof(Yi8a entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
exact(YgHY pre u tab nodes order cap idx ret(proj1 Layout)Ix(Yav s(strlit "nl") (ValWord idx) (strlit "t")tab ltac:(discriminate)T) (YaS _ _ _)Parent Tail).
Qed.
Theorem YiAU {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> Yfa t nodes idx 0(n2w 0).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
exact(YiMO st0 fin tab idx size stride keys nodes order pos cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.

Theorem YlcB {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap -> YcxW s tab keys nodes order(n2w 0) (n2w 1)size stride cap ->
Yfa s nodes(n2w 1)0(n2w 0) ->
YHM s tab nodes order(n2w 1) (n2w size) (n2w 1)cap(fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(Yg7w s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+ intros i ->;discriminate.
+ unfold Yfz,Yfa in *;rewrite Parent;reflexivity.
+ intros i off L D;contradiction.
+ intros i L D;contradiction.
+ intros i L D;contradiction.
- destruct Ready as(_ & _ & _ & _ & Entry & Back).
intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia.
rewrite <-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold Yfz,Yfa in *;rewrite Back;reflexivity]].
Qed.
End QcqS.

Module QcDu.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.

Import Qab QbfG.
Import Qea QAR Qa5i QaL Q4V Qki QbA Qfw QaZL Qa5h.

Import Qb1H QcqR QcqS Qb1I Qb8b.
Definition Yhb1:=match Yhao with Seq _(Seq(While _ p)_)=>p|_=>panLang.Skip end.
Definition Yxy:=match Yhb1 with Seq(Call _ _[_;k;_])_=>k|_=>Const(n2w 0)end.
Definition storage_set:=Call(Some(None,None))(strlit "htab_set")[loc "ak";Yxy;Const(n2w 1)].



Definition Ylnr {F}(s:state 64 F)tab cap keys nodes order pos next:=
Yaj7 s tab keys nodes order 52 56 cap pos next /\YdiC s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition storage_layout {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Ylnr s tab cap keys nodes order pos next.

Local Opaque Yxy.
End QcDu.

Module QcDv.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS.
Import Q5a QiE Qlm.

Import Qab QbfG.
Import Qea QAR Qa5i QaL Q4V Qki QbA Qfw QaZL Qa5h.

Import Qa0 QcqR QcDu Qg1.
Definition storage_table_state {F}(s:state 64 F)tab:=
(exists keys nodes order,fresh_layout s tab keys nodes order(n2w 0)52 56 16(n2w 1) /\Yd5 s tab /\YdiC s keys nodes order 16) \/storage_layout s tab.
End QcDv.

Module QbtE.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS.
Import Q5a QiE Qlm.

Import Qab QbfG.
Import Qea QAR Qa5i QaL Q4V Qki QbA Qfw QaZL Qa5h.

Import QcqR QcDu Qg1.
Import QcDv.
Definition storage_guard:=Cmp Less(Var Local YLQ)(loc "nkeys"):exp 64.
Definition storage_loop:=While storage_guard Yhb1.
Definition YhzD:=match Yhao with Seq _(Seq _ b)=>b|_=>panLang.Skip end.
End QbtE.

Module QdlE.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.

Import Qab QbfG.
Import Qea QAR Qa5i QaL Q4V Qki QbA Qfw QaZL Qa5h.

Import QbtE QcqR QcDv QcDu QacU QNI.
Definition YlVr(hp:word 64) (old:YxR):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n a+8<=w2n hp;holds:=fun m=>forall a,w2n a+8<=w2n hp ->m a=old a|}.
intros m other Same Old a Low;exact(eq_trans(Same a Low)(Old a Low)).
Defined.
End QdlE.

Module QBP.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz Qa0.
Import QbA QdlE Qds QcDv.
Definition Yisj {F}(s:state 64 F) (aa ak hp:word 64):=
exists ks ns ord cap pos next sn so sc,
Yjte s aa cap ks ns ord pos next /\w2n ord+(cap+1)*8<=w2n ak /\
YlR ak sn so sc /\w2n so+(sc+1)*8<=w2n hp /\holds(YjkM F ak(n2w 52)sn so sc)(memory s).
End QBP.

Module QiP.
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

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Import Qb1 QgB Qdd QbF.
Import QXk QbP Qat QaC.
Import QawI QacA.
Import QcK Qad QcVe QcVf QcDp QAX Qah QbA QBP.
Definition YagP(name:funname):=existsb(fun f=>bool_decide(name=f))
[strlit "compute_jumpdests";strlit "frame_mem_alloc";strlit "frame_mem_mark";strlit "frame_new";strlit "frame_open";
strlit "htab_count";strlit "htab_new_scratch";strlit "lst_new_scratch";strlit "memzero";strlit "scratch_alloc";strlit "scratch_mark";strlit "trap_with"].
Example opening_heap_table:List.forallb(entry_ok(strlit "heap_ptr")YagP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_heap_check:keeps_key(strlit "heap_ptr")YagP(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YTy {F}(s t:state 64 F)parent kind msg hp fp sp ret:
mapped s ->Ybd s ->YaL s hp fp sp ->YbK hp fp sp ->
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
w2n(Y8(memory s)msg 120)+63<dimword 64 ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->YpE s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
Yo t hp /\(forall a,w2n a<scratchStart ->memory t a=memory s a) /\
exists child,ret=ValWord child /\scratchStart<=w2n child /\YdJ child.
Proof.
intros Map Empty Ptr Order Sep Room Fit Ev Cont K Msg E.
assert(Arenas:Y7 s)by(exists hp,fp,sp;auto).
pose proof(Yao _ _ opening_heap_table(Yh guestFn_frame_open,s) (proj1 Map)opening_heap_check _ t E)as Heap.
destruct Ptr as(Hp & Fp & Sp);destruct Order as(_ & Limit & InitialFloor & Ord & _).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Heap;exact Hp).
assert(Post:(forall a,w2n a<scratchStart ->memory t a=memory s a) /\exists child,ret=ValWord child /\scratchStart<=w2n child /\YdJ child).
{
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YeuI entry u msg val Map eq_refl New)as(child & -> & Arena & Cells & Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Av:Y7 v)by exact(YcQ7 entry u _ Map Arenas New Logic.I).
destruct(Ydwq v z child parent kind msg ret Cv Av Arena(Yai4 _ _ _ _(Cont:YpE entry)New))
as(ptr & Cur & Floor);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
destruct(Yejm v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New))as(ptr2 & Cur2 & Gap & Written);try exact Ch;try exact Tail;try solve[unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity].
rewrite Cur in Cur2;injection Cur2 as <-.
split;[|exists child;split;[exact Result|split;[lia|exact Cells]]].
intros a Below;change(memory z a=memory s a);rewrite Written by(left;lia);change(memory u a=memory entry a).
exact(Yf0m entry u msg fp sp(Y8(memory s)msg 120)(Y8(memory s)msg 40)(Y8(memory s)msg 48) (ValWord child)Map Arenas Empty eq_refl Fp Sp Ord Sep Room
(Ybo s msg 120)
Fit(Ybo s msg 40)
(Ybo s msg 48)New a Below).
}
exact(conj Ht Post).
Qed.
End QiP.

Module QmN.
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
Import Qfc QbA QiP QcK.
Definition Yg4 {F}(s:state 64 F)msg te:=w2n msg+176<=scratchStart /\w2n te+200<=w2n msg /\
Yj s msg 8=panSem.Word te /\Yj s te 152=panSem.Word(n2w 0).
Theorem Y3W input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg,Ya x(strlit "msg")msg ->w2n msg+176<=scratchStart ->
Yj t child 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg Mx Sized.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
set(en:=set_locals ls(dec_clock x))in *.
assert(Visit:reached QG.entry_call start YfI en).
{ eapply reached_child;[exact Site|unfold YnZ;apply bound_run with(rt:=rt);exact Enter]. }
assert(Me:=path_mapped _ _ _ _ M Visit).
pose proof(YX9 en t _ Run)as Strict.
pose proof(Y3X start en(lower+1)M B U P Visit ltac:(lia))as Arena.
assert(Binds:Ya en(strlit "kind")(n2w 0) /\exists msg,Ya x(strlit "msg")msg /\Ya en(strlit "msg")msg).
{ destruct Enter as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Site),Y8j in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(Ye4 v(eq_sym Shape))as[other ->].
unfold en,Ya;cbn[set_locals locals];split;[vm_compute;reflexivity|exists other;split;[exact V|vm_compute;reflexivity]]. }
destruct Binds as(Kind & m & Arg & Msg);unfold Ya in Arg,Mx;rewrite Mx in Arg;injection Arg as <-.
destruct(Arena)as(hp & fp & sp & (Hp & Fp & Sp) & Lo & Hi & Floor & Order & Top & Ah & Af & As_).
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "evm_empty")D Visit ltac:(cbn;auto))as Empty.
pose proof(YeD input ctxt s0 k QG.entry_call YfI en(strlit "cur_cont")D Visit ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI en(strlit "ev")D Visit ltac:(cbn;auto))as(parent & Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybo en msg 120)as L.
pose proof(YFz en t parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Fit.
destruct(YRU en t parent(n2w 0)msg fp sp len _ _ _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Fit(Ybo en msg 40)(Ybo en msg 48)Run)as(ch & _ & Ret & _ & _ & Field & _).
injection Ret as <-.
destruct(YTy en t parent(n2w 0)msg hp fp sp _ Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Fit Ev Cur Kind Msg Run)as(_ & Keep & _).
exact(conj Field Keep).
Qed.
Theorem YctL input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->Yg4 x msg te ->
Yj t child 112=panSem.Word msg /\Yg4 t msg te /\(forall a,w2n a<scratchStart ->memory t a=memory x a).
Proof.
intros D start U P Site Enter Run Time msg te Named(Sized & OrderEnv & Link & Zero).
destruct(Y3W input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg Named Sized)as(Field & Keep).
split;[exact Field|split;[|exact Keep]].
split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Link|rewrite Yq by(pose proof(w2n_lt msg);unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia].
Qed.
Theorem YdIG input ctxt s0 k x ls rt t child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YnZ x ->
QJ.entry_call x(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls rt ->
evaluate(YfI,set_locals ls(dec_clock x))=(Some(panSem.Return(ValWord child)),t) ->
lower<=clock t ->forall msg te,Ya x(strlit "msg")msg ->Yg4 x msg te ->
Yj t child 112=panSem.Word msg /\Yg4 t msg te.
Proof.
intros D start U P Site Enter Run Time msg te Mx Empty.
destruct(YctL input ctxt s0 k x ls rt t child lower D U P Site Enter Run Time msg te Mx Empty)as(Field & Env & _);auto.
Qed.
End QmN.

Module QOk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Definition empty_root {F}(s:state 64 F)child:=exists msg te,Yj s child 112=panSem.Word msg /\Yg4 s msg te.
Lemma Yb67 {F}(s b:state 64 F)msg:
caller_path(Yoz(strlit "frame_open"))YnZ b Ycl s ->Ya s(strlit "msg")msg ->
Ya b(strlit "msg")msg /\memory b=memory s.
Proof.
intros Path Msg;pose proof(Y7p _ _ _ _ _ Path)as Steps.
change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]
(Seq YaUL YaHC)s YnZ b)in Steps.
destruct Steps as(x & u & [= <-] & Guard & x1 & v & [= <-] & Skip & x2 & w & [= <-] & Parent & x3 & z & [= <-] & Cont & _ & <-).
inversion Guard;subst;match goal with E:evaluate(YaUL,_)=(None,_) |- _=>apply YcN7 in E;subst end.
unfold YaHC in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Yb5T in Parent;inversion Parent;subst;unfold Yb5U in Cont;inversion Cont;subst.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg|reflexivity].
Qed.
End QOk.

Module QLi.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Import Qad Qanv Qapz Qwl QbK Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Theorem Y6O input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists te,sourceBase<=w2n te /\w2n te+200<=w2n msg /\w2n msg+176<=scratchStart /\
Yj last msg 8=panSem.Word te /\Yj last te 152=panSem.Word(n2w 0).
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(Yc3T start last C Site)as(sys & mid & ex & ef & ptr & ev & mark & after & Root & Route & _ & _ & _ & Target & _).
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YN _ _ C _ _ Root)Route);exact Target. }
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(Yd3 _ _ _ _ _ Steps)as Reach.
pose proof(YaH _ _ _ _ Reach)as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yre _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
destruct(Yejg input ctxt s0 k en ptr D At T)as(te & Te & Low & Top & Al & Zero & Next & Gap).
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;
destruct(Ya6y st _ _(proj1 Map)B)as(base & Old & Ret & Keep);
change(Yo en base)in Old;unfold Yo in Old,Next;rewrite Next in Old;injection Old as <-;
destruct(YbcR st _ _(proj1 Map)Arena B)as(m & Eqm & Region);rewrite Ret in Eqm;injection Eqm as <-;subst end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")(Yaa te(n2w 200)))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(m:=Yaa te(n2w 200))in *.
assert(Tb:Ya entry(strlit "te")te)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te).
assert(Range:w2n m+176<=scratchStart)by(destruct Region as(hp & fp & sp & Ptr & Order' & Bound);destruct Order' as(_ & Hi & _);change(w2n hp<=scratchStart)in Hi;lia).
assert(Room:w2n m+176<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n m+176<=2952790016)in Range;lia).
set(slot:=(te+n2w 152)%w).
assert(A:w2n slot=w2n te+152)by(unfold slot;rewrite Yq by lia;reflexivity).
assert(Z:memory entry slot=panSem.Word(n2w 0)).
{ unfold entry;cbn[set_var set_locals memory];rewrite Keep by lia;exact Zero. }
assert(Fact:YbYx te slot(panSem.Word(n2w 0))false entry m).
{ split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|split;[discriminate|split;[lia|exact Z]]]]]]. }
destruct(Yjg3 te slot(panSem.Word(n2w 0))entry last m Fact Rest)as(_ & Ml & _ & _ & Field & _ & Clean).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as <-;exists te;auto 6.
Qed.
End QLi.

Module Qyc.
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
Import QJh Q6n.
Import QpM Qiy QaE.
Import QPi QdB QaNg.
Definition YbdM(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "set_delegation")|_=>false end.
Definition YbT2:=Cmp NotEqual(YkL(strlit "te")152)(Const(n2w 0)).
Definition Yebo:=match depth_authorizations with If _ yes _=>yes|_=>Skip end.
Example authorization_shape:depth_authorizations=If YbT2 Yebo Skip.
Proof. reflexivity. Qed.
Example nested_delegation_excluded:forallb(YaE YbdM Y3T)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhsQ {F}(s:state 64 F)te w:
Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->
eval s YbT2=Some(ValWord w) ->w=n2w 0.
Proof.
intros Te V Test;unfold YbT2 in Test;cbn[eval]in Test.
destruct(eval s(YkL(strlit "te")152))as[[[val]| |]|]eqn:R;try discriminate Test.
destruct(YJV s _ _ val R)as(p & P & Read);unfold Ya in P,Te;rewrite Te in P;injection P as <-.
rewrite V in Read;injection Read as <-;now injection Test.
Qed.
Lemma YlTU {F}(s t:state 64 F)te site:
code s=Yi ->Ya s(strlit "te")te ->Yj s te 152=panSem.Word(n2w 0) ->
reached depth_authorizations s site t ->YbdM site=false.
Proof.
intros C Te V R;rewrite authorization_shape in R;destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[reflexivity|].
inversion Edge;subst;match goal with H:eval _ YbT2=Some(ValWord ?w) |- _=>rewrite(YhsQ _ te w Te V H)in Tail end.
exact(YaT _ _ nested_delegation_excluded Skip _ site t C eq_refl Tail).
Qed.
Definition Ycln:=match YbTx with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example depth_environment_shape:YbTx=Dec(strlit "te")One(YkL(strlit "msg")8)
(Seq depth_authorizations Ycln).
Proof. reflexivity. Qed.
Example dispatch_suffix_excludes:excludes_site YbdM Y3T Ycln=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YafO {F}(en t:state 64 F)ev msg te site:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaX en site t ->YbdM site=false.
Proof.
intros C Ev De Msg Te Zero R;rewrite depth_message_origin in R.
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[reflexivity|];inversion Edge;subst.
- exact(YaT _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail).
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[reflexivity|];unfold YbdS in E;inversion E;subst.
match goal with H:eval en _=Some _ |- _=>rewrite(YeC en ev 112 msg Ev De Msg)in H;injection H as <- end.
rewrite depth_environment_shape in Path.
set(ms:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(Bind:Ya ms(strlit "msg")msg)by(unfold ms,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Read:forall v,eval ms(YkL(strlit "msg")8)=Some v ->v=ValWord te).
{ intros v H;unfold YkL in H;cbn[eval]in H;rewrite(Ybc ms _ _(n2w 8)Bind)in H;cbn[ValWord mem_load mem_load_f is_wf_shape]in H.
destruct(classical_dec _)in H;[change(memory ms(msg+n2w 8)%w)with(Yj en msg 8)in H;rewrite Te in H;now injection H|discriminate H]. }
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[reflexivity|];inversion Step;subst.
match goal with H:eval ms _=Some _ |- _=>pose proof(Read _ H)as -> end.
destruct(Ya5 _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[reflexivity|];inversion Step';subst.
+ refine(YlTU(set_var(strlit "te")(ValWord te)ms)t te site C _ Zero Rest);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ refine(YaT _ _ nested_delegation_excluded _ _ _ _ _ dispatch_suffix_excludes Rest).
match goal with E:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)end.
Qed.
End Qyc.

Module QZ0.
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
Theorem Ylt2 input ctxt s0 k before out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YctM start lower ->
reached QG.entry_call start YeX before ->Ya before(strlit "out")out ->lower<=clock before ->
Yatl before out.
Proof.
intros D start U P Process Parent Out Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(YltD start before out C Parent Out)as(call & en & ret & msg & Site & Msg & Enter & In & Run & Frame & Mem & T & Strict).
pose proof(evaluate_clock _ _ _ _ Run)as EndTime.
destruct(YJC start call msg(lower+1)M B Site U P ltac:(lia)Msg)as(ptr & Low & Region & Value).
assert(R:Yra en msg /\ Yj en msg 24=panSem.Word ptr).
{ change(Yra(Yl en)msg /\Yj(Yl en)msg 24=panSem.Word ptr);rewrite Frame;auto. }
destruct R as(R & V).
assert(Packet:Yatl ret out).
{ refine(YjVU en ret msg ptr out(YN _ _ C _ _ Enter)In R V Low Run _).
intros x mid frame At Call Cut;pose proof(Yn _ _ _ _ _ _ Enter At)as Root.
destruct(YbmS start x mid Ycl frame lower M B U P(or_introl eq_refl)Root Call ltac:(lia))as(Floor & Fit & _).
destruct(Ygue input ctxt s0 k lower D U P Process x mid frame Root Call ltac:(lia))as(sp & fp & X & Y & Bound & Al & Ord).
split;[exact Floor|split;[change(w2n frame+280<=18446744073709551616);change(w2n frame+280<=2965299200)in Fit;lia|]].
exists sp,fp;auto. }
destruct Packet as(sp & fp & H & Ord);exists sp,fp;rewrite Mem;auto.
Qed.
End QZ0.

Module Q4i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfc Qit Qre QdE Qac QY QaL QN QT QJ Qaf Qfo QmM QayK Qbtp Qag QdH QhJ QayJ Qa2 QU Qam.
Open Scope N_scope.


Definition YbOo:=Yh guestFn_state_restore.






Local Opaque evaluate Yi YbOo.
End Q4i.

Module Qsi.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi9 Qdb Qhj Qe7.
Local Opaque YdI evaluate guestAst Yi.
Import QtI.
Lemma YOo {F}(s t:state 64 F)q hp fp sp:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->follows_route YqV Yjo s q t ->
let next:=Yaa hp(n2w 96)in YaL t next fp sp /\YbK next fp sp /\w2n hp+96<=w2n next /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C P O H next;unfold next;rewrite YbOS in H.
destruct H as(p & a & [= <-] & Skip & b & v & [= <-] & Alloc & c & z & [= <-] & Clear & f & last & [= <-] & Decl & Q & T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
unfold Ybu7 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);injection Args as <-;
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs & A & L & _);injection A as <-;rewrite C in L;
destruct(YAB _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> & Room & New & Order & Mem)end.
change(w2n hp+96<=w2n(Yaa hp(n2w 96)))in Room.
unfold Ybnk in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(Ya6S,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YNX st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yaa hp(n2w 96)));lia)E)as(Loc & Glob & Clean)end.
unfold YbrO in Decl;inversion Decl;subst;split;[unfold YaL;cbn[set_var set_locals globals];rewrite Glob;exact New|split;[exact Order|split;[exact Room|]]].
intros cell Below;cbn[set_var set_locals memory];rewrite Clean.
+ cbn[set_var set_locals memory];rewrite Mem;reflexivity.
+ left;lia.
Qed.
End Qsi.

Module QUP.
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
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import QaN Qq2 QzS Qpr Qpo QpX Qir Qbz Qvm Qai QbG QvR Qaa Qab QbH.
Import Qad Qanv Qapz Qwl QbK Qau Qaj.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QcCq QcTP QfA QcCr.
Import Q4U QdS.
Section Flag.
Context {F:Type}(entry:state 64 F)(msg:word 64).
Context(slot:N)(slot_range:56<=slot<=80).
Definition YlHH(early:bool)(s:state 64 F):=mapped s /\Ya s(strlit "m")msg /\Yra s msg /\
Yj s msg slot=Yj entry msg slot /\(early=true ->locals s=locals entry /\globals s=globals entry).
Definition Ycdt early ds p:=forall s last,YlHH early s ->follows_route ds p s Yg0 last ->Yj last msg slot=Yj entry msg slot.
Lemma value_store early off e ds b:
(early=true /\ off+8<=slot /\List.In e Yccq \/slot<off<176) ->
Store(increment(strlit "m")(n2w off))e<>b ->scalar_inputs entry ->
Ycdt early ds b ->Ycdt early(seq_second::ds)(Seq(Store(increment(strlit "m")(n2w off))e)b).
Proof.
intros Bound Dist Width More s last(Map & M & Region & Old & Eq) (q & u & [= <-] & Edge & Tail).
inversion Edge;subst;[congruence|].
match goal with W:evaluate(Store _ _,s)=(None,u) |- _=>pose proof(Ybi _ _ _ _ W)as(L & G);rename W into Run end.
apply(More u last);[|exact Tail];split;[eapply YP;eassumption|split;[unfold Ya;now rewrite L|split;[eapply Yad4;eassumption|split]]].
- destruct Region as(hp & fp & sp & Ptr & Ord & End);pose proof(w2n_lt hp)as Top;rewrite <-Old;unfold Yj.
destruct Bound as[(-> & Small & Member)|Large].
+ destruct(Eq eq_refl)as(Le & Ge).
destruct(YKr _ _ s u None _ 8(Ybc s _ msg(n2w off)M)
ltac:(rewrite Yq by lia;lia)ltac:(intros v E;pose proof(Width s Le Ge e Member v E);lia)Run)as(_ & Keep).
apply Keep;right;rewrite !Yq by lia;lia.
+ apply(Ysh s u _ _(msg+n2w off)%w(w2n msg+off)Map(Ybc _ _ _ _ M)ltac:(rewrite Yq by lia;lia)Run);rewrite Yq by lia;lia.
- intro Paid;rewrite L,G;exact(Eq Paid).
Qed.
Lemma YlH0 early key args b ds:key<>strlit "m" ->b<>Yh guestFn_htab_new ->
Ycdt false ds b ->Ycdt early(binding_tail::ds)(DecCall key One(strlit "htab_new")args b).
Proof.
intros Ne Dist More s last(Map & M & (hp & fp & sp & Ptr & Ord & End) & Old & Eq) (q & u & [= <-] & Edge & Tail).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);exfalso;apply Dist;exact(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)end.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(proj1(YbKx _ _ _ _ _ _ _(msg+n2w slot)%w L Map B))as Frame;
pose proof(YP _ _ _ _ B Map)as Mt end.
destruct(Frame _ _ _ Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Clean).
eapply More;[|exact Tail];split;[exact Mt|split].
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact M].
+ split;[exists next,fp,sp;split;[exact P|split;[exact O|lia]]|split;[unfold Yj;cbn[set_var set_locals memory];rewrite Clean;exact Old|discriminate]].
Qed.
Lemma YlHY early ds b:Skip<>b ->Ycdt early ds b ->Ycdt early(seq_second::ds)(Seq Skip b).
Proof.
intros Dist More s last H(q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end;eapply More;eassumption.
Qed.
Theorem Yh8f:scalar_inputs entry ->Ycdt true system_field_steps system_fields.
Proof.
intro Width;repeat first[apply value_store;[first[right;split;lia|left;split;[reflexivity|split;[lia|cbn[Yccq List.In];tauto]]]|discriminate|exact Width|]|
apply YlH0;[discriminate|discriminate|]|apply YlHY;[discriminate|]].
intros s last(_ & _ & _ & Old & _) (_ & <-);exact Old.
Qed.
End Flag.

Theorem YluQ {F}(entry last:state 64 F)slot(slot_range:56<=slot<=80)msg te target data len be sender c n:
mapped entry ->Ya entry(strlit "m")msg ->Yra entry msg ->
Ya entry(strlit "te")te ->Ya entry(strlit "target")target ->
Ya entry(strlit "data")data ->Ya entry(strlit "data_n")len ->
FLOOKUP(globals entry)(strlit "be")=Some(ValWord be) ->
FLOOKUP(globals entry)(strlit "vm_system_address")=Some(ValWord sender) ->
FLOOKUP(locals entry)(strlit "code")=Some(panSem.RStruct[ValWord c;ValWord n]) ->
follows_route system_field_steps system_fields entry Yg0 last ->
Yj last msg slot=Yj entry msg slot.
Proof.
intros Map M Region T Target Data Len Be Sender Code Route.
refine(Yh8f entry msg slot slot_range _ entry last _ _);[|split;[exact Map|split;[exact M|split;[exact Region|split;[reflexivity|auto]]]]|exact Route].
intros s L G e Member v V;unfold Ya in *;cbn[Yccq List.In]in Member.
repeat destruct Member as[<-|Member];try contradiction;
cbn[eval extra.OPT_MMAP]in V;rewrite ?L,?G,?T,?Target,?Data,?Len,?Be,?Sender,?Code in V;
injection V as <-;reflexivity.
Qed.
Lemma YiSJ {F}(s t:state 64 F)ret j:j<22 ->code s=Yi ->Y7 s ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\Yra t m /\Yj t m(8*j)=panSem.Word(n2w 0).
Proof.
intros Small C Arena Run;destruct(YbcR s t ret C Arena Run)as(m & -> & R).
destruct(Ya6y s t _ C Run)as(p & Hp & V & _);injection V as <-.
destruct Arena as(hp & fp & sp & (H & _) & Ord);unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
assert(Fit:w2n hp+176<=dimword 64)by(destruct R as(h & f & a & _ & _ & Bound);pose proof(w2n_lt h);lia).
destruct(Yf1F s t hp _ C H ltac:(unfold YbK in Ord;tauto)Fit Run)as(_ & Zero).
exists hp;split;[reflexivity|split;[exact R|exact(Zero j Small)]].
Qed.
Theorem YktP input ctxt s0 k last msg lower j:7<=j<=10 ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yg0 last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->Yj last msg(8*j)=panSem.Word(n2w 0).
Proof.
intros Small D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(Ye9 _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Steps))as Order.
pose proof(YQQ start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
destruct(YgLr _ _ C At)as(ptr & d & n & c & len & T & Data & Len & Code).
destruct(Yejg input ctxt s0 k en ptr D At T)as(te & Te & _).
rewrite(proj1 Yapt),(proj2 Yapt)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Ru:reached QG.entry_call start Qq2.system_fields u)by(eapply reached_child;[exact At|exact New]).
assert(Glob:forall key,Yhq s0 key ->Yhq u key).
{ intros key H;apply(Yqg _ _ _ _ _ Ru);exact H. }
assert(Be:Yhq u(strlit "be"))by(apply Glob;eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
assert(Send:Yhq u(strlit "vm_system_address"))by(apply Glob;eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
destruct Be as(be & Be);destruct Send as(sender & Send).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YP _ _ _ _ B Map)as Mu;destruct(YiSJ st _ _ j ltac:(lia) (proj1 Map)Arena B)as(m & -> & Region & Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(Yre _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as <-.
rewrite(YluQ entry last(8*j)ltac:(lia)m te ptr d n be sender c len Mu W Region);try exact Rest;try exact Be;try exact Send;try exact Zero;
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End QUP.

Module QUX.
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
Import QUP Qapm Qdy.
Definition Ydb3 {F}(s:state 64 F)msg :=
(exists ptr,sourceBase<=w2n ptr /\Yj s msg 24=panSem.Word ptr /\Yj s msg 32=panSem.Word ptr) /\
forall j,7<=j<=10 ->Yj s msg(8*j)=panSem.Word(n2w 0).
End QUX.

Module QFs.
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
Import QJh Q6n.
Import QpM Qiy QaE.
Import QPi QdB QaNg.
Import Qyc.
Lemma Yiz5 {F}(en s t:state 64 F)ev msg te:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaX en depth_authorizations s ->evaluate(depth_authorizations,s)=(None,t) ->t=s.
Proof.
intros C Ev Dom Msg Env Zero At Run;rewrite authorization_shape in At,Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbT2)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run YbT2 Yebo Skip s w V)as Step.
destruct(negb(bool_decide(w=n2w 0)))eqn:Branch.
- assert(R:reached YaX en Yebo s)by(eapply reached_child;[exact At|exact Step]).
set(site:=Call(Some(None,None))(strlit "set_delegation")[]:prog 64).
assert(Here:reached YaX en site s)by(eapply reached_child;[exact R|apply seq_left_run]).
pose proof(YafO en s ev msg te site C Ev Dom Msg Env Zero Here)as Bad;discriminate Bad.
- rewrite evaluate_eqn in Run;injection Run as <-;reflexivity.
Qed.

Import Qac.
Section Paths.
Context {F:Type}(en:state 64 F).
Definition YbMq p:=forall s t,reached YaX en p s ->
evaluate(p,s)=(None,t) ->Yl t=Yl s.
Fixpoint frame_path(p:prog 64):Prop:=
if excludes_site YaAR Y3T p then True else match p with
|Dec _ _ _ b=>frame_path b
|Seq a b=>frame_path a /\frame_path b /\
(excludes_site YaAR Y3T b=false ->YbMq a)
|Call(Some(None,None))f _=>Y3T f=true
|_=>False end.
Local Opaque Yi evaluate.
Lemma YiQe p:frame_path p ->forall s site t,code s=Yi ->
reached YaX en p s ->reached p s site t ->YaAR site=true ->Yl t=Yl s.
Proof.
induction p;intros Check st site fin C At R Mark;
cbn[frame_path]in Check;
match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;
try solve[pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ C Safe R);congruence];
try contradiction;
destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(x & u & E & Tail)];try reflexivity;
pose proof(Ye5 _ _ _ _ C E)as Cu;pose proof(reached_child _ _ _ _ _ _ At E)as Next.
- inversion E;subst;exact(IHp Check _ _ _ Cu Next Tail Mark).
- destruct Check as(L & Right & Fr);inversion E;subst.
+ eapply IHp1;eassumption.
+ rewrite(IHp2 Right _ _ _ Cu Next Tail Mark);eapply Fr;[|eapply reached_child;[exact At|apply seq_left_run]|eassumption].
match goal with |- ?test=false=>destruct test eqn:Q end;[|reflexivity].
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Q Tail);congruence.
- destruct o as[[dst handler]|];try contradiction;destruct dst,handler;try contradiction.
inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ inside_depth_excludes_dispatch _ _ _ _ _ _ C H Check)as Off end.
pose proof(YaT _ _ inside_depth_excludes_dispatch _ _ _ _ Cu Off Tail);congruence.
Qed.
Lemma YiQi:YbMq Skip.
Proof. intros s t _ Run;rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. Qed.
Lemma Yjg7:YbMq depth_authorizations ->frame_path YaX.
Proof.
intro Auth;change(True /\ (True /\ (True /\ ((Y3T(strlit "prepare_dispatch")=true) /\ True /\ (true=false ->YbMq(Call(Some(None,None)) (strlit "prepare_dispatch") []))) /\ (false=false ->YbMq Skip)) /\ (false=false ->YbMq depth_authorizations)) /\ (false=false ->YbMq Skip)).
repeat split;intros;try discriminate;try exact Auth;apply YiQi.
Qed.
End Paths.
Theorem YiAo {F}(en st:state 64 F)ev msg te site args:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaX en site st ->YJ site(strlit "prepare_dispatch")args ->
Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At Here.
assert(Mark:YaAR site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(Auth:YbMq en depth_authorizations).
{ intros s t P E;rewrite(Yiz5 en s t ev msg te C Ev Dom Msg Env Zero P E);reflexivity. }
exact(YiQe en YaX(Yjg7 en Auth)en site st C(reached_root _ _)At Mark).
Qed.
Import Qch QaU QaK5.
Definition YcOC(p:prog 64):=match p with
|Dec k One _(Seq(If _(DecCall _ _ f _ _)_)_)=>bool_decide(k=strlit "msg") &&bool_decide(f=strlit "get_pre_state_account")
|_=>false end.
Definition YcOH(f:funname):=bool_decide(f=strlit "prepare_dispatch").
Example dispatch_call_origin:YAm YcOC Yl2 YcOH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example dispatch_body_marked:YcOC YaF=true.
Proof. reflexivity. Qed.
Theorem Yeqp {F}(en st:state 64 F)ev msg te:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->
Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word(n2w 0) ->
reached YaX en YaF st ->Yl st=Yl en.
Proof.
intros C Ev Dom Msg Env Zero At;destruct dispatch_call_origin as(D & Parents).
destruct(Ygb _ _ _ D Parents YaX en st YaF C eq_refl eq_refl At dispatch_body_marked)
as(site & s & R & _ & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold YcOH in Name;apply bool_decide_spec in Name;subst f.
exact(YiAo en s ev msg te site args C Ev Dom Msg Env Zero R Here).
Qed.
End QFs.

Module Qaau.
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
Definition YbFS:exp 64:=panLang.Load(Comb[One;One;One;One])(increment(strlit "msg")(n2w 56)).


Lemma Yhfn {F}(s:state 64 F)msg w:
Ya s(strlit "msg")msg ->Ydb3 s msg ->eval s YKa=Some(ValWord w) ->w=n2w 0.
Proof.
intros Msg((ptr & Low & Cell & Recipient) & _)G.
change(eval s(Cmp Equal YX3(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as <-;rewrite Cell in Read;injection Read as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Lemma Yltm {F}(s:state 64 F)msg v:
Ya s(strlit "msg")msg ->Ydb3 s msg ->eval s YbFS=Some v ->v=zero256.
Proof.
intros Msg(_ & Values)Read;unfold YbFS in Read;cbn[eval]in Read;rewrite(Ybc _ _ _ _ Msg)in Read.
change(mem_load(Comb[One;One;One;One])(msg+n2w 56)%w(memaddrs s)(memory s)(structs s)=Some v)in Read.
cbn[mem_load mem_load_f]in Read.
change(byte.bytes_in_word*n2w(size_of_sh_with_ctxt(structs s)One))%w with(n2w 8:word 64)in Read.
repeat rewrite <-WORD_ADD_ASSOC in Read;repeat rewrite word_add_n2w in Read.
change(56+8)with 64 in Read;change(56+(8+8))with 72 in Read;change(56+(8+(8+8)))with 80 in Read.
repeat match type of Read with context[classical_dec ?R]=>destruct(classical_dec R);try discriminate Read end.
pose proof(Values 7 ltac:(lia))as A;pose proof(Values 8 ltac:(lia))as B;pose proof(Values 9 ltac:(lia))as C;pose proof(Values 10 ltac:(lia))as D.
unfold Yj in A,B,C,D;change(8*7)with 56 in A;change(8*8)with 64 in B;change(8*9)with 72 in C;change(8*10)with 80 in D.
rewrite A,B,C,D in Read;now injection Read as <-.
Qed.
Theorem Yltn {F}(s t:state 64 F)msg pc ls sh vs ret:
code s=Yi ->Ya s(strlit "msg")msg ->Ydb3 s msg ->
extra.OPT_MMAP(eval s)[YbFS]=Some vs ->lookup_code Yi(strlit "u256_is_zero")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 1).
Proof.
intros C M V A L Run;cbn[extra.OPT_MMAP]in A;destruct(eval s YbFS)as[x|]eqn:E;try discriminate A.
rewrite(Yltm s msg x M V E)in A;injection A as <-;exact(Ygdk pc ls sh(dec_clock s)t ret C L Run).
Qed.
End Qaau.

Module QMt.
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
Definition YFX := match YaNC with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq _ r)))=>r|_=>Skip end.
Definition Ybjt:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition Yacs:=match YaNC with Seq(If _ a _)_=>a|_=>Skip end.
Definition Ybt5:=match YaNC with Seq _(Dec _ _ _(DecCall _ _ _ _(Seq(If _ a _)_)))=>a|_=>Skip end.
Definition YbgP:exp 64:=Cmp Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Example recipient_prefix:YaNC=Seq(If YKa Yacs Skip)
(Dec(strlit "recipient")One Ybjt(DecCall(strlit "vz")One(strlit "u256_is_zero")[YbFS]
(Seq(If YbgP Ybt5 Skip)YFX))).
Proof. reflexivity. Qed.
Local Opaque YFX Ybt5 Yacs YKa YaNC.
Local Lemma YgBL {F}(s u:state 64 F)g arm rest q f args:
(forall w,eval s g=Some(ValWord w) ->w=n2w 0) ->YJ q f args ->
reached(Seq(If g arm Skip)rest)s q u ->reached rest s q u /\
reached(Seq(If g arm Skip)rest)s rest s.
Proof.
intros Zero Here Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & _)|(p & st & Edge & Tail)];[contradiction|].
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(b & t & Branch & Sub)];[contradiction|].
inversion Branch;subst;match goal with E:eval _ _=Some(ValWord ?w) |- _=>rewrite(Zero w E)in Sub end.
lazymatch type of Sub with reached _ ?src _ _=>change(reached Skip src q u)in Sub end;destruct(Ya5 _ _ _ _ Sub)as[(<- & _)|(? & ? & Bad & _)];[contradiction|inversion Bad].
- match goal with E:evaluate(If _ _ _,_)=(None,_) |- _=>pose proof E as Run end.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
specialize(Zero w eq_refl);subst w;cbn in Run.
rewrite(evaluate_eqn Skip)in Run;injection Run as <-.
split;[exact Tail|eapply reached_child;[apply reached_root|apply seq_right_run;assumption]].
Qed.
End QMt.

Module QKy.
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
Definition YauX:=local_tail YFX.
Definition Ye3:=match YauX with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ rest))=>rest|_=>Skip end.
Definition YdSv i:=RField i(Var Local(strlit "rcode")):exp 64.
Example code_resume_shape:YauX=Dec(strlit "code")One(YdSv 0)(Dec(strlit "code_n")One(YdSv 1)
(DecCall(strlit "da")One(strlit "get_delegated_code_address")[YdSv 0;YdSv 1]Ye3)).
Proof. reflexivity. Qed.
Lemma Yc6v {F} name sh e p root(start s t:state 64 F)ret:
reached root start(Dec name sh e p)s ->evaluate(Dec name sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,reached root start p(set_var name v s) /\evaluate(p,set_var name v s)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros Site Run;destruct(YES _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact At|split;[exact Tail|rewrite Final;reflexivity]].
Qed.
Lemma YfNA {F} : @Qac.Yb6R F _(fun x=>x)(Yh guestFn_get_delegated_code_address).
Proof.
apply(YBX(fun x:state 64 F=>x)(fun f=>bool_decide(f=strlit "is_valid_delegation")));[|vm_compute;reflexivity].
intros f H;apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "is_valid_delegation")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_is_valid_delegation,One)))by(vm_compute;reflexivity).
refine(@YdIg F(strlit "is_valid_delegation") [(strlit "code",One);(strlit "n",One)] (Yh guestFn_is_valid_delegation)One Fn _).
exact(@Qac.YBX F _(fun x=>x)(fun _=>false)YeLo(Yh guestFn_is_valid_delegation)eq_refl).
Qed.
Theorem YJx {F} root(start s t:state 64 F)msg ret:
code s=Yi ->reached root start YauX s ->Ya s(strlit "msg")msg ->
evaluate(YauX,s)=(Some(panSem.Return ret),t) ->
exists u z,reached root start Ye3 u /\Ya u(strlit "msg")msg /\Yl u=Yl s /\evaluate(Ye3,u)=(Some(panSem.Return ret),z) /\Yl t=Yl z.
Proof.
intros C At Msg Run;rewrite code_resume_shape in At,Run.
destruct(Yc6v _ _ _ _ _ _ _ _ _ At Run)as(v & l & A & Body & Exit).
destruct(Yc6v _ _ _ _ _ _ _ _ _ A Body)as(n & l' & A' & Next & Exit').
destruct(YI4 _ _ _ _ _ _ _ _ _ _ A' Next)as(vs & pc & ls & rt & val & z & last & Args & Look & _ & Test & Post & Tail & Final).
assert(Fn:FLOOKUP Yi(strlit "get_delegated_code_address")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_get_delegated_code_address,One)))by(vm_compute;reflexivity).
change(lookup_code(code s)(strlit "get_delegated_code_address")vs=Some(pc,(ls,rt)))in Look;pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Tail with evaluate(_,?post)=_=>exists post,last end;split;[exact Post|split].
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg.
- split;[lazymatch type of Test with evaluate(_,?callee)=_=>exact(YfNA callee _ _ C Test)end|split;[exact Tail|now rewrite Exit,Exit',Final]].
Qed.
End QKy.
