From Candidate Require Import ProofBatch0087 ProofBatch0007 ProofBatch0025 ProofBatch0012 ProofBatch0000 ProofBatch0040 ProofBatch0057 ProofBatch0071 ProofBatch0054 ProofBatch0044 ProofBatch0003 ProofBatch0011 ProofBatch0055 ProofBatch0073 ProofBatch0059 ProofBatch0047 ProofBatch0096 ProofBatch0021 ProofBatch0183 ProofBatch0155 ProofBatch0002 ProofBatch0064 ProofBatch0126 ProofBatch0127 ProofBatch0102 ProofBatch0085 ProofBatch0097 ProofBatch0099 ProofBatch0100 ProofBatch0093 ProofBatch0080 ProofBatch0103 ProofBatch0094 ProofBatch0089 ProofBatch0121 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0062 ProofBatch0045 ProofBatch0081 ProofBatch0024 ProofBatch0039 ProofBatch0065 ProofBatch0124 ProofBatch0125 ProofBatch0092 ProofBatch0013 ProofBatch0023 ProofBatch0046 ProofBatch0056 ProofBatch0049 ProofBatch0035 ProofBatch0061 ProofBatch0143 ProofBatch0144 ProofBatch0156 ProofBatch0051 ProofBatch0098 ProofBatch0036 ProofBatch0160 ProofBatch0139 ProofBatch0140 ProofBatch0060 ProofBatch0130 ProofBatch0079 ProofBatch0029 ProofBatch0078 ProofBatch0076 ProofBatch0006 ProofBatch0020 ProofBatch0018 ProofBatch0074 ProofBatch0134 ProofBatch0067 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0128 ProofBatch0135 ProofBatch0068 ProofBatch0070 ProofBatch0069 ProofBatch0052 ProofBatch0037 ProofBatch0053 ProofBatch0118 ProofBatch0141 ProofBatch0142 ProofBatch0119 ProofBatch0146 ProofBatch0129 ProofBatch0147 ProofBatch0075 ProofBatch0148 ProofBatch0149 ProofBatch0145 ProofBatch0151 ProofBatch0152 ProofBatch0082 ProofBatch0154 ProofBatch0090 ProofBatch0113 ProofBatch0111 ProofBatch0091 ProofBatch0106 ProofBatch0077 ProofBatch0022 ProofBatch0026 ProofBatch0072 ProofBatch0042 ProofBatch0117 ProofBatch0095 ProofBatch0088 ProofBatch0041 ProofBatch0038 ProofBatch0032 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0010 ProofBatch0004 ProofBatch0158 ProofBatch0019 ProofBatch0015 ProofBatch0005 ProofBatch0162 ProofBatch0169 ProofBatch0170 ProofBatch0161 ProofBatch0168 ProofBatch0165 ProofBatch0164 ProofBatch0175 ProofBatch0172 ProofBatch0063 ProofBatch0120 ProofBatch0131 ProofBatch0171 ProofBatch0159 ProofBatch0153 ProofBatch0084 ProofBatch0031 ProofBatch0104 ProofBatch0105 ProofBatch0112 ProofBatch0017 ProofBatch0157 ProofBatch0101 ProofBatch0058 ProofBatch0108 ProofBatch0123 ProofBatch0009 ProofBatch0066 ProofBatch0179 ProofBatch0008 ProofBatch0030 ProofBatch0033 ProofBatch0116 ProofBatch0178 ProofBatch0083 ProofBatch0136 ProofBatch0182 ProofBatch0176 ProofBatch0167 ProofBatch0174 ProofBatch0163 ProofBatch0132 ProofBatch0133 ProofBatch0122 ProofBatch0086 ProofBatch0173 ProofBatch0166 ProofBatch0177.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require Lia Relations ZArith List.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend Require wordLang.
Module QeoA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QyN QaR QaT QiN QaE QnC QQ QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate.
Import QEu Qbj QaB Qeo9 Qcz Qcg Qab Qca.
Local Opaque Yi.
Lemma YmjP {F}(s t:state 64 F)bs tx msg fence first owns log ret:mapped s ->Y7 s bs tx msg fence first owns ->owns log YP ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->room t+20<=room s.
Proof.
intros M R O J E.
assert(H:has_heap s).
{ destruct R as(h&old&fresh&warm&Ptr&_&Fit&_).
exists 0,h;exact(conj Ptr(conj(N.le_0_l _)Fit)). }
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
assert(Shape:exists q,Yh guestFn_modify_state_commit=Seq(Call(Some(None,None))(strlit "set_account")args)q/\floor_ok q=true)by(eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]).
destruct Shape as(q&Eq&Fq);rewrite Eq in E.
destruct(YaG(Call(Some(None,None))(strlit "set_account")args)q s t ret eq_refl E)as(y&Invoke&Ret).
destruct(Ydh s y None(strlit "set_account")args Invoke)as(b&ls&rt&v&last&En&Run&End&_).
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 M)En)as Id;change(b=Yh guestFn_set_account)in Id;subst b.
set(u:=set_locals ls(dec_clock s))in*.
pose proof(Qeo9.set_takes u last bs tx msg fence first owns log v M H(YR3 s u _ _ _ _ _ _ R eq_refl eq_refl eq_refl)O J Run)as A.
pose proof(YdS(Call(Some(None,None))(strlit "set_account")args)s y _ ltac:(vm_compute;reflexivity)M H Invoke eq_refl)as(_&Hy).
pose proof(YdS q y t _ Fq(YI _ _ _ _ Invoke M)Hy Ret eq_refl)as(B&_).
change(room t<=room(Yj y))in B;rewrite End in B.
change(room t<=room last)in B;change(room last+20<=room u)in A;change(room t+20<=room u);lia.
Qed.
End QeoA.
Module QeoB.
Import QeoA Qcz Qcg QaE QcVb Qra QCp.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU QQ QbF Qac Qai QJ QbR Qab QcRP QlZ Qfb QoQ QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaM QQ Qac Qab Qaf QJ Qbj Qby QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcqr Qaaz Qbj QN QcsF QdLT.
Section PayReturn.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem YmjQ input ctxt s0 k caller(s:S)ca mid post rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yee caller ->Ya1 start ws ->Yyf start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->reached body s Ywk mid ->evaluate(Ywk,mid)=(Some(panSem.Return rv),post) ->room post+20<=room mid.
Proof.
intros D start U P Rc Work Base M Addr Amount Init At0 After.
assert(Read:forall g z val,reached body s getter g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(YjCk start caller body s getter g Base V)as(A&Site).
exact(Yl0H O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(y&Invoke&Ret).
destruct(Ydh mid y None(strlit "modify_state_commit")args Invoke)as(b&ls0&rt0&v&last&En&CallRun&End&_).
assert(Ac:reached body s writer_commit mid)by(eapply reached_child;[exact At0|apply seq_left_run]).
pose proof(Qca.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b=commit)in Id;subst b.
assert(At:reached body s commit(set_locals ls0(dec_clock mid)))by(eapply reached_child;[exact Ac|eapply called_run;exact En]).
rename mid into x.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);unfold args in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof Q as(_&Tables& (J&_) &_).
assert(Ol:O log YP).
{ destruct Layout as(_&_&_&_&_&_&_&Cover).
apply Cover;left;left;left;right;right;right;left;right;split;reflexivity. }
pose proof(QeoA.YmjP u last bs tx msg fence first O log v Mu Tables Ol J CallRun)as Used.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
change(room(Yj y)+20<=room u);rewrite End;exact Used.
Qed.
End PayReturn.
End QeoB.
Module QeoC.
Import QeoB Qcz Qcg Qaaz QcVb Qra QCp.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU QQ QbF Qac Qai QJ QbR Qab QcRP QlZ Qfb QoQ QY QN QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab QJ QY Qby QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QdS2 QdS3 Q82.
Definition YmjR(s:state 64 HostMemory.HostMemory):=forall m,evaluate(wipe,s)=(None,m) ->forall mid post rv,reached(writer_body cleared_rest)m Ywk mid ->evaluate(Ywk,mid)=(Some(panSem.Return rv),post) ->room post+20<=room mid.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem YmjS input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yee caller ->Ya1 start ws ->Yyf start caller erase s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->YmjR s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 m Run.
rewrite erase_eq in Base.
destruct(YjCf _ _ s None m Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
destruct(Ykgs s _ b ls rt(proj1 M)En)as(-> &_).
set(u:=set_locals ls(dec_clock s))in*.
assert(V:reached(Seq wipe(writer_body cleared_rest))s(Yh guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(reached_trans _ _ _ _ _ _(proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q&K&Live).
destruct(YjBK O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N&Move).
pose proof(Yl0G O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src D U P Site M Q(or_introl eq_refl)ltac:(intros H;contradiction H;reflexivity)Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl(conj N(conj(YQN bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached(Seq wipe(writer_body cleared_rest))s(writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(YjCk start caller _ _ _ _ Base Z)as Bz.
intros mid post rv At Later.
refine(YmjQ cleared_rest cleared_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca mid post rv D U P Rc Work Bz(path_mapped _ _ _ _ M Z)Addr _ PayZ At Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End QeoC.
Module QeoD.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ QvP Qh5.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QFF QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QN QQ QaM QqO QcJ QJ Qab QX8 QuY QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QN QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX QXX Qr5 QvP Qyp Qmv Qb3E QbY QRa QAi QS7 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp QdOt QdOu QJ Qao Qay Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QeC.
Import Qdls Qdlt Qdlu Qfo.
Import Qdlv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation Erase:=Yl7w.
Import QdVb Qdhd Qeo5 QdjH.
Import Qeo6 Qeo7 QeoC QdwW QdS2 QhE QdLT.
Definition new_rate:N:=480000000000.
Definition quick_read:=QdwT.ask_fee.
Lemma credit_fit:get_fee+get_rate*56<=quick_read+new_rate*56.
Proof. vm_compute;discriminate. Qed.
Lemma del_fits:call_fee+quick_read+YmjK+spare+30+Yz0*76<=new_rate*76.
Proof. vm_compute;discriminate. Qed.
Theorem erase_least(s z:state 64 HostMemory.HostMemory)v k:mapped s ->has_heap s ->QdU1.cheap_destroys Erase s ->YmjR s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YA Erase s=Some k ->k+spare+new_rate*room z<=new_rate*room s/\room z<=room s.
Proof.
intros M H Quick Credit E W.
assert(Shape:exists a2,Erase=Seq YlV1(DecCall(strlit "a")One(strlit "get_account")a2 Y29) /\ (forall q,YA(DecCall(strlit "a")One(strlit "get_account")a2 q:prog 64)<=20) /\(exists a1,YlV1=panLang.Call(Some(None,None)) (strlit "destroy_storage")a1))by(eexists;split;[vm_compute;reflexivity|split;[intro q;vm_compute;discriminate|eexists;vm_compute;reflexivity]]).
destruct Shape as(a2&Shape&Sa& (a1&Call1)).
pose proof(reached_root Erase s)as Root;rewrite Shape in E,W;rewrite Shape in Root at 2.
set(tail:=DecCall _ _ _ a2 Y29)in*.
destruct(seq_split _ _ _ _ _ _ E W)as[(u&j1&j2&E1&J1&E2&J2& ->)|(E1&_)].
2:{ exfalso;rewrite Call1 in E1;destruct(Yl7s _ _ _ _ _ E1 Logic.I)as(Bad&_);discriminate Bad. }
clear E W;rename E2 into E.
pose proof(Qdlw.walked s Quick YlV1 call_fee s call_checked(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ s))M H _ _ _ E1 ltac:(discriminate)J1 eq_refl)as(P1&Hu).
pose proof(YI _ _ _ _ E1 M)as Mu.
assert(Rt:reached Erase s tail u)by exact(reached_child _ _ _ _ _ _ Root(seq_right_run _ _ s u E1)).
unfold tail in E,J2.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&w&x&y&En&B&Q&T&Step&Work).
destruct(Work j2 J2)as(jg&jr&Jg&Jr& ->).
pose proof(body_is u _ _ body ls rt YRE Mu En ltac:(vm_compute;reflexivity))as ->.
assert(Me:mapped(set_locals ls(dec_clock u)))by exact Mu.
assert(Rg:reached Erase s YRE(set_locals ls(dec_clock u)))by exact(reached_child _ _ _ _ _ _ Rt(bound_run _ _ _ _ _ u _ ls rt En)).
pose proof(proj1(get_paid Erase s _ Rg Me Hu _ _ _ B ltac:(discriminate)Jg eq_refl))as Read.
change(room(set_locals ls(dec_clock u)))with(room u)in Read.
destruct(YdS YRE _ x _ ltac:(vm_compute;reflexivity)Me Hu B eq_refl)as(R2&Hx);change(room(set_locals ls(dec_clock u)))with(room u)in R2.
pose proof(YI _ _ _ _ B Me)as Mx.
set(en:=set_var(strlit "a")w(set_locals(locals u)x))in*;change(mapped en)in Mx;change(has_heap en)in Hx;change(room x)with(room en)in R2,Read.
pose proof(YmjN s en Quick(reached_child _ _ _ _ _ _ Rt Step)Mx Hx _ _ _ Q ltac:(discriminate)Jr eq_refl)as(P2&_).
assert(Start:reached(writer_body cleared_rest)u Y29 en).
{ assert(Shape2:a2=[Var Local(strlit "addr")]).
{ change(Seq wipe(writer_body cleared_rest)=Seq YlV1(DecCall(strlit "a")One(strlit "get_account")a2 Y29))in Shape.
unfold writer_body in Shape;injection Shape;intros;congruence. }
subst a2;eapply reached_child;[constructor|exact Step]. }
pose proof(YmjO _ u en y v(Credit u E1)Start Mx Hx Q)as Take.
pose proof(YdS YlV1 s u _ ltac:(vm_compute;reflexivity)M H E1 eq_refl)as(R1&_).
pose proof(Sa Y29)as Sb.
rewrite(YWm y z T).
pose proof(QdwT.get_split _ _ _ _ Me Hu B Jg)as Case.
change(room(set_locals ls(dec_clock u)))with(room u)in Case.
change(room x)with(room en)in Case.
change(jg+Yz0*room en<=quick_read+Yz0*room u \/room en+56<=room u)in Case.
pose proof credit_fit as Gap.
pose proof del_fits as A1.
unfold tail in*;clear -P1 P2 Read Take R1 R2 Sb A1 Case Gap.
set(st:=YA _)in*;clearbody st.
unfold new_rate,get_rate,Yz0 in*;split;lia.
Qed.
Theorem erase_paid C(s z:state 64 HostMemory.HostMemory)v k:new_rate<=C ->mapped s ->has_heap s ->QdU1.cheap_destroys Erase s ->YmjR s ->evaluate(Erase,s)=(Some(panSem.Return v),z) ->source_work YA Erase s=Some k ->k+spare+C*room z<=C*room s.
Proof. intros Le M H Quick Credit E W;destruct(erase_least s z v k M H Quick Credit E W)as(X&Y);clear -Le X Y;nia. Qed.
End QeoD.
Module QeoE.
Import QcVb Qra QCp.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QbF QJ Qab QcRP QlZ Qfb QoQ QN.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM Qab QJ Qby QN.
Import QTg QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdS0 QdS3 QdS2 SiteTracker Qcrn Qcr8 Qcr2 QdSF Q7S.
Import lemmas.
Import Qcr6.
Import Qdpb QdS2 Qav Qbs QbN.
Local Abbreviation clearb:=(Yh guestFn_clear_account_preserving_balance).
Lemma YmjT {F}(s t:state 64 F):code s=Yi ->reached clearb s clearb t ->t=s.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(p&u&Edge&Next)];[reflexivity|].
pose proof(QbN.YfE _ _ _ _ C Edge)as Cu.
assert(K:excludes_site erase_mark erase_free p=true).
{ rewrite erase_eq in Edge;inversion Edge;subst;vm_compute;reflexivity. }
pose proof(YaR _ _(proj1 no_other)p u clearb t Cu K Next)as Bad.
assert(Yes:erase_mark clearb=true)by(vm_compute;reflexivity).
congruence.
Qed.
End QeoE.
Module QeoF.
Import QeoC QAc Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QU QQ QbF Qac Qai QJ QbR Qnu QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q7A Qa5 Qh0 Qkx QaM QcmW QcmU QaT Qaz Qas Qat Qhl Qnu QkM Qccb Qaj Qab Q1K Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q92 Qcqk QPa QchU QOJ Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q06 Qbnb Qcqp QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcqz Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr7 Qcr8 Qcr9 Qab Q0x Qe0 Q2F QXz QaM QkC.
  Import QdRu QdSH QdRw QdRv QdS0 QdS3 QdSI QcrA QdLT QhE Qh0 QcK QbR QdPY.
Import SourceSemantics.
Import QdSJ QdPZ Qcrn QcrE Q82 QdSK QdSL QdSM QdS2 QdSF QdSN Qkm Qe0 QdRz QdDo Qf1 QdOz Quu QdU1 QdpY.
Section Clear.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(YhV bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yee caller.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis Pairs:YB QG.entry_call start 0.
Hypothesis World:Ya1 start ws.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Let Ends:=fun p s r t(_:reached QG.entry_call start p s) (_:evaluate(p,s)=(r,t))=>N.le_0_l(clock t).
Local Abbreviation Query:=(QdOz.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOz.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Ends).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Local Abbreviation R:=(row_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation I:=(scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation Mc:=(path_mapped _ _ _ _ M0 Root).
Import QaC QcrC SiteTracker.
Local Abbreviation Scan:=(proj1(proj2(proj2(proj2(proj2 Storage))))).
Lemma clear_both p u f args b ls rt:clear_effect f args=true ->YJ p f args ->reached Yb9 caller p u ->R u ->L u ->QJ.entry_call u f args b ls rt ->YmjR(set_locals ls(dec_clock u)) /\ forall v t,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof.
intros Good Here At Inv Live Enter.
destruct(YjEa O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W del p u f args b ls rt Good At Inv Enter)as(Q&key&K&Addr).
unfold clear_effect in Good;apply andb_true_iff in Good as(G&_);apply bool_decide_spec in G;subst f.
pose proof(path_mapped _ _ _ _ Mc At)as M.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as A.
pose proof(reached_trans _ _ _ _ _ _ Root(Y63 YKe Yee caller p u _ args b ls rt At Here Enter))as Site.
destruct(Yl0K input ctxt s0 k true u args b ls rt D(proj1 M)Enter Site)as(-> &Shape).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u en key eq_refl(conj Q(conj K Live)))as Ini.
split.
- exact(YmjS O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key D U Pairs Root World(conj A Site)M Addr Shape Ini).
- intros v t Run.
destruct(Yl13 O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key t v D U Pairs Root World(conj A Site)M Addr Shape Ini Run)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals u)t)eq_refl eq_refl eq_refl L0).
Qed.
Lemma item_live p u b ls rt v z:reached Yb9 caller p u ->L u ->QJ.entry_call u(strlit "htab_item")YjEM b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->L(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros At Live(vs&A&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ Mc At)as M;rewrite(proj1 M)in Look.
pose proof(YdJg(strlit "htab_item")eq_refl vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(set_var(strlit "s")v(set_locals(locals u)z))Data Dt Bt Live).
Qed.
Definition at_row s:=R s/\ L s.
Lemma row_full_keeps p u f args b ls rt v t:clear_effect f args=true ->YJ p f args ->reached Yb9 caller p u ->at_row u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->at_row(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Live)Enter Run;split.
- exact(clear_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W del Writers p u f args b ls rt v t Good Here At Inv Enter Run).
- exact(proj2(clear_both p u f args b ls rt Good Here At Inv Live Enter)v t Run).
Qed.
Definition in_scan s:=I s/\ L s.
Lemma step_live p s t:del<>n2w 0 ->scan_step p=true ->reached Yb9 caller p s ->in_scan s ->evaluate(p,s)=(None,t) ->in_scan t.
Proof.
intros Nz Step At(Inv&Live)Run;split.
- exact(step_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan p s t Nz Step At Inv Run).
- destruct(step_shape p Step)as(sh&q& -> &Keep&_).
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Quu.YHU _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")YjEM b ls rt)as Enter.
assert(Types:shape_of v=sh/\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(item_live _ s b ls rt v z At Live Enter Call)as Lv.
assert(Final:at_row u).
{ refine(YjBr[strlit "del";strlit "s"]YD7 clear_effect Yb9 caller at_row _ _ row_full_keeps q Keep _ u Next(conj Row Lv)Tail).
- intros x y G M Be Lo(Ix&Lx);split.
+exact(row_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del x y G M Be Lo Ix).
+exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x y G M Be Lx).
- intros p0 x y Bad;discriminate Bad. }
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(YcX s u(strlit "s"))eq_refl eq_refl eq_refl(proj2 Final)).
Qed.
Definition after_item:=match deletion_row with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition has_item:=match after_item with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition inc_i:=match after_item with Seq _(Assign Local _ e)=>e|_=>panLang.Const(n2w 0)end.
Definition erase_args:=[RField 1(Var Local(strlit "s"))]:list(exp 64).
Lemma clear_at_row s q x args b ls rt:del<>n2w 0 ->reached Yb9 caller deletion_row s ->in_scan s ->lreach deletion_row s q x ->YJ q(YDe true)args ->QJ.entry_call x(YDe true)args b ls rt ->YmjR(set_locals ls(dec_clock x)).
Proof.
intros Nz At(Inv&Live)Lex Here En.
change deletion_row with(DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")YjEM after_item)in At,Lex.
destruct(Yfy _ _ _ _ _ _ _ _ Lex)as[(-> &_)|(body&ls0&rt0&val&z&Enter&Run&Sh&Ty&Rest)].
{ destruct Here as(Bad&_);discriminate Bad. }
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ body ls0 rt0 val z Nz At Inv Enter Run)as Row.
pose proof(item_live _ s body ls0 rt0 val z At Live Enter Run)as Lv.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Run Sh Ty))as Nx.
change after_item with(Seq(If has_item(panLang.Call(Some(None,None))(YDe true)erase_args)panLang.Skip)(Assign Local(strlit "i")inc_i))in Nx,Rest.
destruct(QdDo.lreach_seq _ _ _ _ _ _ _ Rest Here)as[If0|(y&_&Ass)].
2:{ pose proof(YJf(Assign Local(strlit "i")inc_i)y q x(fun r w H=>ltac:(inversion H))Ass)as E;subst q;contradiction. }
destruct(YdNE _ _ _ _ _ _ If0)as[(-> &_)|(g&G&Arm)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ Nx(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(negb(bool_decide(g=n2w 0)))eqn:Test.
2:{ pose proof(YJf panLang.Skip _ q x(fun r w H=>ltac:(inversion H))Arm)as E;subst q;contradiction. }
destruct(YGb _ _ _ _ _ _ Arm)as(-> & ->).
destruct Here as(_& <-).
exact(proj1(clear_both(panLang.Call(Some(None,None))(YDe true)erase_args)_(YDe true)erase_args b ls rt eq_refl(conj eq_refl eq_refl)Ab Row Lv En)).
Qed.
Theorem scan_price(Older:forall b len,W b len ->w2n b+len<=w2n tx) (Live:L caller)q x args b ls rt:lreach Yee caller q x ->YJ q(YDe true)args ->QJ.entry_call x(YDe true)args b ls rt ->YmjR(set_locals ls(dec_clock x)).
Proof.
intros Lex Here En.
destruct(Yl15 caller x q args Lex Here)as(u&At&Visit).
destruct(Yksm caller u Mc At)as(w&v&Path&Read&_& -> &g&Guard&On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(Ykso O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Storage P Ends w Aw)as(C&Out).
pose proof Storage as(_&_&_&_& (Oc&Od&Sd&Rows) &_).
pose proof(proj2(proj2(proj1 C)))as Sy.
assert(V:v=ValWord del).
{ refine(loaded_word w _ v(out+n2w 24)%w del Read _ _).
- unfold Ya in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst v.
assert(Dl:Ya(set_var(strlit "del")(ValWord del)w)(strlit "del")del)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Nz:del<>n2w 0).
{ intro E;apply On;unfold scan_guard in Guard;cbn[eval]in Guard;unfold Ya in Dl;rewrite Dl,E in Guard.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Guard;injection Guard as<-;reflexivity. }
set(c:=set_var(strlit "del")(ValWord del)w)in*.
assert(Ic:in_scan c).
{ split.
- split;[split;[exact(YjDI O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))|exact(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0))]|exact Dl].
- refine(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High w c eq_refl eq_refl eq_refl _).
exact(Yl0z O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller D U Pairs Root World be0 rcs skey fee j(proj1(proj2(proj2 Storage))) (YjGR O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage) (fun a len H=>Older a len(or_introl H))(proj1 Storage)raw rd stb sd rn rc sn sc out del w Storage Older P Live Aw). }
rewrite scan_shape in Aw.
pose proof(reached_child _ _ _ _ _ _ Aw(dec_run(strlit "del")One YjEL(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Ac.
pose proof(reached_child _ _ _ _ _ _ Ac(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ Guard))as Ab.
destruct(bool_decide(g=n2w 0))eqn:G;[apply bool_decide_spec in G;contradiction|].
change(reached Yb9 caller scan_body c)in Ab.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->in_scan s ->in_scan t).
{ intros s t H M Be Lo(Is&Ls);split.
- exact(scan_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del s t H M Be Lo Is).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t H M Be Ls). }
destruct(Yl12 caller in_scan Same(fun s t=>step_live deletion_row s t Nz eq_refl)c q x args Ab Ic Visit Here)as(z&Az&Iz&Row).
exact(clear_at_row z q x args b ls rt Nz Az Iz Row Here En).
Qed.
End Clear.
End QeoF.
Module QeoG.
Import QeoC QcVb Qra QCp.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU Qan Qah QQ QbF Qac Qai QJ QbR Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qby Qak QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR Qkx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdRy QdS0 QdS3 QdS2 Q39 SiteTracker Qcrn Qcr8 Qcr2 QdSF QdRz Q7S.
Import lemmas.
Import Qaq Qcr6 QcB Qan QSC Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yee caller.
Hypothesis Work:Ya1 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDV O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb9 caller q x ->lreach Yee caller q x ->CreditInv x ->YJ q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyf start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(QcrA.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(Ybz _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex)))as C.
destruct(Yl0K input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKy O item bs arr tx msg(YyY bo rcs j).
Hypothesis Scratch:Yb5 caller YcZ YcY YG.
Lemma credit_first(x y:S):reached Yb9 caller sender_credit x ->lreach Yee caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QSC.sender_operand;YiqF "gra"]).
destruct(YjCf(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yaa _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl0P create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl0N input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yee caller q x ->YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YVi ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc) (conj(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QcJ Qhv Qai QdJE QdQv QdQu QdQx Q7s Q3l QdQr Qaf QdR2 QBZ Qab QKV QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 QcK QcR.
Import FrameIterationWork Qa3 QdRF.
Import words.
Import QdRH QdRJ QdRK QdRr QdRe.
Import finite_map.
Import Q7S QdP0 QdPE Qa5 QU QdS4 Qd9O Qd8A Qab.
Import words.
Import QdSE QdSO QdSI.
Import QdU1 QeoF QdRz QdSD QdSF QdS6 QEy IRBackCapBuilderShift.
Definition ready_work clear:=covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yee caller ->Yl0o(set_clock k s0)caller ->forall q x args b ls rt,lreach Yee caller q x ->YJ q(YDe clear)args ->QJ.entry_call x(YDe clear)args b ls rt ->YmjR(set_locals ls(dec_clock x))).
Theorem clear_ready_work:ready_work true.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5 Ycn)).
intros input ctxt s0 k(D&Facts)caller Rc(out&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&outer&src&Addr& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out0&del&Work&Layout&Storage&Q&_&Older) &Top&Own&Live)q x args b ls rt Lex Here En.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
pose proof(proj2(proj1 Layout))as High.
exact(scan_price O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out0 del input ctxt s0 k caller D M B Rc U P Work Layout Storage Q(w2n out+96)outer src ltac:(lia)ltac:(lia)Older Live q x args b ls rt Lex Here En).
Qed.
Theorem live_writer:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)Yae en ->forall q e args b ls rt,lreach Yae en q e ->YJ q(YDe true)args ->QJ.entry_call e(YDe true)args b ls rt ->YmjR(set_locals ls(dec_clock e))).
Proof.
refine(Ya8 _ _ _(Yab _ _ Yl0W(Yi9 13 _ clear_ready_work))).
intros input ctxt s0 k(Joint&W)en R q e args b ls rt L H E.
destruct(Yl0J true en e q args L H)as(site&body&ps&sh&val&u&Path&Call&Run&Sh&Shape&Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)Yee caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
pose proof(W(Ycw 13 caller)(Yg3 13 _ _ _ _ Rc)(Yl0p _ _(Joint caller Rc))q(raised 13 e)args b ls rt(YjTb 13 _ _ _ _ Tail)H(Ykih 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs&_&_&Tick);rewrite(Ykig 13 ls e Tick)in Step.
intros m WipeRun mid post rv Visited Eret.
exact(Step(raised 13 m)(YBl 13 _ _ _ _ WipeRun ltac:(discriminate)) (raised 13 mid)(raised 13 post)rv(Yvq 13 _ _ _ _ Visited)(YBl 13 _ _ _ _ Eret ltac:(discriminate))).
Qed.
End QeoG.
Module QeoH.
Import QcVb Qra QCp.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import QfZ QQ0 QblL Qbg4 QbfU Qdl Q06 Qas QT QU Qan Qah QQ QbF Qac Qai QJ QbR Qab Qaj QcRP QlZ Qfb QoQ Qnu QY QN QG Qaz Qaf.
Open Scope N_scope.
Import QkF QiM Qat QJ QG2 QHj QcK QD3 Qf1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaM QQ Qac Qab Qaf QJ QY Qby Qak QN.
Import QTg QU QFj QAL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import QhE QdRw QdRu QdRv Q92 Qcr4 Qa5 QbR Qkx.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRx QdLT QdRt QdRs QdLX Qcqr.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QcrA Qcqq QdRy QdS0 QdS3 QdS2 Q39 SiteTracker Qcrn Qcr8 Qcr2 QdSF QdRz Q7S.
Import lemmas.
Import Qaq Qcr6 QcB Qan QSC Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yqw O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yog O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yue bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YQ3 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Variable input:Basic.InputBlob.
Variable ctxt:list(stcname*struct_info).
Variable s0:S.
Variable k:N.
Local Abbreviation start:=(set_clock k s0).
Variable caller:S.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Rc:reached QG.entry_call start Yee caller.
Hypothesis Work:Ya1 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjDV O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGt O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb9 caller q x ->lreach Yee caller q x ->CreditInv x ->YJ q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyf start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(QcrA.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(Ybz _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex))Here En)as At.
pose proof(YN _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Lex)))as C.
destruct(Yl0K input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKy O item bs arr tx msg(YyY bo rcs j).
Hypothesis Scratch:Yb5 caller YcZ YcY YG.
Lemma credit_first(x y:S):reached Yb9 caller sender_credit x ->lreach Yee caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QSC.sender_operand;YiqF "gra"]).
destruct(YjCf(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YJ sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjDc O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yaa _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl0P create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl0N input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yee caller q x ->YJ q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YVi ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjDY O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YN _ _(proj1 mapped0)_ _ Rc) (conj(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
assert(Good:sender_args args=true)by(destruct Site as[->| ->];destruct Here as(_& <-);reflexivity).
destruct(credit_context _ x args b ls rt A Lex Inv Here Good En)as(-> &At&M&Sh&key&Addr&Pay0).
exact(paid_credit O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller _ key D U P Rc Work At M Addr Sh Pay0).
Qed.
End Charges.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qem QeN Qcl Qcn Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import QcJ Qai QdJE QdQv QdQu Q7s Q3l QdQr Qaf Qab QQ.
Import QdRB QdRC QdRE QdGB QdFz QdF0 QUL Qac SiteTracker Qaq.
Import Qf1 Qav QcK QcR.
Import FrameIterationWork Qa3 QdRF.
Import words.
Import QdRH QdRJ QdRK QdRr QdRe.
Import finite_map.
Import Q7S QdP0 QdPE Qa5 QU QdS4 Qd9O Qd8A Qab.
Import words.
Import QdSE QdSO QdSI.
Import QdU1 QdpZ QdRz QdSD QdSF QdS6 IRBackCapBuilderShift.
Import Qdpa QbF8 Qca.
Import Qdpb QeoC QeoE QeoG.
Theorem live_credit:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->YmjR e).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn QeoG.live_writer)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YmO[strlit "process_transaction"]erase_mark pre_erase(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcK.Ybz _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdF0.YXr x _ args b ls rt Yae Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfVk _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qca.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Ydb _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(YeI _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaR _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
pose proof(Qca.entry_body _ _ _ _ _ _(Ydb _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)Ent)as Id.
change(p=Yh guestFn_clear_account_preserving_balance)in Id;subst p.
rewrite(YmjT(set_locals ys(dec_clock z))e(Ydb _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)Rest).
exact Price.
Qed.
End QeoH.
Module QeoI.
Import QeoC.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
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
Import QN QT QG QQ QJ Qao Qay Qaf QdW1 QdOv QdOr QdOu QbW Qgc Qbg QaN QaW QU Qcz QbM Qhf Qcg Qlm Qj2 Qac.
Import QdW2.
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
Import QoN Qat Qa9 QaQ QaM QJ Qab QQ Qac QvP Qh5 Qaf.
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
Import Qhv Qsj QA2 QlT Qyj QC6 QoN QFF QaW QfA Qyp QqO QPI QuY QSB QvG QkV.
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
Import QG QN QQ QaM QqO QcJ QJ Qab QoN QX8 QuY Qac QPI Qhv Qsj QfA Q8z Q52 QJ3 QDo QvG QkV Qd3y Qd3x Qd3p QTi QTO QdCO QeW.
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
Import Q6K Q1J QKn Qc3y QkV QUh Q5d QcvR QTi.
Import Qby QGI QaQ QdO QQ QG QN Qaf QaT Qat Qas Qab ProtectedGlobal QT Q8Z Q8d QaM QFu Q9J QET Qh5 QqO Qb3J Q6A SiteTracker QbX Qb34 QXX Qr5 QcFS QvP Qyp Qmv Qb3E QoN QbY QcGk QcGm QcGl QRa QAi QS7 QcI2 QJc QuY QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QbW QhI QfS QWx QiZ Qbg QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J Qhv QTO QdOp Qlm QaN QdOr QdOt QaW Qj2 QdOu Qgc QU QJ Qao Qay Qac Qcz Qcg Qvu QAf QdOv QbM.
Import finite_map alist.
Import Qao QQ Qcz Qcg QAf QdW1.
Import QdkF QiA Qhf QeC.
Import Qdls Qdlu.
Import QdpU.
Import QdW3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Section Row.
Context(C:N) (Least:QeoD.new_rate<=C) (root:prog 64) (start:state 64 HostMemory.HostMemory) (item:N).
Hypothesis Item:YbZ root start Yl83 item.
Hypothesis Live:forall e,reached root start Yl7w e ->QdU1.cheap_destroys Yl7w e/\ YmjR e.
Implicit Types s u y:state 64 HostMemory.HostMemory.
Lemma swept_branch s u w:mapped s ->has_heap s ->reached root start Y4i s ->w<>n2w 0 ->eval s row_guard=Some(ValWord w) ->evaluate(Y4i,s)=(None,u) ->forall j,source_work YA Y4i s=Some j ->j+10^11+C*room u<=C*room s.
Proof.
intros M H R N G E j J;unfold Y4i in E,J.
destruct(if_split _ _ _ _ _ _ _ _ E J G N)as(j1&E1&J1& ->).
assert(Rc:reached root start clear_call s).
{ pose proof(branch_run row_guard clear_call panLang.Skip s w)as St;assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:Z0;[apply bool_decide_spec in Z0;contradiction|reflexivity]).
rewrite Z in St;cbn[negb]in St;eapply reached_child;[exact R|exact(St G)]. }
unfold clear_call in E1,J1,Rc.
destruct(call_split _ _ _ _ _ E1 J1)as(body&ls&rt&v&z&jb&En&B&T&Jb&Le).
pose proof(body_is s _ _ body ls rt Yl7w M En ltac:(vm_compute;reflexivity))as ->.
assert(Rb:reached root start Yl7w(set_locals ls(dec_clock s)))by exact(QcK.Ybz _ _ _ _ _ _ _ _ _ Rc(conj eq_refl eq_refl)En).
pose proof(QeoD.erase_paid C(set_locals ls(dec_clock s))z v jb Least M H(proj1(Live _ Rb)) (proj2(Live _ Rb))B Jb)as X;change(room(set_locals ls(dec_clock s)))with(room s)in X.
rewrite(YWm z u T).
assert(St:YA(If row_guard clear_call panLang.Skip)+YA clear_call+10^11<=Qdlv.spare)by(vm_compute;discriminate).
unfold clear_call in*;clear -X Le St;lia.
Qed.
Theorem row_swept s t k:reached root start deletion_row s ->mapped s ->has_heap s ->evaluate(deletion_row,s)=(None,t) ->source_work YA deletion_row s=Some k ->k+C*room t<=Y1t item+C*room s.
Proof.
intros R M H E W.
pose proof E as E0;pose proof W as W0;rewrite row_is in E,W.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&v&z&y&En&B&Q&T&Step&Work).
pose proof(body_is s _ _ body ls rt Yl83 M En ltac:(vm_compute;reflexivity))as ->.
destruct(Work k W)as(j&h&J&Hw&Sum).
assert(Rb:reached root start Yl83(set_locals ls(dec_clock s))).
{ rewrite row_is in R;eapply reached_child;[exact R|eapply bound_run;exact En]. }
pose proof(Item _ _ _ _ Rb M B ltac:(discriminate)J)as Hj.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YdS Yl83 _ z _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hz);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mz.
set(en:=set_var(strlit "s")v(set_locals(locals s)z))in*;change(mapped en)in Mz;change(has_heap en)in Hz;change(room z)with(room en)in R1.
destruct(Yl7u _ _ _ _ _ Q)as[(u&Q1&Q2)|(_&N)];[|contradiction N;reflexivity].
pose proof(YI _ _ _ _ Q1 Mz)as Mu.
destruct row_floor as(_&F1&F2&F3).
destruct(YdS Y4i en u _ F3 Mz Hz Q1 eq_refl)as(R2&Hu).
destruct(YdS Yl81 u y _ F2 Mu Hu Q2 eq_refl)as(R3&_).
rewrite(YWm y t T).
destruct(Yl85 _ _ _ Q1 Logic.I)as(_& [(w&_&Cl0&Cl1)|(Same&Zero)]).
- pose proof(swept_branch en u w Mz Hz)as Sw.
assert(Rbr:reached root start Y4i en).
{ rewrite row_is in R;eapply reached_child;[eapply reached_child;[exact R|exact Step]|apply seq_left_run]. }
destruct(seq_split _ _ _ _ _ _ Q Hw)as[(u' &j1&j2&E1&J1&E2&J2& ->)|(E1&Ne)];[|contradiction Ne;reflexivity].
rewrite Q1 in E1;injection E1 as<-;pose proof(QdW2.step_work u _ _ _ Q2 ltac:(discriminate)J2)as Sj.
pose proof(Sw Rbr Cl0 Cl1 Q1 j1 J1)as Bj.
assert(Tot:k<=YA deletion_row+(item+(1+(j1+j2))))by(rewrite row_is;lia).
assert(Sp:YA deletion_row+(1+YA Yl81)<=1000)by(vm_compute;discriminate).
pose proof(N.mul_le_mono_l _ _ C R1)as U1;pose proof(N.mul_le_mono_l _ _ C R3)as U3.
clear -Bj Sj Tot Sp U1 U3;unfold Y1t;lia.
- assert(P:YdR C en(Seq Y4i Yl81) (1+(YA Y4i+1+YA Yl81))).
{ apply at_seq;[exact(Yyv C en _ _ F3 Mz Hz(Yl87 en Zero))|].
intros u' E' H';rewrite Q1 in E';injection E' as<-;exact(Yyv C u _ _ F2 Mu Hu(QdW2.step_work u)). }
destruct(P _ _ _ Q ltac:(discriminate)Hw)as(X&_);cbn[owed resumes]in X.
assert(k<=YA deletion_row+(item+h))by(rewrite row_is;lia).
unfold Y1t;nia.
Qed.
End Row.
Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem del_loop_swept C item dear cap:QeoD.new_rate<=C ->cap<2^63 ->(forall e,reached QG.entry_call start Yl7w e ->QdU1.cheap_destroys Yl7w e/\ YmjR e) ->YkqE start cap ->YbZ QG.entry_call start Yl83 item ->YbZ QG.entry_call start deletion_row dear ->Ybt C QG.entry_call start YMZ(paid_scan(below(strlit "i")YQz)deletion_row(Y1t item)dear cap).
Proof.
intros Least Small Live Count Item Dear.
destruct YkqC as(_&Stride&Fr).
set(I:=fun st:state 64 HostMemory.HostMemory=>exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YQz=Some(ValWord pos) /\w2n pos<=cap).
assert(Next:forall(s:state 64 HostMemory.HostMemory)j pos u r v,Ya s(strlit "i") (n2w j) ->j<=w2n pos ->eval s YQz=Some(ValWord pos) ->w2n pos<=cap ->eval s(below(strlit "i")YQz)=Some(ValWord v) ->v<>n2w 0 ->evaluate(deletion_row,dec_clock s)=(r,u) ->j<w2n pos/\((r=None \/r=Some Continue) ->Ya u(strlit "i") (n2w(j+1)) /\eval u YQz=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(YkLG s(strlit "i")YQz j pos v Hj Up ltac:(lia)ltac:(lia)G Nz)as Lt;split;[exact Lt|intro Way].
pose proof(YasS _ _ _ Stride(dec_clock s)(n2w j)Hj)as X;rewrite Run in X.
split;[|exact(Yceh(strlit "dcap")deletion_row s u r pos Fr Way Up Run)].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached QG.entry_call start YMZ s ->I s).
{ apply YkpE;[discriminate| |].
- intros q u s R E No;destruct YkqB as((D&Only) &Par&Hit).
pose proof(Ykpl Ykq6 u s q _ D(YN _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc7 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(YkM _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;destruct(dec_child _ _ _ _ _ _ Step)as(v&V& ->).
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YLq _ _ _ _ _ Tab Slot V)as ->.
unfold Ykq8 in E;destruct(seq_child _ _ _ _ _ E)as[(Bad&_)|(_&Run)];[discriminate Bad|].
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists 0,pos.
split;[apply YaS|].
split;[apply N.le_0_l|].
split;[|exact Le].
unfold YQz;apply Ykq0;[discriminate|apply YaS].
- intros s v t r R(j&pos&Hj&Le&Up&Fit)G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run)as(Lt&Go);destruct(Go Way)as(Hj' &Up').
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|exact Fit]]]. }
intros s R Ms Hs;destruct(All s R)as(j0&pos0&Hj0&Le0&Up0&Fit0).
set(inv:=fun(st:state 64 HostMemory.HostMemory)n=>reached QG.entry_call start YMZ st/\mapped st/\ exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YQz=Some(ValWord pos) /\w2n pos<=cap/\n=w2n pos+1-j).
assert(P:YdR C s YMZ(YA YMZ+(YA YMZ+Y1t item)*(w2n pos0+1-j0)+dear)).
{ refine(QdW1.paid_rounds C _ deletion_row inv(Y1t item)dear _(w2n pos0+1-j0)s _ Hs).
2:{ split;[exact R|split;[exact Ms|exists j0,pos0;split;[exact Hj0|split;[exact Le0|split;[exact Up0|split;[exact Fit0|reflexivity]]]]]]. }
intros st n v r u(Rs&Mst&j&pos&Hj&Le&Up&Fit& ->)Hst G Nz Ck Run Nt.
assert(Rb:reached QG.entry_call start deletion_row(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz Ck)]).
destruct(Next st j pos u r v Hj Le Up Fit G Nz Run)as(Lt&Go).
split;[intros k W;exact(Dear _ _ _ k Rb Mst Run Nt W)|split;[|split]].
- intro Rr;exact(YdS deletion_row(dec_clock st)u r(proj1 row_floor)Mst Hst Run Rr).
- intros ->;pose proof(row_end _ _ _ Run Logic.I)as Bad;discriminate Bad.
- intros ->;split;[intros k W;exact(row_swept C Least _ start item Item Live(dec_clock st)u k Rb Mst Hst Run W)|].
destruct(Go(or_introl eq_refl))as(Hj' &Up').
exists(w2n pos+1-(j+1));split;[clear -Lt;lia|split;[eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|exact Ck|exact Run|auto]]|split;[exact(YI _ _ _ _ Run Mst)|]]].
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|split;[exact Fit|reflexivity]]]]. }
intros r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[|exact Y].
assert(Mono:(YA YMZ+Y1t item)*(w2n pos0+1-j0)<=(YA YMZ+Y1t item)*(cap+1))by(apply N.mul_le_mono_l;clear -Fit0;lia).
unfold paid_scan;change(While(below(strlit "i")YQz)deletion_row)with YMZ;clear -X Mono;lia.
Qed.
End Loop.
End QeoI.
Module QeoJ.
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
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Lia.
Import Ast HostMemory.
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
Import QN QT QG QJ Qay.
Import QdPX QdPa QdW1 QdOv QFv Qjq Qfl Qcl Qcn QcR Qej QdOu QdOx QdPO QbM Qhf Qcg Qj2.
Import QdW2 QdW3.
Import QeoI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdW4 Qdkm Qdkl.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)live_row YksU.
Print del_paid_price.
Lemma del_paid_is:paid_scan(below(strlit "i")YQz)deletion_row(Y1t item_price)live_row YksU=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid C:QeoD.new_rate<=C ->YjL YFC YE1 ->YK2 ->covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)QdOv.YMZ del_paid_price).
Proof.
intros Least A B;assert(Dels:covered_starts(fun _ _ s0 k=>YkqE(set_clock k s0)YksU))by(refine(Ya8 _ _ _(Yksr Ycn Yei));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ya8 _ _ _(Yab _ _ Ycn(Yab _ _(Ykry A B) (Yab _ _ Dels(Yab _ _ live_clears(Yab _ _ Qdpb.live_clears QeoH.live_credit)))))).
intros input ctxt s0 k(Facts& (L&_) &Count&Live&Quick&Credit);unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(YBK QG.entry_call(set_clock k s0)Ysn L)as E.
rewrite<-del_paid_is;refine(del_loop_swept _ M C item_price live_row YksU Least _(fun e R=>conj(Quick e R)(Credit e R))Count _ _).
- vm_compute;reflexivity.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl83 rt item_price D Yl8A).
- exact(YlUO _ _ L Live).
Qed.
End QeoJ.
Module QeoK.
Import Base.
Open Scope N_scope.
Definition band_tx_rate:N:=485000000000.
Definition del_paid_price:=QeoJ.del_paid_price.
Lemma enough:QeoD.new_rate<=band_tx_rate.
Proof. vm_compute;discriminate. Qed.
Definition deletions_paid:=QeoJ.deletions_paid band_tx_rate enough.
End QeoK.
Module QeoL.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QdH QagX.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY Qd0 QaN QaA.
Import ast.
Import Qae QagZ Qad QcB QaQ Qaga Qagb Qre Qagc Qah3.
Import Qah4 QcrP QcrR QcrI QcrO QcrL.
Import QcrS QcrH QcrG QdP2 QaA.
Import QdP5 QdH QdP6 Qbn Qmv QaN Qdo Qd0 Qao Qay.
Local Abbreviation row:=Qagc.bloom_log_row.
Local Abbreviation rows:=Qagc.bloom_rows.
Import QdP7 Qu6 QbT Qg3 QrN QBr QdJJ QdKA Qds QdKU QdP1 QRM Qny.
  Definition topics_at_most {F}(s:state 64 F)m:=forall v u n,eval s Ykr4=Some v ->evaluate(Ykr5,set_var(strlit "log")v s)=(None,u) ->eval u Ykr6=Some n ->exists nt,n=ValWord nt/\w2n nt<=m.
Theorem exact_count {F}(s:state 64 F)hp out st pad front data i n:YOy s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->i<n ->YjEi s data n ->Ysq front out(YqO s data i+n2w 16)%w ->topics_at_most s(w2n(Qbv.load_table(memory s)(YqO s data i)16)).
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(YjEn s data i v P I Read)as ->.
set(row:=YqO s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:Qagc.bloom_inv s hp out st pad front a u).
{ refine(Qagc.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(QagX.Y5L 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QcrR.bloom_inv s hp out st pad front a u).
{ refine(QcrR.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QagX.Y5L 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbv.load_table(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(YjEo u row 16 z L Field);unfold Qbv.load_table;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
Lemma few_topics {F}(s:state 64 F)nt m:mapped s ->Ya s(strlit "nt")nt ->Ya s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->QbT.Ybq s Ykr2(4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(Yaaj s(strlit "j")(strlit "nt")Ykr1 nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*YD3 nt)in B.
pose proof(YkTR nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma work_shift p:forall a b,declaration_work p(a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn[declaration_work];try lia;rewrite IHp;lia. Qed.
Definition row_base:=declaration_work Qagc.bloom_log_row(1+(1000000+declaration_work Ykr7(1+(4+4)))).
Theorem YmjU {F}(s:state 64 F)m:mapped s ->topics_at_most s m ->m<=1048576 ->QbT.Ybq s Qagc.bloom_log_row(row_base+1000004*m).
Proof.
intros M Count Small.
assert(Eq:row_base+1000004*m=declaration_work Qagc.bloom_log_row(1+(1000000+declaration_work Ykr7(1+((4+1000004*m)+4))))).
{ unfold row_base;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m)by lia;rewrite(work_shift Ykr7(1+(4+4)) (1000004*m)).
generalize(declaration_work Ykr7(1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m)by lia;rewrite(work_shift Qagc.bloom_log_row(1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work Ykr7(1+((4+1000004*m)+4))).
rewrite whole_row;apply YWZ;intros v V.
apply Yxw;[intros r t j;apply(Ykr8 F);exact M|].
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
unfold k;apply YWZ;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt& -> &Le).
apply Yxw.
- apply(few_topics _ nt);[exact Mu| | |exact Le|exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YI _ _ _ _ Step Mu).
Qed.
Lemma YmjV:row_base+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YOy s hp out st pad front/\ YFF s logs(Ysq front out) /\ YlL s logs=n/\ Ya s(strlit "p")(YmC s logs) /\ Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Definition YmjW {F}(s:state 64 F)hp out st pad front logs n(total m:N):=YOy s hp out st pad front/\ YFF s logs(Ysq front out) /\ YlL s logs=n/\ Ya s(strlit "p")(YmC s logs) /\ Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\ YRU s(YmC s logs)n=total/\m=40000*(total-YRU s(YmC s logs)i).
Lemma YmjX {F}(s:state 64 F)d i n:i<=n ->YRU s d i<=YRU s d n.
Proof.
intro L;replace n with(i+(n-i))by lia;generalize(n-i)as e;intro e;rewrite<-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,YjEj;lia.
Qed.
Lemma YmjY {F}(s t:state 64 F)d n:memory t=memory s ->YRU t d n=YRU s d n.
Proof.
intro E;rewrite<-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!YjEj,IH;unfold YjEh,YqO;rewrite E;reflexivity.
Qed.
Lemma YmjZ {F}(s:state 64 F)hp out st pad front logs n total m:YmjW s hp out st pad front logs n total m ->QbT.Ybq s rows(4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _(4+0+m)_(Ykbu YA(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>YmjW s hp out st pad front logs n total fuel)0 _ m s r t Init E Good k W)_);[|lia].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I&Tot& ->)G NZ Live B Ok h Work.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(YejL x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YejJ in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
pose proof(YmjU(dec_clock x)_(proj1 Setup) (exact_count(dec_clock x)hp out st pad front(YmC x logs)i n Setup P I L Bounds(proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L))res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(YqO(dec_clock x)(YmC x logs)i)with(YqO x(YmC x logs)i)in Row.
pose proof(YjEj x(YmC x logs)i)as Next;unfold YjEh in Next;cbv zeta in Next.
pose proof(YmjX x(YmC x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof YmjV as Base;unfold Qbv.load_table in*.
destruct res as[v|];[pose proof(YfU row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(YkrJ(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
destruct(Y5M x u logs _ Layout Keep)as(LayoutU&_).
assert(Cn:YlL u logs=YlL x logs)by(unfold YlL,Qbv.load_table;rewrite Keep by exact C;reflexivity).
assert(Cp:YmC u logs=YmC x logs)by(unfold YmC,Qbv.load_table;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->YRU u(YmC x logs)j=YRU x(YmC x logs)j).
{ intros j Lj;rewrite<-(N2Nat.id j)in*;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in*;rewrite !YjEj,IH by lia;f_equal.
destruct(Cells(N.of_nat q)ltac:(lia))as(C1&C2&C3);cbv zeta in C2,C3.
unfold YjEh,YqO,Qbv.load_table in*;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-YRU x(YmC x logs)(i+1)));split;[lia|split;[|change(YA(While _ _))with 4;lia]].
unfold YmjW;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybg(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybg(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(YhI(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Nxt.
rewrite B in Nxt;rewrite<-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=YHF(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yb1 F YA clear_bloom 1000000.
Proof.
refine(Ypa F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YHF,loc;open_step;gwalk;try solve[settle|few_bytes].
all:Y0e;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yb1 F YA(panLang.Return(Const(n2w 0)))2.
Proof.
refine(Ypa F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import QcrI.
Lemma count_by_budget {F}(s:state 64 F)logs:64*YlL s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YRU.
generalize(YmC s logs)as d;intro d.
generalize(YlL s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold YjEh;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YOy s hp out st pad front ->Ya s(strlit "logs")logs ->YFF s logs(Ysq front out) ->receipt_budget s logs<=w2n Yy ->QbT.Ybq s(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=118120000000000-2000000).
assert(Q:QbT.Ybq s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yxw;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YRw s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,Ysq front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y5M s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yy)with 2952790016 in Budget.
apply YWZ;intros n Nv p Pv i[= <-].
pose proof(Qb9c.loaded_word _ _ _ _ _(Ybj u _ _(n2w 8)Lu)(Qbv.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9c.loaded_word _ _ _ _ _(Ybj d _ _(n2w 0)Ld)(Qbv.loaded_word _ _)Pv)as PE.
change(p=ValWord(YmC u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YmC u logs))d)).
assert(Init:YmjW head hp out st pad front logs(YlL u logs)(YRU head(YmC u logs)(YlL u logs))(40000*(YRU head(YmC u logs)(YlL u logs)-YRU head(YmC u logs)0))).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold YlL;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(Yxw rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(YmjZ _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(YmjY u head(YmC u logs)(YlL u logs)eq_refl)as Hb;change(YRU u(YmC u logs)(YlL u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QeoL.
Module QeoM.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY.
Import ast.
Import Qae QagZ Qad QcB QaQ Qaga Qagb Qagc Qah3.
Import Qah4 QcrP QcrR QcrI QcrO QcrL.
Import QcrS QcrH QcrG.
Import SiteTracker QJ Qah3 Qah4.
Import QdP4 QeoL QdP5 QbT.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->QbT.Ybq(set_locals ls(dec_clock en))p 118120000000000.
Import QcrI.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YFF s logs(Ysq front buf) ->receipt_budget s logs<=w2n Yy ->lreach(YdV8 g yes no)s YdV7 en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(YkrG s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(YkrH _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb5 en st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- QbT.Ybq ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y5M s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,Ysq front buf a ->Ysq front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y5K in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QeoM.
Module QeoN.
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
Import QN QT QU QQ Qbe Q1M Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdH QagX.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY QaN.
Import ast.
Import Qae QagZ Qad QcB QaQ Qaga Qagb Qagc Qah3 Qah4 QagX Qah2.
Import QcrS Qah5 QcrO QcrI QcrL.
Import QcrT QdP4 QeoM SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YFF s logs(Ysq front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdV7 t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Qe0.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(Qe0.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjFG s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdSq "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(Qe0.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(Qe0.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(Y24(loc "cumulative_gas"),v)=(None,y))by(exact(YdVD _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEt v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybg(strlit "start")(Y24(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybg(strlit "logs")(Y24(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,Ysq front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y5K in Free;rewrite Area by lia;apply W;lia. }
destruct(Y5M s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QeoN.
Module QeoO.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdH.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagY.
Import ast.
Import Qae QagZ Qad QcB QaQ Qaga Qagb Qagc Qah3 Qah4 Qah2 Qah5 Qbf.
Import QXz QcrT QcrO QcrI QcrS QcrL.
Import QdP4 QeoM QeoN SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YFF s logs(Ysq front hp) ->lreach(Yh guestFn_encode_receipt)s YdV7 t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Qe0.YmD _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y5M s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YjEt entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdVF=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdVF;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(YkrG b t(strlit "buf")YdVF _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybj _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybj _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(QsI.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdVG "succeeded")(YdVG "tx_type")YdVH YdVI)head YdV7 t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,Ysq front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y5M s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QeoO.
Module QeoP.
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
Import QN QT QQ QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qkx Qac Qbe.
Import Qdc QdD ProtectedGlobal Qeq.
Import QGc QXz QaQ.
Import QBN QcrV QcrS QcrO.
Import Qcra QdP3 QeoO QeoM.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->YkB(YlB(w2n out+96))s ->YdUb s out ->reached Yb9 s(Yh guestFn_encode_receipt)en ->YjFl en ->forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->QbT.Ybq t(Yh guestFn_logs_bloom)118120000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdVe s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdVd s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YkrF en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QeoP.
Module QeoQ.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.
Import Qay Qao Qdc QPM QaP QaX QWA QbY QET QOD QhA Qkb QzZ QaH Qap QfF Qqh Qa9 QvP Qh5 QUY Qsj QlT Qyj QFF Qas5 QaQ QiF Qef Qnj Qha QgV Qaem Qow QhI Qdx QbBh QahY ProtectedGlobal QBN Qcs7 QbF Qac QaT Qas Qat Qhl Qnu Qab Q1K Q92 Qby ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QU Qcqq Qcqr Qcqs Qcqt Qcqu Qcqw Qcqx Qcqy Qcr0 Qcr1 Qcr2 Qcr3 Qcr4 Qcr5 Qcr6 Qcr8 Qcr9 QcrA QcrE Q82 Qcrn Qcro.
Import QN QT QG QQ QJ QaM Q7S Qcqz.
Import Basic HostMemory.
Import Qcn Qfl QcR Qej IRBackCapBuilderShift.
Import QdOz QeoP QdpH QdPM QdOx Qe4 Quq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Import QdpI QdqV Qao QcrI QcrO QBN.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match Ym4(Yjj receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YA enc+(Ylce+rest_price).
Lemma receipt_computed:Ym4(Yjj receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->QbT.Ybq t(Yh guestFn_logs_bloom)118120000000000) ->YbZ enc en rest rest_price.
Proof.
intro Bloom;refine(YWd enc en _ 2(YBK enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply Ydr,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YFF en logs safe ->YbZ enc en rest rest_price ->QbT.Ybq en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Ylcf(strlit "bound")One(strlit "logs_encoded_bound")_ rest Ylce rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y5M en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YhxH entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YjEt entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YI _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:YjL enc receipt_price.
Proof.
refine(Ya8 _ _ _(Yab _ _ Ycn(Ykrc Ycn Yei)));intros input ctxt s0 k(Facts&Callers).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdVe caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QeoQ.
Module QeoR.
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
Import Qgr QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl Qj2 Qyl QaP QbM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwb QJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qzw.
Import Qwc QjS QlB QeC FrameIterationWork.
Import QAt.
Import Qhf Qkw Qds QBB Qfo Qcg.
Import words.
Import QBL QpU Qhc Q7h QdaF QdMN.
  Import QdjW QdjU.
Definition lean_rate:N:=485000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YtU root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q; [destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YAs root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->YdR lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YU2 lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition direct_digits:=least(known(YbL nil)sharp_rows) (known(fst YRy) (snd YRy)).
Definition direct_cost:=Eval vm_compute in tier lean_rate direct_digits no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_paid:N:=Eval vm_compute in match direct_cost with Some n=>n|None=>0 end.
Print modexp_paid.
Lemma direct_exp {F} root(start:state 64 F):Ybt lean_rate root start(Yh guestFn_pre_modexp)modexp_paid.
Proof.
refine(grown_paid root start direct_digits _ _ _ _).
- apply least_holds;[exact(Yhp root start[] (List.Forall_nil _))|]. apply fine_rows;apply known_ok;exact(proj1(YlEb F))||exact(proj2(YlEb F)).
- vm_compute;reflexivity.
Qed.
End QeoR.
Module QeoS.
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
Import Qwa Qbh4 QA1 QbjZ Qas Qcs Qap Qa2 Qby Qup Qmv Qwr QJs Qab QT QJ QcQb QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQc QN QaT.
Import words alignment.
Import QcQb QT Qcs Qap QJ QN Qby.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qdl QbF Qbe QiN QN QT QJ QaM Qdc QaX Qaw QhI QbY Qab Qat QfS Qa9.
Import Qhl ProtectedGlobal.
Import Qap QaT.
Import panSem.
Import Qas QT QJ Qab QN QaT Qap Qa9 Qat QbaY Qaw.
Import panProps.
Import QcQb QcQc QbM9 QiN Qbh3 QbXh Qbsw Qbh4 Qup Qas QT Q7l Qcs Qap QJ Qab Q9o QN Qa2 Qby QjJ Qcp4 Qcp2.
Import SiteTracker QbRb Qwa.
Import Qcp2 QaQ Qap QRk QF4 Qe0 QtL Qab.
Import QP2 QhD QAJ Qup QdKv Qbu Qa3 QaP QaH Qbp.
Import QrL Qcn QcR Qej Qfl Qpx QN QT QJ QbX Qcy Qaw Qb6 QeW QsG QbL SiteTracker FrameIterationWork.
Import QdLd QbF QFh.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdBo QdM5 QrL QcZ.
Theorem Ymja:YmP Yjy(Yh guestFn_state_restore)QFh.YIf.
Proof.
refine(QdLd.budget_inside_late 2 _ _ _ _).
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&_) (result&last&Top&_&Ztime)fin LF.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts,Meter;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Bs.
destruct(Yfa(set_clock k s0)M Bs(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(evaluate(Yjy,fin))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YjxC input ctxt s0 k 0 fin D(Y5F _ 0 Meter)U1 P1 LF Late)as(Live&_).
intros x rx t w Path Mx.
exact(QdM5.live_entry_credit x x Mx(Live x Path)eq_refl rx t w).
Qed.
Eval vm_compute in QFh.YIf.
End QeoS.
Module QeoT.
  Import Qby QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU ProtectedGlobal Qav.
Import Parameters.
Import QG QbW Qak Qaj QY QgW QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qd7 QfF Qgk Qdg Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QcT QiB QgE Qa2 Qa7 Qg6 Qbe Qha.
Import Qf0 QgI QgM QzZ QBz Qww.
Import Q8P QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas Qav Qat Qby QN QT QJ QU QG QY QaX QaT Qab QbX QtT Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QtT QN QT QJ QU QG QY QaT Qab QNI QYN Qb1F QlT Qxd Qg6 Qd7 QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QcT QaH QG Qak Qaj.
Import asm.
Import panLang.
Import Qaf QU QiB QgE QbX QaM Qaj Qd7 QbW QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbW Qaj.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbW.
Import Qaq QbX.
Import QcT Qg6.
Import QBz.
Import Q8P Q5r Qby QN QT QJ Qaf QU QG Qaj QY QaX QaT Qab Qat QtT Qd7 QfF Qgk Qas QgE.
Import ffi.
Import QY QaX QaT.
Import Qab Qat.
Import QKL QNI.
Import Qas.
Import Qav Qaq QcT QaH Qak QiB QgE QbX QaM Qaj Qd7 QbW QN QT QJ Qaf QU QG Qb1H QcD7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU QgE QbW Qaf.
Import Parameters.
Import QaX Qaq.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import QcT Qg6.
Import Qgk.
Import QBz.
Import Qd7 Q8P Q5r QY.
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
Import Qt5 Qr5 QG QU Qab Qh5 Qas QN QT Qd7 QaX QkY QJ Qaf.
Import Qg2 QtU Qg6 Qpy QY.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QcT QaH QG Qak Qaj.
Import asm.
Import Qaf QU QiB QgE QaM Qd7 QaX Qa2 Qa7 Qg6 Qaj Qbe QbX.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qgr QmN.
Import QaN5 QT QN Qa3.
Import QY QJ QaH QeG Qa2.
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
Import QAw QN QT QU.
Import FrameIterationWork QeG QgE.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaj Qab QaH Qaf QG.
Import SourceSemantics.
Import Qak Qaq QbX.
Import list.
Import Parameters.
Import QG QfF Qap QaH.
Import QiB Qdx Qaq QY QAR Qd7 QcTJ Qa2 QU QeW QcoQ QcTN QcoR QcyL Qg6 QaX QZg QGP.
Import QecW SiteTracker QF4 QFr Qe0 QTR Qcl6 Qdg QbW QcT Qav QN QJ.
Import Qd1g.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition prep_mark(p:prog 64):bool:=match p with|If _(DecCall _ _ f[] (Dec _ _ _(Dec _ _ _(panLang.Call(Some(_,Some(_,_)))_ _))))_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Lemma Ymjb:Yq5 prep_mark after_open_site.
Proof. unfold Yq5;vm_compute;repeat split;reflexivity. Qed.
Fixpoint leaves(p:prog 64):bool:=match p with|Raise _ _=>true|panLang.Return _=>true|Seq a b=>leaves a||leaves b|If _ a b=>leaves a&&leaves b|_=>false end.
Lemma leaves_sound {F} p:leaves p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;intro L;try discriminate L;intros s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:A;[discriminate E|].
apply orb_true_iff in L as[L|L];[exact(IHp1 L _ _ A)|exact(IHp2 L _ _ E)].
- apply andb_true_iff in L as(L1&L2).
destruct(eval s e)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(IHp1 L1 _ _ E)|exact(IHp2 L2 _ _ E)].
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
- repeat(let x:=lazymatch type of E with context[match ?x with _=>_ end]=>x end in destruct x);discriminate E.
Qed.
Definition Ymjc:=match Yle with Seq a _=>a|_=>panLang.Skip end.
Definition Ymjd:=match Yle with Seq _ b=>b|_=>panLang.Skip end.
Definition Ymje:=match Ymjc with If g _ _=>g|_=>Const(n2w 0)end.
Definition Ymjf:=match Ymjc with If _ a _=>a|_=>panLang.Skip end.
Example handler_shape:Yle=Seq Ymjc Ymjd/\Ymjc=If Ymje Ymjf panLang.Skip/\leaves Ymjf=true/\ excludes_site Yiuk restore_free Ymjc=true.
Proof. split;[reflexivity|split;[reflexivity|split;vm_compute;reflexivity]]. Qed.
Definition Ymjg:=match Ymjd with Seq a _=>a|_=>panLang.Skip end.
Definition Ymjh:=match Ymjd with Seq _ b=>b|_=>panLang.Skip end.
Example tail_shape:Ymjd=Seq Ymjg Ymjh/\excludes_site Yiuk restore_free Ymjh=true/\ (exists a d,Ymjg=panLang.Call d(strlit "state_restore")a/\match d with Some(_,Some _)=>False|_=>True end).
Proof. split;[reflexivity|split;[vm_compute;reflexivity|]]. do 2 eexists;split;[reflexivity|exact Logic.I]. Qed.
Lemma Ymji {F}(h w:state 64 F):evaluate(Ymjc,h)=(None,w) ->w=h.
Proof.
intro E;destruct handler_shape as(_&S&Lv&_);rewrite S,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval h Ymje)as[[[v]| |]|];try discriminate E.
destruct(negb _)in E;[exfalso;exact(leaves_sound _ Lv _ _ E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma Ymjj {F}(h u:state 64 F)q:code h=Yi ->lreach Yle h q u ->Yiuk q=true ->u=h.
Proof.
intros C R Mk;destruct handler_shape as(S&_&_&Ex);destruct tail_shape as(T&Er& (a&d&Q&Pl)).
rewrite S in R.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)R)as[(-> &_)|[Rl|(w&Ev&_&Rr)]];[discriminate Mk| |].
{ exfalso;pose proof(YaR _ _ Yiul _ _ _ _ C Ex(Y8 _ _ _ _ Rl));congruence. }
apply Ymji in Ev;subst w;rewrite T in Rr.
destruct(tseq _ _ _ _ _ _ _(lr0 _ _)Rr)as[(-> &_)|[Rl|(w&Ev&Rq&Rx)]];[discriminate Mk| |].
2:{ exfalso;pose proof(YaR _ _ Yiul _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Ev)C)Er(Y8 _ _ _ _ Rx));congruence. }
rewrite Q in Rl;destruct(lreach_first _ _ _ _ Rl)as[(_& ->)|(p&x&Edge&_)];[reflexivity|].
exfalso;inversion Edge;subst;exact Pl.
Qed.
Example prep_scope:forallb(YaD(fun _=>false)restore_free)(functions guestAst)=true/\ excludes_site(fun _=>false)restore_free preparation=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition restore_body_mark(p:prog 64):=match p with|Seq(While(Cmp _(Var Local k)(Var Global m))_)_=>bool_decide(k=strlit "snap" /\m=strlit "journal_n") |_=>false end.
Local Definition restore_fn(f:funname):=bool_decide(f=strlit "state_restore").
Local Example restore_origin:List.forallb(Yrq restore_body_mark restore_fn)(functions guestAst)=true/\ List.forallb(YaD(Yiw restore_body_mark(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw restore_body_mark(fun _=>false))(fun _=>true)preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ymjk {F}(p x:state 64 F):code p=Yi ->reached preparation p(Yh guestFn_state_restore)x ->exists depth finish h exn,reached preparation p Ya4 depth/\Yx depth=Yx p/\ evaluate(Ya4,depth)=(Some(Exception(strlit "EvmErr")exn),finish) /\ reached preparation p Yle h/\Yj h=Yj finish/\Yj x=Yj h.
Proof.
intros C R;destruct restore_origin as(D&P0&P1);destruct prep_scope as(Cl&Cr).
destruct(Ygm _ _ _ D P0 preparation p x _ C P1 eq_refl R eq_refl)as(q&u&At&_& [Bad|(f&args&ls&rt&Fn&Here&_& ->)]);[discriminate Bad|].
unfold restore_fn in Fn;apply bool_decide_spec in Fn;subst f.
assert(Mk:Yiuk q=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YMt _ _ _ _ _ _ Yiul Cl Cr C At Mk)as Rl.
clear R At Here;rewrite(proj1 prep_shape)in Rl.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)Rl)as[(-> &_)|(w&G&_&Ra)];[discriminate Mk|].
pose proof(branch_run YbAY YbAc panLang.Skip p w G)as Branch.
destruct(negb _)eqn:Sel;[|destruct(lreach_first _ _ _ _ Ra)as[(-> &_)|(? & ? &Bad&_)];[discriminate Mk|inversion Bad]].
assert(Arm:reached preparation p YbAc p)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
unfold YbAc in Ra.
destruct(tdec _ _ _ _ _ _ _ _ _ _(lr0 _ _)Ra)as[(-> &_)|(b&ls1&rt1&val&mid&En&Ev&Sh&L1&Rb)];[discriminate Mk|].
assert(Mem:Yx mid=Yx p).
{ destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl(set_locals ls1(dec_clock p))mid _ C Ev). }
pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cm;change(code mid=code p)in Cm.
pose proof(reached_trans _ _ _ _ _ _ Arm(Y8 _ _ _ _ L1))as At1.
unfold YbAb in Rb.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rb)as[(-> &_)|(v1&_&L2&Rc)];[discriminate Mk|].
pose proof(reached_trans _ _ _ _ _ _ At1(Y8 _ _ _ _ L2))as At2.
unfold YbAa in Rc.
destruct(tdecl _ _ _ _ _ _ _ _ _(lr0 _ _)Rc)as[(-> &_)|(v2&_&L3&Rd)];[discriminate Mk|].
pose proof(reached_trans _ _ _ _ _ _ At2(Y8 _ _ _ _ L3))as At3.
clear At1 At2 L1 L2 L3 Rb Rc.
unfold YLZ in Rd,At3.
destruct(lreach_first _ _ _ _ Rd)as[(-> &_)|(q1&h&Edge&Rh)];[discriminate Mk|].
pose proof(reached_child _ _ _ _ _ _ At3(Ys6 _ _ _ _ Edge))as Ah.
inversion Edge;subst.
lazymatch goal with En:entry_call _ _ _ ?bd _ _,Ex:evaluate(?bd,_)=(Some(Exception _ ?e),?fin) |- _=>rename En into Enter;rename Ex into Raised;set(finish:=fin)in*;set(ex:=e)in*end.
pose proof Enter as(vs2&_&Look2&_).
assert(Fn2:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
lazymatch type of Look2 with lookup_code(code ?st)_ _=_=>assert(C3:code st=Yi)by exact(eq_trans Cm C);pose proof(Yal st _ _ _ _ _ _ _ _ C3 Fn2 Look2)as Eb end.
subst.
lazymatch type of Rh with lreach _ ?hh _ _=>assert(Ch:code hh=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Raised)C3)end.
pose proof(Ymjj _ _ _ Ch Rh Mk)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At3 ltac:(split;reflexivity)Enter)as Ad.
do 3 eexists;exists ex;split;[exact Ad|split;[exact Mem|split;[exact Raised|split;[exact Ah|split;reflexivity]]]].
Qed.
Section Opening.
Context {F:Type} (start sys:state 64 F) (C0:code start=Yi) (Top:reached QG.entry_call start Yae sys).
Theorem Ymjl(p:state 64 F):reached Yae sys preparation p ->exists o ls rt child t msg,reached Yae sys YaA p/\reached YaA p preparation p/\ reached Yae sys root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\ exists en site w lw,reached Yae sys Ycq en/\Ya en(strlit "msg")msg/\Yx o=Yx en/\ List.In site[YfG;Ysd(strlit "process_message")] /\reached Yae sys site w/\ Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycq en/\reached Ycq en YaA p.
Proof.
intros At;pose proof(sys_code start sys C0 Top)as C.
assert(Rp:reached Yae sys YQY p).
{ destruct(Yl1K start sys C0 Top prep_mark after_open_site p preparation Ymjb At eq_refl eq_refl)as(u&Ru&Edge).
assert(E1:u=p).
{ unfold after_open_site in Edge;inversion Edge;subst;try reflexivity.
all:exfalso;lazymatch goal with Eb:prepared=preparation|- _=>pose proof(f_equal prep_mark Eb)as Bad;vm_compute in Bad;discriminate Bad end. }
subst u.
destruct(Yl1K start sys C0 Top YbNj YQY p after_open_site(proj1(proj2 preparation_origins))Ru eq_refl eq_refl)as(v&Rv&Next).
assert(E2:p=v).
{ inversion Next as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst v;exact Rv. }
assert(PP:reached YaA p preparation p).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(Ct:YQY=YaA)by(rewrite(proj1 child_tail_shapes);reflexivity).
destruct(Yl1K start sys C0 Top YbNk root_open p YQY(proj2(proj2 preparation_origins))Rp eq_refl eq_refl)as(o&Ro&Edge).
assert(OP:reached root_open o YaA p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YN _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(YedH o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbNk YQY=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(YfI v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yf3,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(YlrG start sys C0 Top o msg Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(YlrE _ _ _ _ _ sys en process_callers C Ren eq_refl(Yl1J start sys C0 Top _))as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact PP|]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(reached_trans _ _ _ _ _ _ EO OP))))))))).
Qed.
End Opening.
Definition Ymjm(start p:state 64 HostMemory.HostMemory)msg:=exists o ls rt child t w lw,reached QG.entry_call start root_open o/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\ Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yx o=Yx(set_locals lw(dec_clock w)) /\ reached YfG w Ycq(set_locals lw(dec_clock w)) /\ reached Ycq(set_locals lw(dec_clock w))YaA p/\ reached QG.entry_call start YfG w.
Theorem Ymjn(start sys p:state 64 HostMemory.HostMemory):code start=Yi ->reached QG.entry_call start Yae sys ->reached Yae sys preparation p ->reached QG.entry_call start YaA p/\reached YaA p preparation p/\ exists msg,Ymjm start p msg \/exists child,YjdH start p msg child.
Proof.
intros C Top At.
pose proof(YN _ _ C _ _ Top)as Cs.
destruct(Ymjl start sys C Top p At)as(o&ls&rt&child&t&msg&Rp&PP&Ro&Ent&Run&Ep&Msg&en&site&w&lw&Ren&Men&Gen&In&Rw&Mw&Een&WPen&EP).
assert(Up:forall q u,reached Yae sys q u ->reached QG.entry_call start q u)by(intros q u R;exact(reached_trans _ _ _ _ _ _ Top R)).
split;[exact(Up _ _ Rp)|split;[exact PP|exists msg]].
destruct In as[<-|[<-|[]]].
- left;exists o,ls,rt,child,t,w,lw;rewrite<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(Up _ _ Rw))))))))))).
- right;exists child.
destruct(Yl1L start sys C Top _ _ _ _ w ordinary_route_checked Rw eq_refl)as(e&Re&Route).
destruct(YlrE _ _ _ _ _ sys e route_callers Cs Re eq_refl(Yl1J start sys C Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Yl1Q start sys C Top sc Rc)|].
exists o,ls,rt,t,w,lw,sc,els;rewrite<-Ee,<-Een.
exact(conj(Up _ _ Ro)(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen(conj EP(conj(Up _ _ Rc)(conj Enter Route)))))))))))).
Qed.
End QeoT.
Module QeoU.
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
Import Qat Qa9 QaQ QaM QJ Qab QQ Qak QvP Qh5.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import SourceSemantics.
Import Qsj QlT Qyj QFF QaW QSB QvG.
Import Lia.
Import Ast HostMemory.
Import QG QN QQ QaM QcJ Qak QJ Qab Qsj Q8z QJ3 QDo QvG QtW QeW.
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
Import Qby QaQ QdO QG QaT Qat Qas Qab ProtectedGlobal QaM QFu QET Qh5 Qb3J SiteTracker QbX Qr5 QvP Qmv QRa QAi QS7 QkY QTV Qb3r QcGn Q4J Qavb Qavn Qa9 QhA Qdc QhI QfS QWx QiZ QcGX Qs9 QaP.
Import QaX QWA QPM Qb1J QaW QdOu QdOv QdOt QdOy QdOx QjS Qfl Qak QbY QdPb QdSd QT QQ QN QbM Qay QJ QeQ QaN Qcz Qcg Qff QdPO Qhj Qao.
Import QdcF QdW5 QhT QGP QdbW QdaH Qck QaH QfF Qa6f QN QeoT.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
  Definition start_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f[]) (Seq(panLang.Call _ _ _)_)=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition Ymjo(p:prog 64):bool:=if prep_mark p then true else start_mark p.
Lemma Ymjp:Ye1 prep_mark QG.entry_call=[preparation] /\Ye1 start_mark QG.entry_call=[Ycj] /\ prep_mark Ycj=false/\prep_mark preparation=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Ymjq c l p:=exit_price(YJX[]c)c(Ybh l)p.
Fixpoint way_rows c(l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with[]=>Some l|f::fs=>match FLOOKUP Yi f with Some(_,(p,_))=>match Ymjq c l p with Some n=>way_rows c((f,n)::l)fs|None=>None end|None=>None end end.
Definition undo_row:mlstring*N:=(strlit "state_restore",QFh.YIf).
Definition pair_row:mlstring*N:=(strlit "pre_alt_bn128_pairing_check",QekC.tight_wrapper_price).
Definition Ymjr:=List.map strlit["run_precompile";"frame_prologue";"frame_start"].
  Definition Ymjs(l:list(mlstring*N)):=List.filter(fun a=>negb(bool_decide(fst a=strlit "state_restore")))l.
Definition prep_quote base seed:=Ymjq(Yjj(undo_row::base)) (Ymjs seed)preparation.
Lemma Ymjt g m l f:Ybh((g,m)::l)f=if bool_decide(g=f)then Some m else Ybh l f.
Proof. unfold Ybh;cbn[List.find fst];destruct(bool_decide(g=f));reflexivity. Qed.
Lemma Ymju g m l:Ymjs((g,m)::l)=if bool_decide(g=strlit "state_restore")then Ymjs l else(g,m)::Ymjs l.
Proof. unfold Ymjs;cbn[List.filter fst];destruct(bool_decide(g=strlit "state_restore"));reflexivity. Qed.
Lemma Ymjv l f n:Ybh(Ymjs l)f=Some n ->Ybh l f=Some n.
Proof.
induction l as[|[g m]l IH];[trivial|].
rewrite Ymju,Ymjt;destruct(bool_decide(g=strlit "state_restore"))eqn:G.
- intro Q;destruct(bool_decide(g=f))eqn:H;[exfalso|exact(IH Q)].
apply bool_decide_spec in H,G;subst f g;clear IH;induction l as[|[g m0]l IH];[discriminate Q|].
rewrite Ymju in Q;destruct(bool_decide(g=strlit "state_restore"))eqn:G;[exact(IH Q)|].
rewrite Ymjt,G in Q;exact(IH Q).
- rewrite Ymjt;destruct(bool_decide(g=f));[trivial|exact IH].
Qed.
Definition Ymjw base seed:=match way_rows(Yjj(pair_row::base))seed Ymjr with Some l=>Ymjq(Yjj(pair_row::base))l start_call|None=>None end.
Definition Ymjx base seed:=plus(Some 1) (plus(Ymjw base seed) (Ymjq(Yjj base)seed Yqq)).
Definition Ymjy a b base seed:=Qdqf.deep_quote Ymjo(fun p=>if prep_mark p then a else b) (YJX[] (Yjj base)) (Yjj base) (Ybh seed)400%nat Ycq.
Section Row.
Context {F:Type} (C:N).
Local Opaque exit_price YJX Ybh Yjj.
Theorem Ymjz root(start:state 64 F)c names:Yhi root start c ->forall l m,YcM C root start(Ybh l) ->way_rows c l names=Some m ->YcM C root start(Ybh m).
Proof.
intros E;induction names as[|f fs IH];intros l m R Q;cbn[way_rows]in Q;[injection Q as<-;exact R|].
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate Q].
destruct(Ymjq c l p)as[n|]eqn:W;[|discriminate Q].
refine(IH _ _(Ywp C root start l f n R _)Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as<- <- <-.
exact(YlJW _ c(Ybh l)C root start(YUx root start[]c E(List.Forall_nil _))E R p n W).
Qed.
Lemma Ymk0 root(start:state 64 F)c l p n:Yhi root start c ->YcM C root start(Ybh l) ->Ymjq c l p=Some n ->Ybt C root start p n.
Proof. intros E R W;exact(YlJW _ c(Ybh l)C root start(YUx root start[]c E(List.Forall_nil _))E R p n W). Qed.
Lemma Ymk1 root(start:state 64 F)q z r:reached root start q z ->YcM C root start r ->YcM C q z r.
Proof. intros At R f ps p sh n D Q;exact(YlS _ _ _ _ _ _ _ At(R f ps p sh n D Q)). Qed.
Lemma Ymk2 root(start:state 64 F)q z base:reached root start q z ->List.Forall(YaW root start)base ->List.Forall(YaW q z)base.
Proof. intros At G;refine(List.Forall_impl _ _ G);intros a;exact(YktB _ _ _ _ At a). Qed.
Lemma Ymk3(s:state 64 F)p q a b:mapped s ->has_heap s ->YdR C s p a -> (forall u,evaluate(p,s)=(None,u) ->mapped u ->has_heap u ->YdR C u q b) ->YdR C s(Seq p q) (1+(a+b)).
Proof.
intros M H P Q.
intros r t k E Nt W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:El;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(P _ _ _ El Nt J)as(X&Y);injection W as<-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ El ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(YI _ _ _ _ El M) (Y eq_refl)_ _ _ E Nt Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma launch_pairs(s:state 64 F):panSem.code s=Yi -> (forall en,reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->pairs_ok(Yh guestFn_frame_start)en) ->forall u,reached start_call s Ylw u ->frame_values u.
Proof.
intros C0 All u R.
destruct(reached_first_step _ _ _ _ R)as[(Bad&_)|(p1&s1&Edge&Rest)];[discriminate Bad|].
assert(Path:reached Ycj s p1 s1)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge]).
unfold start_call in Edge;inversion Edge;subst.
lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&_&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C0 Fn Look)as ->.
exact(All _ Path eq_refl u Rest).
Qed.
Theorem Ymk4 base seed a b n root(x:state 64 F):panSem.code x=Yi -> (forall p u q,reached root x q u ->List.In q(Ye1 p QG.entry_call) \/p q=false) ->List.Forall(YaW root x)base ->YcM C root x(Ybh seed) -> (forall p,reached root x preparation p ->YbZ preparation p(Yh guestFn_state_restore)QFh.YIf) -> (forall s en,reached root x Ycj s ->reached Ycj s(Yh guestFn_frame_start)en ->Yj en=Yj s ->pairs_ok(Yh guestFn_frame_start)en) ->prep_quote base seed=Some a ->Ymjx base seed=Some b ->Ymjy a b base seed=Some n ->Ybt C root x Ycq n.
Proof.
intros C0 Sel G R Undo Pairs Qa Qb Q.
pose proof(YBK root x base G)as E.
refine(Qdqf.deep_quote_ok Ymjo _ _ _(Ybh seed)400%nat C root x(YUx root x[] (Yjj base)E(List.Forall_nil _))E R _ Ycq n Q).
intros p Mk s Rs Ms Hs;destruct Ymjp as(S1&S2&N1&Y1);unfold Ymjo in Mk.
destruct(prep_mark p)eqn:Mp.
- destruct(Sel prep_mark s p Rs)as[In|No];[|congruence].
rewrite S1 in In;destruct In as[<-|[]].
assert(Gs:List.Forall(YaW preparation s) (undo_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ Rs G)].
intros ps q sh D;cbn[fst undo_row]in D.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-;exact(Undo s Rs). }
exact(Ymk0 preparation s _(Ymjs seed)preparation a(YBK _ _ _ Gs) (fun f ps p sh n D Q=>Ymk1 _ _ _ _ _ Rs R f ps p sh n D(Ymjv seed f n Q))Qa s(reached_root _ _)Ms Hs).
- destruct(Sel start_mark s p Rs)as[In|No];[|congruence].
rewrite S2 in In;destruct In as[<-|[]].
unfold Ymjx in Qb;apply plus_some in Qb as(one&rest& [= <-] &Qb& ->);apply plus_some in Qb as(f&d&Qf&Qd& ->).
change Ycj with(Seq start_call Yqq).
refine(Ymk3 s start_call Yqq f d Ms Hs _ _).
+assert(Cs:panSem.code s=Yi)by exact(proj1 Ms).
assert(As:reached root x start_call s)by(eapply reached_child;[exact Rs|apply seq_left_run]).
assert(Gs:List.Forall(YaW start_call s) (pair_row::base)).
{ apply List.Forall_cons;[|exact(Ymk2 _ _ _ _ _ As G)].
intros ps q sh D;cbn[fst pair_row]in D.
assert(Fn:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as<- <- <-.
intros u r t k Hu Mu;exact(QekC.tight_pairs_work start_call s u Hu Mu(launch_pairs s Cs(fun en=>Pairs s en Rs)u Hu)r t k). }
pose proof(YBK _ _ _ Gs)as Es.
unfold Ymjw in Qf;destruct(way_rows _ seed Ymjr)as[l|]eqn:Ql;[|discriminate Qf].
pose proof(Ymjz start_call s _ Ymjr Es seed l(Ymk1 _ _ _ _ _ As R)Ql)as Rl.
exact(Ymk0 start_call s _ l start_call f Es Rl Qf s(reached_root _ _)Ms Hs).
+intros u Ev Mu Hu.
assert(Au:reached root x Yqq u)by(eapply reached_child;[exact Rs|exact(seq_right_run _ _ _ _ Ev)]).
exact(Ymk0 root x _ seed Yqq d E R Qd u Au Mu Hu).
Qed.
End Row.
End QeoU.
Module QeoV.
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
Import Qao QJ Qcg Qff QdPO Qvu.
Open Scope N_scope.
Section Prefix.
Variable fuel:nat.
Variables(charge:N) (plain:prog 64->option N) (prices rate:mlstring->option N).
Fixpoint stop_at(d:nat) (p:prog 64):prog 64:=match d with|O=>p|S i=>match p with Dec _ _ _ q|Seq _ q|DecCall _ _ _ _ q=>stop_at i q|_=>p end end.
Fixpoint Yb4d(d:nat) (p:prog 64):option N:=match d with|O=>Some charge|S i=>match p with|Seq a b=>plus(Some 1) (plus(row_quote plain prices rate fuel a) (Yb4d i b)) |Dec _ _ _ b=>plus(Some(YA p)) (Yb4d i b) |DecCall key sh f args b=>plus(Some(YA p)) (plus(match YkUu prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (Yb4d i b)) |_=>None end end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:YcM C root start rate.
Theorem prefix_ok d:forall p n,Yb4d d p=Some n ->Ybt C root start(stop_at d p)charge ->Ybt C root start p n.
Proof.
induction d as[|i IH];intros p n Q Tail.
{ injection Q as<-;exact Tail. }
destruct p;cbn[Yb4d]in Q;try discriminate Q.
- apply plus_some in Q as(x&y& [= <-] &Q& ->);exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q Tail)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
exact(paid_seq C _ _ _ _ _ _(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel _ _ Qa) (IH _ _ Qb Tail)).
- apply plus_some in Q as(x&y& [= <-] &Q& ->);apply plus_some in Q as(a&b&Qa&Qb& ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+injection Qa as<-;exact(YkUt C _ _ _ _ _ _ _ _ _(YYt C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb Tail)).
+unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(Qvu.YkUx C root start _ _ _ _ _ a b _ Fl(IH _ _ Qb Tail));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Prefix.
End QeoV.
Module QeoW.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdTi Qdya.
Theorem delta_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->lower+1<=clock z ->outer_delta sys z.
Proof.
intros D start U P Scans sys z Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(builder_directory_floor out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Limit&Floor&Dir& (owns&Tabs&Cover) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(delta_from_directory sys z1 bs tx msg fence first owns h0 outer sources Limit Floor Tabs Dir).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_delta:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->outer_delta sys z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(delta_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At) (N.le_add_l _ _)).
Qed.
End Facts.
End QeoW.
Module QeoX.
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
Import QT QN QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QN QJ QQ QbU Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb Qad Qae QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG Qae.
Import HostMemory.
Import QaQ Qcv Qab QbU Qad QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaR Qa0 QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s QJG Qa9 Qae QaL QrC QPV QXS Qcz Qet.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QJG QaL Qad QdPy QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdB Qdya QdPz Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b/\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\Yan b tx 16 acc/\Yan b acc 24 c/\w2n c<=2097152/\ room b+160+128*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(Ycw c sys)(Ycw c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken(sys b:S)bs tx msg fence first owns:(forall h,Yn sys h ->w2n h<=w2n tx) ->Yb7 b tx ->Y7 b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp&old&fresh&warm&Hp&_&Top&_&_&_&_&_&_&Ts&_&Fresh&_& (Rdy&_) &_).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(YA2 _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r&Ir&Sr&_&Width).
change(Yan b tx 16(Yo r))in Sr.
assert(Floor:w2n tx+72<=w2n(Yo r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr&_).
destruct(single_entries b hp r Rr)as(c&Cc&Dc&Le).
exists tx,(Yo r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Width Rr Cc)as End.
unfold room,YoG,Yn in*;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YkMx start lower ->forall sys inc(b:S),reached QG.entry_call start Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
destruct(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work))as(tx&log&buf&cell0&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&hp0&registry&oldRegions&private&Inner&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limit&Name&_&_&Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc(b:S),reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_taken sys b).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys inc b Root Route Build Frame.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0(k+1)0 D Scans(Ycw 1 sys)(Ycw 1 inc)(Ycw 1 b) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ Route) (Yg3 1 _ _ _ _ Build)Frame(N.le_add_l _ _))).
Qed.
End Facts.
End QeoX.
Module QeoY.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QNZ QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Quc Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QdTm Qdgm QdgZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNZ QeN SiteTracker QrC.
Import QdjP QdjQ QdvJ QdvK QdvL.
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem Ymk5 sys0(s:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YhQ s ->builder_rows(lower+1+1)s.
Proof.
intros Root0 At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Time:lower+1+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(sys_builder_origin sys0 s(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
exact(Ylj5 input ctxt s0 k sys out inc b fh packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Facts hd Rs ww rr vv Gg Nz Ck Ev Cont ltac:(lia)).
Qed.
End At.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem system_rows:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YhQ s ->builder_rows 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys s Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(builder_rows_clock 2 s(Ymk5 input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 s) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At))).
Qed.
End Facts.
End QeoY.
Module QeoZ.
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
Import QU QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QCZ QdjP QdvQ Qdw5 Qdlx QdvW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Local Opaque least_rate.
Definition low_price m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((account_row_price+YA account_loop+(YA account_loop+row_fee)*m)+tail))))).
Local Opaque row_fee account_row_price.
Theorem low_counted {F}(C:N)(s:state 64 F)tail tx acc m:least_rate<=C ->mapped s ->has_heap s ->indexed_builder 0 s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m -> (forall z,reached YhQ s Ybf z ->mapped z ->has_heap z ->YdR C z Ybf tail) ->YdR C s YhQ(low_price(w2n m)tail).
Proof.
intros LeC M H Known Ts Slot Cell Tail;unfold low_price.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkvL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ C u _ _ _(YljP C account_row_price YhQ s u(strlit "i")(strlit "cap")YbX row_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri C _ _ _ _ YkvJ(Ydr _ _ _ _(account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
exact(proj1(Yljb(dec_clock st)C LeC Mt Facts(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End QeoZ.
Module Qeoa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qay FrameIterationWork QJ QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM Qgc QAf.
Import QpK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QhT Qdhg Qdhf QdYL.
Definition economical_price:N:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print economical_price.
Lemma storage_row_checked:match entry_rate witness_rate with Some n=>n=?economical_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
  Theorem economical_rate:covered_starts(fun _ _ s0 k=>Ybt witness_rate QG.entry_call(set_clock k s0)Yg6 economical_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkOD ws_environment));intros input ctxt s0 k(D&Env).
pose proof storage_row_checked as X;destruct(entry_rate _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(entry_rate_ok QG.entry_call(set_clock k s0)witness_rate(N.le_refl _)Env _ _ Q).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qeoa.
Module Qeob.
Import Base.
Open Scope N_scope.
  Definition list_slope:N:=102689282126.
Lemma square_bound(x y:N):4*(x*y)<=(x+y)*(x+y).
Proof.
destruct(N.le_ge_cases x y)as[L|L];[replace y with(x+(y-x))by lia;generalize(y-x)|replace x with(y+(x-y))by lia;generalize(x-y)];intro d;ring_simplify;nia.
Qed.
Lemma list_trade s e:40*e+19*s<=19*251658240+16000000 ->s*e<=73728*list_slope.
Proof.
intro H.
pose proof(square_bound(40*e) (19*s))as B.
pose proof(N.mul_le_mono _ _ _ _ H H)as T.
replace(4*(40*e*(19*s)))with(3040*(s*e))in B by ring.
unfold list_slope;lia.
Qed.
Lemma list_product m c d L e:128*m+144*c<=d ->128*m+144*c+40*L<=251658240 ->e<=19*L+400000 ->e*(m*c)<=list_slope*d.
Proof.
intros D Heap Cost.
set(s:=128*m+144*c)in*.
pose proof(list_trade s e ltac:(lia))as Price.
pose proof(square_bound(128*m)(144*c))as P.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
rewrite(N.mul_comm e),N.mul_assoc.
eapply N.le_trans;[apply N.mul_le_mono_r;exact P|].
change(s*s*e<=73728*(list_slope*d)).
rewrite<-N.mul_assoc,(N.mul_comm s(s*e)),N.mul_assoc.
exact(N.mul_le_mono _ _ _ _ Price D).
Qed.
End Qeob.
Module Qeoc.
Import QJ9 QtP QB0 Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QGf QcF Qat QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qgc Qd3J QdIq QdIu Q7I.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,YnD b mid tx/\Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ forall inner,reached Ybf mid YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap].
Qed.
End Qeoc.
Module Qeod.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qr3 QuN Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qr3 QuN Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz Qr3 QuN Qgc QeN QdIv Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QXS Q7I Qeoc.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnD b z tx/\Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\ (forall p k,Yc9 sources p k ->owns p k)) /\ forall inner,reached Ybf z YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Fields0&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qeod.
Module Qeoe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf Qbd QeN QNZ QaW Qab Q3l Q7s QbU Qcv QdJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdPx QdQ9 QdPw Q7s QeN QNZ.
Lemma top_from_call {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc YhQ st ->exists b,reached YaY inc Ybb b/\Yj b=Yj inc/\Yj st=Yj b/\reached Ybb b YhQ st.
Proof.
intros Ci Path;destruct top_site_marks as(N1&N2&_).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YhQ=YaY)in E;rewrite<-E in N1;rewrite top_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct top_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
pose proof(reached_child _ _ _ _ _ _ Enter(seq_left_run _ _ _))as Build.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkvN _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YhQ=Ybb)in E;rewrite<-E in N2;rewrite top_marked in N2;discriminate N2. }
assert(E2:body2=YhQ).
{ unfold lookup_code in L2;rewrite Cb,Yfl5 in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
subst body2;exists b;split;[exact Build|split;[reflexivity|]].
rewrite(YkvO(set_locals ls2(dec_clock b))st Cb In4);split;[reflexivity|].
eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]].
Qed.
Theorem system_builder_origin {F}(sys st:state 64 F):code sys=Yi ->reached sys_body sys YhQ st ->exists inc b,reached sys_body sys Yec inc/\reached YaY inc Ybb b/\Yj b=Yj inc/\Yj st=Yj b/\reached Ybb b YhQ st.
Proof.
intros C R;destruct top_sys_cut as(Closed&Root&Bad&Only).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad R)as(p&inc&Mark&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Mark)as In1;rewrite Only in In1;assert(p=Yec)as ->by(destruct In1 as[<-|[<-|[]]];reflexivity).
pose proof(YN _ _ C _ _ Seen)as Ci.
destruct top_sys_tail as(q&Eq&Xq);pose proof(proj2(proj2 top_site_marks))as N3.
rewrite Eq in Path at 1;destruct(seq_head _ _ _ _ _ Path)as[(E&_)|[In1b|(t&Et&Later)]].
{ exfalso;pose proof top_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(no_top t st q(YkvN _ _ _ Ci Et)Xq Later). }
destruct(top_from_call inc st Ci In1b)as(b&A);exists inc,b;exact(conj Seen A).
Qed.
Local Ltac Yir H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ymk6 {F}(b s st:state 64 F):code s=Yi ->Yj s=Yj b ->reached Ybb b YhQ s ->reached YhQ s Ybf st ->exists first,reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,st) /\reached Ybb b Ybf st.
Proof.
intros Cb Frame Enter2 In4.
change(reached Ybb b(Yh guestFn_update_builder_from_tx)s)in Enter2.
change(reached(Yh guestFn_update_builder_from_tx)s Ybf st)in In4.
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite Sb in In4,Enter2.
Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by exact Frame.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkvG _ _ _ Cf tail_loop_scope In5). }
rewrite(YkvH z st(YkvF _ _ _ Cf Ez)In5).
exists first;split;[exact AtLoop|split;[exact Fc|split;[exact Ez|]]].
exact(reached_child _ _ _ _ _ _ Enter2(seq_right_run _ _ _ _ Ez)).
Qed.
End Qeoe.
Module Qeof.
Import Base Classical.
Import words.
Import panSem.
Import QaJ QXS QdPv Qa9 QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import Qdyu Qau QqU.
  Definition Ymk7(X:word 64->N->Prop) (x:N*N):=forall a:word 64,fst x<=w2n a ->w2n a+8<=fst x+snd x ->exists b n,X b n/\YD b n a.
Lemma Ymk8 X hp rows R(x:N*N)b n:YeLR X hp rows R ->R b n ->0<n ->8<=snd x ->fst x+snd x<=2952790016 ->Ymk7 X x ->beside(w2n b,n)x.
Proof.
intros Sep Own Len Wide End Cover.
set(p:=N.min(N.max(fst x)(w2n b)) (fst x+snd x-8)).
assert(Addr:w2n(n2w p:word 64)=p).
{ rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;unfold p;lia. }
destruct(Cover(n2w p)ltac:(rewrite Addr;unfold p;lia)ltac:(rewrite Addr;unfold p;lia))as(c&m&Xc&L&H).
destruct(Sep c m Xc)as(_&_&_&Off&_).
specialize(Off b n Own);unfold beside;cbn[fst snd];unfold YU in Off;rewrite Addr in L,H;unfold p in*;lia.
Qed.
Theorem Ymk9 {F}(s u:state 64 F)hp h0 a r q(b:word 64)n:2701131776<=w2n b ->0<n ->w2n b+n<=2952790016 -> (forall x,List.In x(blocks a++blocks r++blocks q) ->beside(w2n b,n)x) ->table_stride a=24 ->table_stride r=24 ->Ybl s hp a ->Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->exists c d,Yl s(Yo r)24=panSem.Word c/\memaddrs s(Yo r+n2w 24)%w/\Yl u(Yo q)24=panSem.Word d/\memaddrs u(Yo q+n2w 24)%w/\ YlnJ a+128*w2n c+144*w2n d+n<=251658240.
Proof.
intros Start Pos End Apart Wa Width A R Q W Ar Aq Rq.
destruct(YkvA s hp a A)as(Pa&Ia&_).
destruct(YkvA s hp r R)as(Pr&Ir&c&Cc&Dc&Hc&Wc&Kc).
destruct(YkvA u h0 q Q)as(Pq&Iq&d&Cn&Dd&Hd&Wd&Kd).
exists c,d;split;[exact Cc|split;[exact Dc|split;[exact Cn|split;[exact Dd|]]]].
assert(Pairs:List.ForallOrdPairs beside(blocks a++blocks r++blocks q)).
{ apply YkvB;[exact Pa|exact(YkvB _ _ _ Pr Pq(YlnH r q Rq))|].
intros x y I J;destruct(List.in_app_or _ _ _ J)as[Jr|Jq].
- exact(YlnH a r Ar x y I Jr).
- exact(YlnH a q Aq x y I Jq). }
assert(All:List.ForallOrdPairs beside([(w2n b,n)]++blocks a++blocks r++blocks q)).
{ apply YkvB;[repeat constructor;intros ? H;inversion H|exact Pairs|].
intros x y[<-|[]]In;exact(Apart y In). }
assert(Bounds:forall x,List.In x([(w2n b,n)]++blocks a++blocks r++blocks q) ->0<snd x/\2701131776<=fst x/\fst x+snd x<=2952790016).
{ intros x[<-|J];[exact(conj Pos(conj Start End))|].
cbn[app]in J;destruct(List.in_app_or _ _ _ J)as[H|H];[exact(Ia x H)|].
destruct(List.in_app_or _ _ _ H)as[K|K];[exact(Ir x K)|exact(Iq x K)]. }
pose proof(Ykv8 _ _ 2701131776 2952790016(le_n _)ltac:(clear;lia)All Bounds)as Sum.
unfold blocks in Sum;cbv zeta in Sum;cbn[app total fold_right snd]in Sum.
rewrite Width,Wa in Sum;rewrite W in Wd.
pose proof(N.mul_le_mono_l _ _(Yde(table_arrays_at q)+1)Wd)as Mq.
unfold YlnJ;clear -Sum Mq Hc Hd;lia.
Qed.
End Qeof.
Module Qeog.
Import Base Classical.
Import words.
Import panSem.
Import QaJ QXS QdPv Qa9 Qad QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import Qdyu QqU.
Import SourceSemantics.
Import Qeof Qm0 QHH.
Definition vector_cap X(a r q:table_instance):=forall x,List.In x(blocks a++blocks r++blocks q) ->Ymk7 X x.
Lemma YmkA {F}(s:state 64 F)hp r:Ybl s hp r ->forall x,List.In x(blocks r) ->8<=snd x/\fst x+snd x<=2952790016.
Proof.
intros Ready x In;destruct(YkvA s hp r Ready)as(_&Bounds&_).
split;[|exact(proj2(proj2(Bounds x In)))].
destruct Ready as(_&_&Width&_);unfold blocks in In;cbv zeta in In.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[snd];nia.
Qed.
Lemma vector_start {F}(s:state 64 F)out l data used slots off:YLA s out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->2701131776<=w2n data.
Proof.
intros(_&_&_&_&Lo&_& (_&Hi))Off D.
pose proof(proj1(YkLE _ D))as B.
change(w2n Yy)with 2952790016 in Hi.
assert(w2n(l+n2w off)%w=w2n l+off)as Eq.
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite(N.mod_small off)by lia;apply N.mod_small;lia. }
rewrite Eq in B;lia.
Qed.
Theorem YmkB {F}(s u y:state 64 F)hp h0 a r q X origin h registry R out l data used slots off:table_stride a=24 ->table_stride r=24 ->Ybl s hp a ->Ybl s hp r ->Ybl u h0 q ->Yaw q=32 ->Yau(YV r)a ->Yau(YV q)a ->Yau(YV q)r ->vector_cap X a r q ->Yd6 X origin y h registry R out ->R l 24 ->YLA y out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->exists c d,Yl s(Yo r)24=panSem.Word c/\Yl u(Yo q)24=panSem.Word d/\ YlnJ a+128*w2n c+144*w2n d+40*used<=251658240.
Proof.
intros Wa Wr A Rr Q W Ar Aq Rq Cover((_&Sep&_) &_&Owned&_)L Form Off D.
pose proof(vector_start _ _ _ _ _ _ _ Form Off D)as Start.
pose proof(Owned _ _ _ _ L Form)as Buf.
destruct Form as(_&Le&Pos&_&_&_& (_&Hi)).
change(w2n Yy)with 2952790016 in Hi.
assert(Apart:forall x,List.In x(blocks a++blocks r++blocks q) ->beside(w2n data,slots*40)x).
{ intros x In.
assert(Sz:8<=snd x/\fst x+snd x<=2952790016).
{ destruct(List.in_app_or _ _ _ In)as[I|I];[exact(YmkA _ _ _ A _ I)|].
destruct(List.in_app_or _ _ _ I)as[J|J];[exact(YmkA _ _ _ Rr _ J)|exact(YmkA _ _ _ Q _ J)]. }
exact(Ymk8 _ _ _ _ _ _ _ Sep Buf ltac:(lia)(proj1 Sz)(proj2 Sz)(Cover x In)). }
destruct(Ymk9 s u hp h0 a r q data(slots*40)Start ltac:(lia)Hi Apart Wa Wr A Rr Q W Ar Aq Rq)as(c&d&C&_&T&_&Bound).
exists c,d;split;[exact C|split;[exact T|lia]].
Qed.
End Qeog.
Module Qeoh.
Import Base Classical.
Import words.
Import panSem.
Import QaJ QXS Qa9 Qad QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import Qdyu Qau QqU.
Import SourceSemantics.
Import Qm0 QHH Qeog Qdyv Qr3 QeR QMF QaR QBY.
Import finite_map.
Import string.
Import mlstring.
Lemma YmkC(b:word 64)n i:w2n b+n<=dimword 64 ->i+8<=n ->YD b n(b+n2w i)%w.
Proof.
intros Hi Le;unfold YD,word_add;rewrite !w2n_n2w;rewrite(N.mod_small i)by lia;rewrite !N.mod_small by lia;lia.
Qed.
Lemma YaXa {F}(s:state 64 F)hp r i:Ybl s hp r ->i<=80 ->YD(Yo r)88(Yo r+n2w i)%w.
Proof.
intros R I;apply YmkC;[|lia].
destruct(YkvA _ _ _ R)as(_&B&_).
specialize(B(w2n(Yo r),88) (or_introl eq_refl)).
cbn[fst snd]in B;change(dimword 64)with 18446744073709551616;lia.
Qed.
Lemma YmkD {F}(y:state 64 F)bs tx msg old fresh warm sources h(X:word 64->N->Prop)a r q: (forall w,Yi1 bs tx msg((old++fresh)++warm)w ->exists b n,X b n/\YD b n w) ->Yhf y h sources X ->List.In a fresh ->List.In r fresh ->List.In q sources ->Yaw q=32 ->vector_cap X a r q.
Proof.
intros Cover Rows Ia Ir Iq Size x In addr Lo Hi.
assert(T:forall t,List.In t fresh ->List.In x(blocks t) ->Yi1 bs tx msg((old++fresh)++warm)addr).
{ intros t I J;destruct(Ykv9 _ _ J)as(b&n&Seg& ->).
right;right;right;exists t,b,n;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact I|exact(conj Seg(conj Lo Hi))]. }
destruct(List.in_app_or _ _ _ In)as[I|I];[apply Cover;exact(T _ Ia I)|].
destruct(List.in_app_or _ _ _ I)as[J|J];[apply Cover;exact(T _ Ir J)|].
destruct(Ykv9 _ _ J)as(b&n&Seg& ->).
exists b,n;exact(conj(proj2(Rows q Iq Size)b n Seg)(conj Lo Hi)).
Qed.
Theorem YmkE {F}(z y u:state 64 F)bs tx msg fence first owns sources h X n outtab m q hw d origin heap registry R out l data used slots off:Y7 y bs tx msg fence first owns ->Yj7 y bs tx msg owns X ->Yhf y h sources X ->Yp5 z y bs tx sources ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->charged z n ->Yl z tx 32=Word outtab ->Yl z outtab 24=Word m ->List.In q sources ->Yaw q=32 ->Ybl u hw q ->Yl u(Yo q)24=Word d ->Yd6 X origin y heap registry R out ->R l 24 ->YLA y out l data used slots 40 ->off<=16 ->ordinaryDomain(l+n2w off)%w ->128*n+128*w2n m+144*w2n d+40*used<=251658240.
Proof.
intros(hp&old&fresh&warm&Ptr&_&Lim&_&TF&FM&MF&FH&_&Ts&Bl&Tr&Wm&Group&ND&_)Look Rows Stable Tz Charge Outer Count Iq Wd Q Cell Inv Own Form Off Dom.
destruct(YlnL y tx old fresh warm Tr ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Wr).
pose proof(YmkD y bs tx msg old fresh warm sources h X a r q(Look hp old fresh warm Ptr Bl Tr Wm Group)Rows Ia Ir Iq Wd)as Cover.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall t,List.In t(os++fresh) ->List.In t(((os++tail)++fresh)++warm)).
{ intros t I;apply List.in_or_app;left;apply List.in_app_or in I as[A|A];apply List.in_or_app;[left;apply List.in_or_app;now left|now right]. }
destruct(Yhbv z y bs tx sources hp os fresh Stable Bo Tr(fun t I=>proj1(proj1 Group t(Incl t I))))as(Apart&Keep).
assert(Each:forall t,List.In t fresh ->List.In t(os++fresh))by(intros;apply List.in_or_app;auto).
pose proof(proj1(proj1 Group a(Incl _(Each _ Ia))))as A.
pose proof(proj1(proj1 Group r(Incl _(Each _ Ir))))as B.
assert(Htx:w2n tx+72<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Lim;lia).
assert(T:forall i,i<=64 ->Yl y tx i=Yl z tx i).
{ intros i L;exact(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))(YmkC tx 72 i Htx ltac:(lia))). }
assert(Header:forall t,List.In t fresh ->Ybl y hp t ->forall i,i<=80 ->Yl y(Yo t)i=Yl z(Yo t)i).
{ intros t J Ready i L;refine(Keep(Yo t)88 _ _(YaXa y hp t i Ready L)).
right;right;exists t;split;[exact(Each _ J)|left;auto]. }
assert(Cost:128*n<=YlnJ a).
{ refine(YlnM y hp a tx n _ Ts Sa A).
destruct Charge as(tx' &acc&cap&T' &Acc&Read&Lt).
rewrite Tz in T';injection T' as<-.
exists tx,(Yo a),cap;split;[exact Ts|split;[exact(proj2 Sa)|split;[|exact Lt]]].
rewrite(Header a Ia A 80 ltac:(lia)).
pose proof(proj2 Sa)as Slot;change(Yl y tx 16=Word(Yo a))in Slot.
rewrite(T 16 ltac:(lia)),Acc in Slot;injection Slot as<-;exact Read. }
assert(Away:forall t,List.In t fresh ->Yau(YV q)t).
{ intros t J b len c k S;apply(Apart t(Each _ J));exists q;auto. }
destruct(YmkB y u y hp hw a r q X origin heap registry R out l data used slots off Wa Wr A B Q Wd(proj2 Group a r(Incl _(Each _ Ia))(Incl _(Each _ Ir))Ne)(Away _ Ia)(Away _ Ir)Cover Inv Own Form Off Dom)as(c&d' &C&D&Sum).
rewrite Cell in D;injection D as<-.
pose proof(proj2 Sr)as Slot;change(Yl y tx 32=Word(Yo r))in Slot.
rewrite(T 32 ltac:(lia)),Outer in Slot;injection Slot as Eq;subst outtab.
rewrite(Header r Ir B 24 ltac:(lia))in C;rewrite C in Count;injection Count as<-;lia.
Qed.
End Qeoh.
Module Qeoi.
Import Base Classical.
Open Scope N_scope.
  Definition YmkF:N:=15400000000000000000.
Definition YmkG:N:=7700000000000.
End Qeoi.
Module Qeoj.
Import Base Classical.
Import words.
Import panSem.
Import QaJ Qa9 QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import Qm0.
Import finite_map.
Import string.
Import mlstring.
Lemma YmkH(P:N->Prop)b:exists d,d<=b/\ (d=0 \/P d) /\ forall i,i<=b ->P i ->i<=d.
Proof.
induction b as[b IH]using(well_founded_induction N.lt_wf_0).
destruct(classic(P b))as[Y|No].
- exists b;repeat split;auto;lia.
- destruct(N.eq_dec b 0)as[->|NZ].
+exists 0;repeat split;auto;lia.
+destruct(IH(b-1)ltac:(lia))as(d&Le&Case&All).
exists d;split;[lia|split;[exact Case|]].
intros i B Pi;apply All;[|exact Pi].
assert(i<>b)by(intros ->;contradiction);lia.
Qed.
Definition observed(F:Type)sources a m k:=128*a+128*m+144*k<=251658240/\ exists(u:state 64 F)hp q d,List.In q sources/\Yaw q=32/\ Ybl u hp q/\Yl u(Yo q)24=Word d/\k=w2n d.
Definition YmkI a m d:=if N.eqb d 0 then 6291456 else(251658240-128*a-128*m-144*d)/40.
Definition YmkJ F sources a m d:= (d=0 \/observed F sources a m d) /\forall i,observed F sources a m i ->i<=d.
Theorem YmkK F sources a m:exists d,d<=1747626/\YmkJ F sources a m d.
Proof.
destruct(YmkH(observed F sources a m)1747626)as(d&D&E&All).
exists d;split;[exact D|split;[exact E|]].
intros i I;apply All;[pose proof(proj1 I);lia|exact I].
Qed.
End Qeoj.
Module Qeok.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaR QaT Qat Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QXS QdTj Qcz.
Import IRPreSettled.
Import words alignment.
Import QU QQ.
Import QNJ QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qxm Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaR QaT Qat Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw Q7s QMv QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QMv QPV QdJE.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN QRC Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdjN Qdym.
Import Qgc QeN QaR QaT Qat Q3Y Qso Q3l QdIm QBf QRC QuN Qr3 Qtz QdIw QdPu Q7s QMv.
Open Scope N_scope.
Import Qa9 QaL QPV.
Open Scope N_scope.
Import lemmas.
Import Qdyx Qdyu Qdyv Qeoj.
Definition YmkL {F}(n low:N)(z:state 64 F)tx sources:=exists out c D,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\ Yan z tx 32 out/\Yan z out 24 c/\ w2n c<=1966078/\D<=1747626/\YmkJ F sources n(w2n c)D/\ forall st,reached Ybf z YgN st ->low<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=D.
Lemma YmkM(initial z:S)bs tx msg fence first owns h0 outer sources low n:charged z n ->mapped initial ->reached QG.entry_call initial Ybf z ->Y7 z bs tx msg fence first owns ->(forall p k,Yc9 sources p k ->owns p k) ->Yhu z tx h0 outer sources -> (forall st,reached Ybf z YgN st ->low<=clock st ->(exists X,Yhf st h0 sources X) /\YjN z st tx) ->YmkL n low z tx sources.
Proof.
intros Charged M Root Tabs Cover Dir All.
pose proof Dir as(Ts&Slot&_).
pose proof Tabs as(hp&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Rdy&Sep) &ND&_).
destruct(YlnL z tx old fresh warm Fresh ND)as(a&r&Ia&Ir&Ne&Sa&Wa&Sr&Width).
assert(Each:forall x,List.In x fresh ->List.In x((old++fresh)++warm)).
{ intros x Ix;apply List.in_or_app;left;apply List.in_or_app;right;exact Ix. }
destruct(Rdy r(Each r Ir))as(Rr&Away).
destruct(Rdy a(Each a Ia))as(Ra&Clear).
pose proof(YlnM z hp a tx n Charged Ts Sa Ra)as Bound.
destruct(Qdyt.single_entries z hp r Width Rr)as(c&Cc&Dc&Le).
destruct(YmkK HostMemory.HostMemory sources n(w2n c))as(D&Cap&Peak).
exists(Yo r),c,D;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|split;[exact Cap|split;[exact Peak|]]]]]].
intros st At Late;destruct(All st At Late)as((X&Rows) &Snap).
destruct(YeNE Ybf initial z st storage_outer_scan_scope(proj1 M)Root At)as(y&en&done_&key0&ptr0&_&_&Item&_&Ptr&_).
destruct(YkNm en done_ _ _ ptr0 Item)as(ptr& ->).
destruct(YkN9 initial z st bs tx msg fence first owns h0 outer sources ptr(proj1 M)Root At Tabs Dir Snap Ptr)as(q&I&Ad&Wd).
pose proof(proj1(Rows q I Wd))as Rq.
assert(Apart:Yau(YV q)r)by(intros b len e k J Seg;exact(Away b len e k(Cover b len(ex_intro _ q(conj I(conj Wd J))))Seg)).
assert(Aq:Yau(YV q)a)by(intros b k e l J Seg;exact(Clear b k e l(Cover b k(ex_intro _ q(conj I(conj Wd J))))Seg)).
destruct(YlnK z st hp h0 a r q Wa Width Ra Rr Rq Wd(Sep a r(Each a Ia)(Each r Ir)Ne)Aq Apart)as(c1&d&C1&_&Cn&Dd&Sum).
rewrite Cc in C1;injection C1 as<-;exists ptr,d;rewrite<-Ad in*.
split;[exact Ptr|split;[split;[exact Dd|exact Cn]|]].
apply(proj2 Peak);split;[clear -Bound Sum;lia|].
exists st,h0,q,d;split;[exact I|split;[exact Wd|split;[exact Rq|split;[exact Cn|reflexivity]]]].
Qed.
Print QdjN.scan_fee.
Eval vm_compute in Qdym.counted_price 1966078 0.
End Qeok.
Module Qeol.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import QdWs IRPreSettled.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qxm Qcg Qvu QbM QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyk Qdym Qdyi.
Import QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QPV.
Open Scope N_scope.
Import Qdyx Qeok.
  Section Combined.
Context {F:Type}(C terminal:N).
End Combined.
Definition YmkN a:=N.max(single_tail economical_price a 80000000) (YlnO(N.min 1966078(a+1249998))).
Definition YmkO:=Eval vm_compute in Qdym.counted_price 1966078(YmkN 1966078).
Print YmkO.
End Qeol.
Module Qeom.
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
Import QN QT QU Qda Qbe Qf0 QTP Q1d QaN Qab QsX Q5M QaQ QQ QarK.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ QaN Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Q5M QarK QaN Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV QdVW QdVX.
Definition short_vector(L:N)(l:word 64)(n:N):=ordinaryDomain(l+n2w 8)%w ->n<=L.
Definition upsert_fee(L:N):N:=150+(19*(L+1)+push_fee).
Lemma upsert_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_lst_upsert_idx)(upsert_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))(upsert_fee L));unfold upsert_fee.
by_dec(140+(19*(L+1)+push_fee));[fee|].
intros v V _;specialize(Short(proj1(Yl6N s l 8 v M Lh V))).
pose proof Li as(data&cap& (D0&Nn&_) &_).
pose proof(YEN s l 8 _ v Lh Nn V)as ->.
by_dec(130+(19*(L+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lh).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
by_dec(120+(19*(L+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "p")data/\walk_inv n l y n).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Lh|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YXm s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Py&I).
by_seq(60+19*(L+1))(40+push_fee);[lia| |].
- unfold YwP;refine(YYv _ _ _ _ _(charged_once(fun u m=>walk_inv n l u m/\Ya u(strlit "p")data)remove_guard Ye0J 50 15 eq_refl _ n y(conj I Py))).
{ transitivity(60+19*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i&Eq&Ih&Nh&Eh) &Ph)Mu G Nz;split;[by_quote|].
split;[exact(upsert_skip_fee(dec_clock u)data i 40 Ih Ph Eh)|].
intros z r Run Rep;pose proof(Ye0K(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i&_&_&_&Ey).
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YXm y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YXm q _ l n eq_refl Lq2)).
Qed.
Lemma remove_calm {F}(L:N)(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->short_vector L l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee L).
Proof.
intros M Lh E Li Short.
change(calm s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0)))))))(remove_fee L)).
by_dec(step_fee+50+(4+15)*(L+1));[unfold remove_fee;fee|].
intros v V _;specialize(Short(proj1(Yl6N s l 8 v M Lh V))).
destruct Li as(data&cap& (_&Nn&_) &_).
pose proof(YEN s l 8 _ v Lh Nn V)as ->.
by_dec(step_fee+40+(4+15)*(L+1));[fee|intros v2 _ _].
by_dec(step_fee+30+(4+15)*(L+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as<-.
by_seq(step_fee+20+(4+15)*(L+1))5;[lia| |intros;by_quote].
lazymatch goal with|-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YYv _ _ _ _ _(charged_once(walk_inv n l)remove_guard YLs step_fee 15 eq_refl _ n y I)).
{ transitivity(step_fee+20+(4+15)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i&Eq&Ih&Nh&Eh)Mu G Nz;split;[exact(Yl6P(dec_clock u)Mu Eh)|].
split;[exact(skip_fee(dec_clock u))|].
intros z r Run Rep;pose proof(Ye0C(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as ->by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as ->by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End Qeom.
Module Qeon.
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
Import QN QT QU Qbe Qf0 Q1d Qab QaQ QQ.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV QdVW QdVX QWO Qvg QqU Qab QHH QVI.
Import lemmas.
Import Q0l QSw Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVX QdVZ QdVb.
Import extra.
Import QWq Qks QeN Qat.
Import QqU SiteTracker QR8 QaxO Qvg Qjy QVI.
Import QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVW.
Import extra.
Import QdVW QdVc Qeom.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Definition short_lists {F}(L:N)(s:state 64 F)out(R:word 64->N->Prop):=forall l data used slots,R l 24 ->YLA s out l data used slots 40 ->short_vector L l used.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee(L:N):N:=300+(get20+(get32+(remove_fee L+del32))).
Theorem remove_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->short_lists L s out R ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros Inv Small M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee L+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee L+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee L+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r&Hr).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee L+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee L+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee L)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee L);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data&used&slots&Form).
refine(Qeom.remove_calm L _ lw used _ _ _ _(Small lw data used slots(Own2 lw eq_refl)_));[exact M3|reflexivity|reflexivity| |].
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee(L:N):N:=ensure_fee+(get32+(500+(upsert_fee L))).
Theorem add_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->short_lists L s out R ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros Inv Small M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+(upsert_fee L)));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+(upsert_fee L)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+(upsert_fee L));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+(upsert_fee L));[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+(upsert_fee L));[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind(upsert_fee L)100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-calm ?w _ _=>refine(Qeom.upsert_calm L w lw used Mu eq_refl eq_refl _(Small lw data used slots Rl _))end.
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
End Qeon.
Module Qeoo.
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
Import QN QT Qbe Qf0 Qab QaQ QQ.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab.
Import lemmas.
Import Qya Q0l Qa9 Qat QQ Qayi QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qac QeN Qat.
Import QqU SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qayi QdVb QdhY Qeon.
Open Scope N_scope.
Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Definition compact_entry(L:N)y:Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,Yj9 y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\ (forall origin heap src R,Yd6 X origin y heap src R packet ->short_lists L y packet R).
Lemma remove_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_remove_storage_write)y ->compact_entry L y ->calm y(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeNW start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(remove_quick X origin L y src hp R packet dir addr slot idx Before(Small origin hp src R Before)M Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->compact_entry L y ->calm y(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(add_quick X origin L y src hp R packet dir addr slot idx Before(Small origin hp src R Before)M Hh Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End Qeoo.
Module Qeop.
Import Base Classical.
Import words.
Import panSem.
Import Qa9 QZ Qat.
Open Scope N_scope.
Import ListNotations.
Import SourceSemantics.
Import Qm0 Qdyv Qr3 QBY.
Import finite_map.
Import string.
Import mlstring.
Import Qeoh.
Import Qeoj Qeoo Qya QvS.
Theorem YmkP {F}(z y:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns sources h X n outtab m D:Yj9 y bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yc3 y bs tx buf arr msg owns X ->Yhf y h sources X ->Yp5 z y bs tx sources ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->charged z n ->Yl z tx 32=Word outtab ->Yl z outtab 24=Word m ->YmkJ F sources n(w2n m)D ->D<>0 ->compact_entry(YmkI n(w2n m)D)y.
Proof.
intros Tables(_&_&_&_&C)Rows Hist Ts A O M[Cases _]Ne.
exists bs,pl,rows,count,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X;split;[exact Tables|].
intros origin heap registry R Inv l data used slots Own L Dom.
destruct Cases as[Eq|(_&u&hw&q&d&I&W&Rq&Dd& ->)];[contradiction|].
pose proof(YmkE z y u bs tx msg fence first owns sources h X n outtab m q hw d origin heap registry R packet l data used slots 8(proj1(proj1 Tables))C Rows Hist Ts A O M I W Rq Dd Inv Own L ltac:(lia)Dom)as Fit.
unfold YmkI;rewrite(proj2(N.eqb_neq _ _)Ne);apply N.div_le_lower_bound;lia.
Qed.
End Qeop.
Module Qeoq.
Import QJ9 QtP QB0 Qzj QZ Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QfA QdZ QGf QcF Qat QZ QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qgc Qd3J QdIq QdIu Q7I.
Import Qeop Qeoo Qeoj Qdyv QdgT.
Definition compact_at {F}(mid:state 64 F)tx sources lower:=forall a outtab m D,charged mid a ->Yl mid tx 32=Word outtab ->Yl mid outtab 24=Word m ->YmkJ F sources a(w2n m)D ->D<>0 ->forall q inner,List.In q YtO ->reached Ybf mid q inner ->lower<=clock inner ->compact_entry(YmkI a(w2n m)D)inner.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,YnD b mid tx/\Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ compact_at mid tx sources lower/\ forall inner,reached Ybf mid YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN mid inner tx.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&AccountFields&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources;split;[exact AccountFields|].
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
split.
2:{
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros y Ay Cy;destruct(Loop y Ay Cy)as(((X1&_&_&RowsI&_) &_) &_&Snap).
split;[exists X1;exact RowsI|exact Snap]. }
unshelve epose proof(QdgW.site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros a tab m D1 Charge Slot Count Peak Short q y Iq Ay Cy.
destruct(Loop q y Iq Ay Cy)as(((X1&T1&W1&RowsI&_& (Hist&_) &_) &_) &_).
exact(YmkP mid y bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns sources h0 X1 a tab m D1 T1 W1 RowsI Hist(proj1 Directory)Charge Slot Count Peak Short).
Qed.
End Qeoq.
Module Qeor.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qr3 QuN Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qr3 QuN Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz Qr3 QuN Qgc QeN QdIv Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QXS Q7I Qeoc Qeoq.
Theorem joint_system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\YnD b z tx/\Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns/\ (forall p k,Yc9 sources p k ->owns p k)) /\ compact_at z tx sources lower/\ forall inner,reached Ybf z YgN inner ->lower<=clock inner -> (exists X,Yhf inner h0 sources X) /\YjN z inner tx.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(Qeoq.site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Fields0&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split.
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tsb&_);exact Tsb. }
split;[exact Fields0|];split;[exact Dir0|split;[eexists;split;[exact Rt|intros p k J;right;exact J]|exact All]].
Qed.
End Qeor.
Module Qeos.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qb6 Qem QbL Qcl Qcn Qfl QrC Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai Qa9 QaQ Qcv Qab QbU QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QSQ QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY Qya.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QN QJ QQ QbU Qai Qow QOD QaQ Qcy Qha Qef Qcv QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qaw Qah Qti QmH QY QRP QGg QFF QaI QSQ QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL Qcv QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS Qcv QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab QdPy QdQ9 QCZ QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QrC QPV.
Open Scope N_scope.
Import Qdyx Qdyv Qdyy Qeod Qeoe Qeor Qeoq Qeok Qeoo Qya QqU.
Definition YmkQ(z:S)a low:=exists tx sources,charged z a/\YmkL a low z tx sources/\compact_at z tx sources low.
Lemma YmkR a c z:YmkQ(Ycw c z)a c ->YmkQ z a 0.
Proof.
intros(tx&sources&Ch& (out&m&D&Ts&Slot&Cell&Le&Top&Peak&All) &C).
exists tx,sources;split;[exact Ch|split].
- exists out,m,D;split;[exact Ts|split;[exact Slot|split;[exact Cell|split;[exact Le|split;[exact Top|split;[exact Peak|]]]]]].
intros st R _;exact(All(Ycw c st)(Yg3 c _ _ _ _ R)(N.le_add_l c(clock st))).
- intros a1 tab m1 D1 Ch1 O M1 P L q y I R _.
destruct(C a1 tab m1 D1 Ch1 O M1 P L q(Ycw c y)I(Yg3 c _ _ _ _ R)(N.le_add_l c(clock y)))as(bs&pl&rows&n&bo&arr&tx1&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Small).
exists bs,pl,rows,n,bo,arr,tx1,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X;split.
+eapply YYZ;[|exact T];reflexivity.
+intros origin heap src R1 Inv;exact(Small origin heap src R1(Yl0 X origin y(Ycw c y)_ _ _ _ eq_refl Inv)).
Qed.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem system_accounts sys0 inc(b:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->lower+1+1<=clock inc ->accounts_at b.
Proof.
intros Root Route Build Frame Time.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root Route)Time)as(sys&out&packet&bs&pl&rows&n&bo&arr&_&_&_& (tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts)).
cbv zeta in Facts.
do 41(let H:=fresh in destruct Facts as[H Facts];clear H).
destruct(Facts b Build Frame)as(_&_&initialX&_&_&_&_&_&_&Input).
exact(owned_accounts b _ _ _ _ _ _(proj1 Input)).
Qed.
Theorem joint_outer(sys:S):reached QG.entry_call start sys_body sys ->forall inc b fh z a,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->charged b a ->lower+1+1<=clock z ->YmkQ z a(lower+1+1).
Proof.
intros Root0 inc b fh z1 a Route Build Frame Visit Entry Loop Tail At Charged Time;rename sys into sys0.
pose proof(Yaa _ _ _ D)as Base.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qeor.joint_system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Initial&Desc&Dir& (owns&Tabs&Cover) &Compact&All).
assert(Cz:charged z1 a).
{ destruct Charged as(tx1&acc&cap&Ht&Ha&Cap&Le).
rewrite Initial in Ht;injection Ht as<-.
exists tx,acc,cap;split;[exact(proj1 Dir)|split;[rewrite(proj1 Desc);exact Ha|split;[|exact Le]]].
rewrite(proj2 Desc acc Ha 80 ltac:(cbn[List.In];tauto));exact Cap. }
exists tx,sources;split;[exact Cz|split].
- refine(YmkM start z1 bs tx msg fence first owns h0 outer sources _ a Cz M(reached_trans _ _ _ _ _ _ Root0 At)Tabs Cover Dir _).
intros st R L;exact(All st R ltac:(lia)).
- intros a2 tab m2 D2 H S1 S2 Pk L q y I R T;exact(Compact a2 tab m2 D2 H S1 S2 Pk L q y I R ltac:(lia)).
Qed.
End At.
Theorem joint_system_tables:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys -> (forall inc(b:S),reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->accounts_at b) /\ (forall inc b fh z a,reached sys_body sys Yec inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b(While outer_guard YbX)fh ->Yj fh=Yj b ->evaluate(While outer_guard YbX,fh)=(None,z) ->reached Ybb b Ybf z ->reached sys_body sys Ybf z ->charged b a ->YmkQ z a 0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
split.
- intros inc b Route Build Frame.
exact(accounts_clock 2 b(system_accounts input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 inc)(Ycw 2 b) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(N.le_add_l _ _))).
- intros inc b fh z a Route Build Frame Visit Entry Loop Tail At Charged.
refine(YmkR a 2 z(joint_outer input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys) (Yg3 2 _ _ _ _ Root)(Ycw 2 inc)(Ycw 2 b)(Ycw 2 fh)(Ycw 2 z)a(Yg3 2 _ _ _ _ Route)(Yg3 2 _ _ _ _ Build)Frame(Yg3 2 _ _ _ _ Visit)Entry _(Yg3 2 _ _ _ _ Tail)(Yg3 2 _ _ _ _ At)Charged(N.le_add_l _ _))).
exact(YHf 2 _ _ _ _ Loop ltac:(discriminate)).
Qed.
End Qeos.
Module Qeot.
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
Import QT QbM.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import IRPreSettled.
Import extra.
Import IRPreSettled Q83.
Open Scope N_scope.
  Section Shift.
Variable C2:N.
Variable pq:prog 64 ->option N.
Variable expand:list mlstring.
Variable rows:mlstring ->option N.
Variables s1 s2:mlstring ->option N.
Variable mark:mlstring ->bool.
Variable d:N.
Hypothesis none_same:forall f,s1 f=None ->s2 f=None/\mark f=false.
Hypothesis some_near:forall f n,s1 f=Some n ->exists m,s2 f=Some m/\m<=n+(if mark f then d else 0).
Definition YmkS(cnt:prog 64 ->N)(f:mlstring)(args:list(exp 64)):N:=if mark f then 1 else match Yl5i f args with Some _=>0|None=>match coded f with Some b=>if existsb(fun g=>bool_decide(g=f))expand then cnt b else 0|None=>0 end end.
Fixpoint marked_calls fuel(p:prog 64):N:=match fuel with O=>0|S fuel=>match p with|Dec _ _ _ q=>marked_calls fuel q|Seq a b=>marked_calls fuel a+marked_calls fuel b|If _ a b=>N.max(marked_calls fuel a)(marked_calls fuel b) |DecCall _ _ f args q=>YmkS(marked_calls fuel)f args+marked_calls fuel q|panLang.Call _ f args=>YmkS(marked_calls fuel)f args|_=>0 end end.
Definition near(o1 o2:option N)(c:N):=forall n,o1=Some n ->exists m,o2=Some m/\m<=n+d*c.
Lemma YmkT o c:near o o c.
Proof. intros n E;exists n;split;[exact E|lia]. Qed.
Lemma YmkU a1 a2 b1 b2 x y:near a1 a2 x ->near b1 b2 y ->near(plus a1 b1)(plus a2 b2)(x+y).
Proof.
intros A B n E;destruct a1 as[a1|];[|discriminate E];destruct b1 as[b1|];[|discriminate E].
destruct(A a1 eq_refl)as(a& -> &La),(B b1 eq_refl)as(b& -> &Lb);cbn in E|-*;injection E as<-.
eexists;split;[reflexivity|rewrite N.mul_add_distr_l;lia].
Qed.
Lemma YmkV o a1 a2 x:near a1 a2 x ->near(smaller o a1)(smaller o a2)x.
Proof.
intros A n E;destruct o as[o|],a1 as[a1|];cbn in E;try discriminate E.
- destruct(A a1 eq_refl)as(a& -> &La);injection E as<-;cbn;eexists;split;[reflexivity|lia].
- injection E as<-;destruct a2 as[a|];cbn;eexists;(split;[reflexivity|lia]).
- destruct(A a1 eq_refl)as(a& -> &La);injection E as<-;cbn;eexists;split;[reflexivity|exact La].
Qed.
Lemma YmkW k a1 a2 b1 b2 x y:near a1 a2 x ->near b1 b2 y ->near(match a1,b1 with Some u,Some v=>Some(k+N.max u v)|_,_=>None end)(match a2,b2 with Some u,Some v=>Some(k+N.max u v)|_,_=>None end)(N.max x y).
Proof.
intros A B n E;destruct a1 as[a1|];[|discriminate E];destruct b1 as[b1|];[|discriminate E].
destruct(A a1 eq_refl)as(a& -> &La),(B b1 eq_refl)as(b& -> &Lb);injection E as<-;eexists;split;[reflexivity|].
pose proof(N.mul_le_mono_l x(N.max x y)d(N.le_max_l _ _));pose proof(N.mul_le_mono_l y(N.max x y)d(N.le_max_r _ _));lia.
Qed.
Lemma near_call q1 q2 cnt f args:(forall p,near(q1 p)(q2 p)(cnt p)) ->near(ccallee pq expand rows s1 q1 f args)(ccallee pq expand rows s2 q2 f args)(YmkS cnt f args).
Proof.
intros Q;unfold ccallee,YmkS;destruct(s1 f)as[a|]eqn:E1.
- destruct(some_near f a E1)as(b& -> &Lb);intros n E;injection E as<-;exists b;split;[reflexivity|].
destruct(mark f);[rewrite N.mul_1_r;exact Lb|lia].
- destruct(none_same f E1)as(-> & ->);unfold callee.
destruct(Yl5i f args);[apply YmkT|];destruct(coded f)as[b|];[|apply YmkT].
destruct(existsb _ _);[apply Q|apply YmkT].
Qed.
Lemma YmkX fuel:forall p,near(cquote C2 pq expand rows s1 fuel p)(cquote C2 pq expand rows s2 fuel p)(marked_calls fuel p).
Proof.
induction fuel as[|fuel IH];intro p;[intros n E;discriminate E|].
rewrite !Yl68;destruct(Yl5h C2 pq p);[apply YmkT|].
destruct p;cbn[marked_calls];try apply YmkT.
- exact(YmkU _ _ _ _ 0 _(YmkT _ 0)(IH _)).
- exact(YmkU _ _ _ _ 0 _(YmkT _ 0)(YmkU _ _ _ _ _ _(IH _)(IH _))).
- exact(YmkW _ _ _ _ _ _ _(IH _)(IH _)).
- lazymatch goal with|-near(match ?k with _=>_ end)_ _=>destruct k as[[dst[h|]]|]end;[apply YmkT| |].
all:apply YmkV;lazymatch goal with|-near(if ?w then _ else _)_ _=>destruct w end;[|apply YmkT].
all:exact(YmkU _ _ _ _ 0 _(YmkT _ 0)(near_call _ _ _ _ _ IH)).
- apply YmkV;exact(YmkU _ _ _ _ 0 _(YmkT _ 0)(YmkU _ _ _ _ _ _(near_call _ _ _ _ _ IH)(IH _))).
Qed.
End Shift.
  Lemma YmkY C2 pq expand rows s1 s2 mark d fuel p base limit: (forall f,s1 f=None ->s2 f=None/\mark f=false) -> (forall f n,s1 f=Some n ->exists m,s2 f=Some m/\m<=n+(if mark f then d else 0)) ->match cquote C2 pq expand rows s1 fuel p with Some n=>n=?base|None=>false end=true ->marked_calls expand mark fuel p=1 ->d+base<=limit ->exists n,cquote C2 pq expand rows s2 fuel p=Some n/\n<=limit.
Proof.
intros No So X One Li;destruct(cquote C2 pq expand rows s1 fuel p)as[b|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst b.
destruct(YmkX C2 pq expand rows s1 s2 mark d No So fuel p base Q)as(n&E&Le).
rewrite One in Le;exists n;split;[exact E|lia].
Qed.
End Qeot.
Module Qeou.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdck Qdgq Qdgr.
Import Qeon Qeoo Qeot.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=400000000000.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yg6=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qeom.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVW.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yg6 base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yg6=Some n/\n<=lean_price L.
Proof.
exact(YmkY lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yg6 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qeou.
Module Qeov.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdgq Qdgr.
Import Qeon Qeoo.
Import Qeou.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Local Opaque quick_call lean_price add_fee remove_body_fee.
End Qeov.
Module Qeow.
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
Import QT Qao QN QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem.
Import Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN QNZ Qcg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QCZ QdjP QdkD QdvI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Local Opaque YKd.
Definition YmkZ m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((account_row_price+YA account_loop+(YA account_loop+row_fee)*m)+tail))))).
Local Opaque row_fee account_row_price.
End Qeow.
Module Qeox.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS QdTj Q8E.
Import QdWs IRPreSettled Qdgg.
Import words alignment.
Import QU QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao FrameIterationWork QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qcl Qfl Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao QQ Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qem Qgc QeN Qcl Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS Q8E QdPw.
Import Qcl Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcl QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled Qdgg.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdyk Qdyi.
Import Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw QdPu Q7s.
Open Scope N_scope.
Import Qa9 QaL QPV.
Open Scope N_scope.
Import Qdyx Qdyy Qeod Qeoe Qeol Qeos Qeoj Qdgg.
Import Qdyx Qeok Qeoj Qeoi QeoY QdvL Qeow.
Open Scope N_scope.
  Definition loop_step:N:=Eval vm_compute in YA YJy.
Lemma Ymka e m c:tail_cost e m c<=tail_cost 0 0 0+(YA outer_loop+row_fixed)*m+(YA YJy+e)*(m*c).
Proof.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:tail_cost e m c=tail_cost 0 0 0+(YA outer_loop+row_cost e c)*m)by(unfold tail_cost;rewrite N.mul_0_r;lia).
rewrite A;pose proof(N.mul_le_mono_r _ _ m(proj1(N.add_le_mono_l _ _(YA outer_loop))Row))as Q.
eapply N.le_trans;[apply N.add_le_mono_l;exact Q|].
generalize(tail_cost 0 0 0)(YA outer_loop)row_fixed(YA YJy+e);intros base o fixed w.
replace((o+(fixed+w*c))*m)with((o+fixed)*m+w*(m*c))by ring;lia.
Qed.
Definition Ymkb terminal e m c:N:=terminal+row_cost e c+e*m+tail_cost e m c.
Theorem Ymkc {F}(C terminal:N)(z:state 64 F)e tx out m c:mapped z ->has_heap z ->FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yan z tx 32 out ->Yan z out 24 m -> (forall st,reached Ybf z YgN st ->0<=clock st ->exists ptr d,Ya st(strlit "inner")ptr/\Yan st ptr 24 d/\w2n d<=c) ->Ybt C Ybf z Yg6 terminal ->normal_paid C Ybf z Yg6 e ->YdR C z Ybf(Ymkb terminal e(w2n m)c).
Proof.
intros M H Ts Slot Cell All Pay Back.
refine(YWJ C z _ _ _(YlnE C z(terminal+row_cost e c)(e+row_cost e c)tx out m M H(YlQZ C terminal Ybf z e c Pay Back _)(YlnD C terminal Ybf z e c Pay Back _)Ts Slot Cell)_).
1,2:intros st At;destruct(All st At(N.le_0_l _))as(ptr&d&P&Sd&Sum);exists ptr,d;split;[exact P|split;[exact Sd|exact Sum]].
unfold Ymkb;assert(X:tail_once(terminal+row_cost e c)(e+row_cost e c)(w2n m)=terminal+row_cost e c+e*w2n m+tail_cost e(w2n m)c)by(unfold tail_once,tail_cost;ring).
rewrite X;apply N.le_refl.
Qed.
  Definition Y6x:N:=Eval vm_compute in 19*6291456+300000.
Definition Ymkd:N:=Eval vm_compute in economical_price+row_fixed+(YA YJy+Y6x)*1747626+Y6x*1966078+tail_cost 0 0 0+(YA outer_loop+row_fixed)*1966078.
Definition system_price:N:=Eval vm_compute in YmkZ 0 0+Ymkd+YmkF.
Print Ymkd.
Print system_price.
Lemma list_top a m d:YmkI a m d<=6291456.
Proof. unfold YmkI;destruct(N.eqb d 0);[apply N.le_refl|]. apply N.Div0.div_le_upper_bound;lia. Qed.
Lemma Ymke:YA YJy<=100000.
Proof. vm_compute;discriminate. Qed.
Lemma Ymkf L:L<=6291456 ->Qeou.lean_price L<=Y6x.
Proof.
intro H;eapply N.le_trans;[apply Qeou.lean_price_small|].
change Y6x with(19*6291456+300000);lia.
Qed.
  Local Opaque YmkZ Ymkd YmkF YmkG Y6x Ymkb system_price YmkI.
Lemma Ymkg {A}(P:A ->_ ->_ ->_ ->_ ->Prop):(forall a,covered_starts(P a)) ->covered_starts(fun input ctxt s0 k=>forall a,P a input ctxt s0 k).
Proof.
intros H input Gas out events Run Cov R P0 G L ctxt s0 k res t C D E O a.
exact(H a input Gas out events Run Cov R P0 G L ctxt s0 k res t C D E O).
Qed.
Section Systems.
  End Systems.
End Qeox.
Module Qeoy.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt QXS QdTj Q8E.
Import QdWs IRPreSettled.
Import words alignment.
Import Qao QT.
Import option.
Import QN QT.
Import Qao FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QdPt QXS Q8E QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qeoa Qeob Qeox.
  Definition list_unit:N:=Eval vm_compute in(YA outer_loop+row_fixed+Y6x)/128+1.
Definition list_inner:N:=Eval vm_compute in(YA YJy+Y6x)/144+1.
Definition pair_flat:N:=Eval vm_compute in economical_price+row_fixed+tail_cost 0 0 0.
Definition pair_byte:N:=Eval vm_compute in list_unit+list_inner+list_slope.
Print pair_byte.
Lemma affine_parts m c d a b i j:128*m+144*c<=d ->a<=i*128 ->b<=j*144 ->a*m+b*c<=(i+j)*d.
Proof.
intros D A B;rewrite N.mul_add_distr_r.
apply N.add_le_mono.
- eapply N.le_trans;[apply N.mul_le_mono_r;exact A|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
- eapply N.le_trans;[apply N.mul_le_mono_r;exact B|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
Qed.
Local Opaque Y6x list_unit list_inner list_slope.
Lemma tail_arith a b g h i j k l p q r:a<=b+g+h ->i<=j+k ->g+l+k<=p ->h<=q ->r+i+l+a<=r+j+b+(p+q).
Proof. lia. Qed.
Lemma tail_linear e m c d:128*m+144*c<=d ->e<=Y6x -> (YA YJy+e)*(m*c)<=list_slope*d ->Ymkb economical_price e m c<=pair_flat+pair_byte*d.
Proof.
intros D E P;unfold Ymkb;pose proof(Ymka e m c)as T.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:YA outer_loop+row_fixed+Y6x<=list_unit*128)by(vm_compute;discriminate).
assert(B:YA YJy+Y6x<=list_inner*144)by(vm_compute;discriminate).
pose proof(affine_parts m c d(YA outer_loop+row_fixed+e) (YA YJy+e)list_unit list_inner D ltac:(lia)ltac:(lia))as K.
change pair_flat with(economical_price+row_fixed+tail_cost 0 0 0).
change pair_byte with(list_unit+list_inner+list_slope).
rewrite(N.mul_add_distr_r(list_unit+list_inner)).
rewrite(N.mul_add_distr_r _ e m)in K.
exact(tail_arith _ _ _ _ _ _ _ _ _ _ _ T Row K P).
Qed.
End Qeoy.
Module Qeoz.
Import Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 Q7a QGs Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk.
Import QdO QEc.
Import QpH QQj QWc QPv QmH QBj QlO QVm QUK QBs QqH QAW QV2 Qa9.
Import QKs QTs.
Import Qas QeN Qat QaT QWD QN QT QJ QaQ Qap Qab Qef Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 Q7a QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qas QeN QT QJ Qab QpH QqH QPv QBj QQj QBs QN Qat QAW QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO.
Import QEc QUQ QTs QWk QaT QVg Qsj QqH Qab Qat QH1 QEL Qcox Q7Z QWD QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdIv.
  Import QdyY.
End Qeoz.
Module Qep0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qem QeN Qcl Qcn Qfl Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdyZ Qdya Qdyz Qeok Qeos Qeoz.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
End Facts.
End Qep0.
Module Qep1.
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
Import QN QT QU Qa7 QmZ Qax QQ Qad Qbe Qr7 QaQ Qgw QHH QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QQ QWq.
Import list.
Import Qvg.
Import QN QT QU Qda Qbe Qf0 Q1d QaN Qab QsX Q5M QZ QaQ Qgw QQ Qad Qax QJ QWq Qef.
Import panSem.
Import QeN QbX QG QJ QaX QQ Qay QT QU QN QdH QaP Qax QaN Qab Qad QZ QsX QeQ QbM Qr7 Qap Qbe QgI Qa7.
Import words alignment.
Import QG QQ QJ QN QT QU Qby QaH QaX Qad QaT QZ Qax QhI QbY Qab Qat QfS Qa9 QbX QfF Qgk Qap.
Import Qee.
Import option.
Import Qay QbM Qda QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker Qann.
Import alist.
Import QcK Qks Q5r.
Import QiB QaN Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qet Qbt Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL Qas QZ QQf Qat Qby QN QT QJ QU QG QQ QaX QaT Qab QbX.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import QNI Qb1F QZ QQ QaH Qgk QJ Qab QfF QN Qby.
Import Base.
Import Qas QZ QaM Qgk QfF Qat Qad QU Qay Qby QiB QcYc QcYd QT QQ QaH QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH Q8h Qas Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qet.
Import QgM.
Import ProtectedGlobal.
Import QaM Qlc QCF Quj Qbt QAR Qa3 QCl QCy QDk QkO QbX QtK QaN QmZ.
Import MessageFields.
Import QIY.
Import QG2 QHj QG QaH QT Qax QU Qap QN QQ Qay QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qad Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC Qgw.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import Qow QOD Qha QhA Qkb QzZ QfF QUk QgM QbX Qr7 Qhl Qa9 Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QaN QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qax Qbt SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qad Q2V QRp QcK.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj QfS QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA Qet QgM Qwt QCF QAR QCl QCy QDk QOb QOo Qda QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Ql3 Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qks Qat QEH.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qax Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qbt QRk QhD.
Import Qef.
Import Q7l QbRy QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG Qay QaX QT Qqb QaMp QAJ QQ QaN QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QG QkV.
Import Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qkh QZ Qab QfW Qfp Ql5 Qa2 QoP Qbp Qay QaP Qjv QQ QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7.
Import QcoA QcoB QrQ QcoD QcoE.
Import QcXW.
Import FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4.
Import QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qay Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol.
Import BBCopy.
Import QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q7Y.
Import Qc3z QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh.
Import Qcpy Qq5 QciK Qcqh.
Import Qcpk Qcpl.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX Qax QhI QfS Qbe QlT QCf QlO Qgw QaN Qbt QiF Qnj Qha QgV Qkb QiP Qks.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QdO Qab QaQ QT QU QQ QJ QN QED Qat QiN QZ Qas QG QaT Qad QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH.
Import Qq2 Q7r Q5P Qhv QSB QbY QfA QKn Qcpr QXq QPz QcqK Qsj Q9C.
Import QQb QcqP QG QJ QN QT QU QQ QbY QZ Qad Qh5.
Import QY9 QcqI Qax QaX.
Import QaZc QaYF.
Import QQb.
Import QZ Qa9.
Import QcK QaQ QU QED Qdc Qlc QdO Qqh QJ Qab QQ QG QN QT Qad QaT QcvS QcvU Qctd QC6 Q5P Q1J Qat QdE8 Qc3r Qr5 QKn QcqK QPz QcqJ QcJ QdEE QcvM QcvY QcvZ QdDs QdDt QdDu QdE4.
Import Qh5 QeN ProtectedGlobal.
Import SiteTracker Q9C Qq2 QXq.
Import QTO QTi Qyj Qsj Qhv QdE9 QdDo QdEF QaM QdE7 QdEB QdEC QdEG QdEH QdEA QdEe QdF0 QdFw.
Import QdG0 QdBz Qat.
Import QaP QeQ QU QT QN QQ Qds Qfl Qyl Qay QJ QbM QaT Qat Qax QZ QcJI QcJM QdF0 QcJw QNJ.
Import QdDo QdG0 QcJg QcJq QdIf QdKM QrN QdKQ QdKS QTP.
Import Qsx QoT Qhj Qem Qet QeQ Qg2.
Import QAf QbM QaP.
Import IRPreSettled.
Import Q5M QarK Qm0 Qda Qbe Qf0 Q1d.
Import Qgw QHH QG.
Import QN QgM QZ7 QWO Qks.
Import Qay QiF Qa7 Qap Ql3 QgI QdH Qr7 Q6R Q8B QsX QYL Qhl QaBh Qbt Qnj Qha QgV Qkb QiP.
Import QqU SiteTracker Qjy Qax.
Import QJ QaN Qef Qvg Qab QaM QT QU Qad.
Import QaQ ProtectedGlobal.
Import QaT.
Import Q0l QSw QZ Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVZ QdVb.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVc Qdhb Qet QzV.
  Section Still.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Definition still s(p:prog 64):=mapped s ->has_heap s ->forall t r,evaluate(p,s)=(r,t) ->settles r=true ->room s<room t+80 ->room t=room s.
Definition quiet_heap(p:prog 64):bool:=ProtectedGlobal.globals_check(strlit "heap_ptr")(ProtectedGlobal.routine_keeps_global(strlit "heap_ptr")8)p.
Lemma still_quiet s p:quiet_heap p=true ->still s p.
Proof.
intros Q M _ t r E _ _.
pose proof(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(ProtectedGlobal.Yuj(strlit "heap_ptr")8)p Q s t r(proj1 M)E)as Eq.
unfold room,YoG;rewrite Eq;reflexivity.
Qed.
Lemma still_takes s p d:@takes F p d ->80<=d ->still s p.
Proof. intros T Le M H t r E S R;destruct(T s t r M H E S)as(X&_);lia. Qed.
Lemma still_dec s key sh e q:floor_ok q=true ->(forall v,eval s e=Some v ->shape_of v=sh ->still(set_var key v s)q) ->still s(Dec key sh e q).
Proof.
intros Fl Q M H t r E S R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:Ve;[|injection E as<- <-;discriminate S].
destruct(bool_decide _)eqn:Bs;[|injection E as<- <-;discriminate S].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
exact(Q v eq_refl(eq_sym Shp)M H z o B S R).
Qed.
Lemma still_seq s p q:floor_ok p=true ->floor_ok q=true ->still s p ->(forall u,evaluate(p,s)=(None,u) ->mapped u ->room u=room s ->still u q) ->still s(Seq p q).
Proof.
intros Fp Fq P Q M H t r E S R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:L;destruct o as[o|].
- injection E as<- <-;exact(P M H u _ L S R).
- pose proof(YI _ _ _ _ L M)as Mu.
destruct(YdS p s u None Fp M H L eq_refl)as(Ru&Hu).
destruct(YdS q u t r Fq Mu Hu E(YGi r S))as(Rt&_).
pose proof(P M H u None L eq_refl ltac:(lia))as X.
pose proof(Q u eq_refl Mu X Mu Hu t r E S ltac:(lia));lia.
Qed.
Lemma still_if s e p q:still s p ->still s q ->still s(If e p q).
Proof.
intros P Q M H t r E S R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;discriminate S].
destruct(negb _);[exact(P M H t r E S R)|exact(Q M H t r E S R)].
Qed.
Definition still_call s f args:=forall body ls rt,QJ.entry_call s f args body ls rt ->stays s ls body/\still(set_locals ls(dec_clock s))body.
Lemma still_bind s key sh f args q:floor_ok q=true ->still_call s f args -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->room z=room s ->still(set_var key v(set_locals(locals s)z))q) ->still s(DecCall key sh f args q).
Proof.
intros Fq P Q M H t r E S R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(P body ls rt En)as(Fb&Pb).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct o as[[]|];try(injection E as<- <-;discriminate S).
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
pose proof(YI _ _ _ _ B M)as Mz.
destruct(Fb M H _ z B)as(Rz&Hz).
lazymatch type of E with context[evaluate(q,?entry)] =>destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(YdS q entry y o2 Fq Mz Hz Qe(YGi _ S))as(Ry&_);change(room entry)with(room z)in Ry end.
change(room s<room y+80)in R;change(room y=room s).
pose proof(Pb M H z _ B eq_refl ltac:(change(room s<room z+80);lia))as X;change(room z=room s)in X.
pose proof(Q body ls rt _ z En B Mz X Mz Hz y o2 Qe S ltac:(change(room z<room y+80);lia))as Y;change(room y=room z)in Y;lia.
Qed.
End Still.
Ltac s_quiet:=apply still_quiet;vm_compute;reflexivity.
Ltac s_bind:=lazymatch goal with|-still ?s(DecCall ?k ?h ?f ?l ?q)=>refine(still_bind s k h f l q(eq_refl:floor_ok q=true)_ _)end.
Ltac s_dec:=lazymatch goal with|-still ?s(Dec ?k ?h ?e ?q)=>refine(still_dec s k h e q(eq_refl:floor_ok q=true)_)end.
Ltac s_seq:=lazymatch goal with|-still ?s(Seq ?p ?q)=>refine(still_seq s p q(eq_refl:floor_ok p=true)(eq_refl:floor_ok q=true)_ _)end.
Ltac s_if:=lazymatch goal with|-still ?s(If ?e ?p ?q)=>refine(still_if s e p q _ _)end.
Section Pieces.
Context {F:Type}.
Implicit Types s t:state 64 F.
Lemma get_still s args:mapped s ->still_call s(strlit "htab_get")args.
Proof.
intros M body ls rt En;pose proof(Yte s "htab_get" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|s_quiet].
Qed.
Definition ensure_test:prog 64:=If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip.
Lemma ensure_still s:still s(Yh guestFn_bal_ensure_account).
Proof.
change(still s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")](Seq ensure_test YDp))).
intros M H;revert M H;intros M H;refine((_:still s _)M H);s_bind;[exact(get_still s _ M)|intros b ls rt v z _ _ _ _].
s_seq;[s_quiet|intros;exact(still_takes _ _ _ YlRN ltac:(vm_compute;discriminate))].
Qed.
  Definition roomy s(l:word 64)(n:N):Prop:=exists data cap,YeR s l data n cap/\0<cap/\w2n data+cap*40<=w2n Yy.
Lemma Ymkh s out l data used slots:YLA s out l data used slots 40 ->roomy s l used.
Proof. intros(Ve&_&Cap&_&_&_& (_&Hi));exists data,slots;split;[exact Ve|split;[exact Cap|exact Hi]]. Qed.
Lemma roomy_same s t l n:memory t=memory s ->roomy s l n ->roomy t l n.
Proof. intros E(d&c&Ve&R);exists d,c;split;[|exact R];unfold YeR,Yl in*;rewrite E;exact Ve. Qed.
Lemma push_still s l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->roomy s l n ->still s(Yh guestFn_lst_push).
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body].
s_dec;intros v Ev _;destruct Li as(data&cap& (_&Nn&Cp) &Pos&Hi).
pose proof(YEN s l 8 _ v L Nn Ev)as ->.
s_dec;intros v2 V2 _.
pose proof(YEN(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with|-still ?w _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(Ey:Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact E. }
assert(My:mapped y)by exact M;clearbody y.
s_seq;[|intros;s_quiet].
s_if;[|s_quiet].
intros _ Hy t r Run S R;exfalso.
lazymatch type of Run with evaluate(DecCall ?k ?h ?f ?a ?q,_)=_=>assert(T:room t+80<=room y);[|lia];revert Run;rewrite evaluate_eqn;cbn[evaluate_body];intro Run end.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Ag;[|injection Run as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lk;[|injection Run as<- <-;discriminate S].
destruct(clock y=?0)eqn:Z;[injection Run as<- <-;discriminate S|];rewrite ?fix_clock_evaluate in Run.
rewrite(proj1 My)in Lk.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lk)as(w& -> &Hw& ->).
destruct(evaluate(Yh guestFn_alloc,_))as[o z]eqn:B;destruct o as[[]|];try(injection Run as<- <-;discriminate S).
destruct(andb _ _)in Run;[|injection Run as<- <-;discriminate S].
destruct(YTL(set_locals ls(dec_clock y))z w _ My Hy Hw B)as(Drop&Hz).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in Ag;unfold Ya in Cy,Ey;rewrite Cy,Ey in Ag;cbn in Ag.
rewrite !word_mul_n2w in Ag;injection Ag as<-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia.
lazymatch type of Run with context[evaluate(?q,?en)] =>destruct(evaluate(q,en))as[o2 x]eqn:Qe;injection Run as<- <-;destruct(YdS q en x o2 ltac:(vm_compute;reflexivity)(YI _ _ _ _ B My)Hz Qe(YGi _ S))as(Ry&_);change(room en)with(room z)in Ry end.
lazymatch goal with|-room ?w+80<=_=>change(room w)with(room x)end;nia.
Qed.
Lemma upsert_still s l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->roomy s l n ->still s(Yh guestFn_lst_upsert_idx).
Proof.
intros M L E Li.
change(still s(Dec(strlit "n")One(YjY(strlit "l")8)(Dec(strlit "p")One(YjY(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0)) (Seq YwP Y86))))).
s_dec.
intros v V _.
pose proof Li as(data&cap& (D0&Nn&_) &_&_).
pose proof(YEN s l 8 _ v L Nn V)as ->.
s_dec;intros v2 V2 _.
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data v2 L1 D0 V2)as ->.
s_dec;intros v3 V3 _.
cbn[eval]in V3;injection V3 as<-.
lazymatch goal with|-still ?w _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l/\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|exact E]. }
assert(My:mapped y)by exact M;pose proof(roomy_same s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw&Ey).
s_seq;[s_quiet|].
intros q R Mq _.
pose proof(YFJ YwP eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(roomy_same y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Y86;s_bind;[|intros;s_quiet].
intros body ls rt En;pose proof(Yte q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l/\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs&A&Lk&_);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;split;reflexivity. }
exact(push_still(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(roomy_same q _ l n eq_refl Lq2)).
Qed.
End Pieces.
Section Jump.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Types s t:state 64 F.
Theorem Ymki s rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->still s(Yh guestFn_add_storage_write).
Proof.
intros Inv M Hh Acc Outer A K I;rewrite add_body_exact.
s_bind.
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
apply ensure_still. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-still ?w _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
s_dec.
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yj z=Yj en).
{ destruct(Ye8r en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r&Hr) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
s_bind;[exact(get_still s2 _ M2)|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-still ?w _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;s_dec.
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-still ?w _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
s_seq.
{ unfold add_test;s_if;[exact(still_takes _ _ _ YlRO ltac:(vm_compute;discriminate))|s_quiet]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24/\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;s_bind;[|intros;s_quiet].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
lazymatch goal with|-still ?w _=>refine(upsert_still w lw used Mu eq_refl eq_refl _)end.
refine(roomy_same s2 _ lw used _(Ymkh s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Jump.
End Qep1.
Module Qep2.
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
Import QN QT Qbe Qf0 Qab QaQ QQ.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QtM Qab.
Import lemmas.
Import Q0l Qa9 Qat QQ Qayi QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qac QeN Qat.
Import SiteTracker Qjy.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qayi QdgU QdVb QdhY Qeon.
Open Scope N_scope.
Import IRPreSettled.
  Section Insert.
Context {F:Type}.
Implicit Types s y z start:state 64 F.
Lemma Ymkj start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->YSf y ->Qep1.still y(Yh guestFn_add_storage_write).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&_).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(Qep1.Ymki X origin y src hp R packet dir addr slot idx Before M Hh Acc(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
Theorem Ymkk start z(a b n:N):mapped start ->reached QG.entry_call start Ybf z ->Qdhc.YlRb<=a+b -> (forall y,reached Ybf z(Yh guestFn_add_storage_write)y ->YSf y) -> (forall y,reached Ybf z(Yh guestFn_add_storage_write)y ->calm y(Yh guestFn_add_storage_write)n) ->settled Ybf z a b(Yh guestFn_add_storage_write)n.
Proof.
intros M0 Rz Le Facts Calm;refine(Qdhc.YlRd Ybf z a b n Le _ Calm).
intros s t r Re M H E S.
destruct(N.le_gt_cases(room t+80)(room s))as[Lost|Near];[right;exact Lost|left].
exact(Ymkj start z s M0 Rz Re(Facts s Re)M H t r E S Near).
Qed.
End Insert.
End Qep2.
Module Qep3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ.
Import Qcg ProtectedGlobal Q83 IRPreSettled Qdgo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition removal:=Yh guestFn_remove_storage_write.
Local Abbreviation heap_key:=(strlit "heap_ptr").
Lemma removal_keeps:globals_check heap_key(routine_keeps_global heap_key 8)removal=true.
Proof. vm_compute;reflexivity. Qed.
Lemma remove_at_rate {F} root(start:state 64 F) (a b n:N): (forall s,reached root start removal s ->calm s removal n) ->settled root start a b removal n.
Proof.
intros Calm s t r k At M H E S W.
destruct(@Qdgo.same F s t(globals_check_sound heap_key _(Yuj heap_key 8)removal removal_keeps s t r(proj1 M)E))as[Eq Ht].
split;[|exact(Ht H)].
pose proof(Calm s At M H t r k E S ltac:(rewrite Eq;apply N.le_refl)W)as L.
rewrite Eq;apply N.add_le_mono_r;exact L.
Qed.
End Qep3.
Module Qep4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM QAf.
Import QhT QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdYL Qdhh QhT QiA.
Import Qdha Qdhm QdVb Qdhn.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ybt witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Hypothesis Rest:Ybt witness_rate root start read_rest rest_fee.
Definition small_piece p:=squote read_extra row_quote[]row_rows 10 p.
Definition amount p:=match small_piece p with Some m=>m|None=>0 end.
Lemma piece p:small_piece p=Some(amount p) ->settled root start witness_rate read_extra p(amount p).
Proof. intro H;unfold small_piece in H;exact(Yl5x root start witness_rate read_extra row_quote[]Quote row_rows Rows 10 _ _ H). Qed.
End Index.
End Qep4.
Module Qep5.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qay Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QQ.
Import Qao Qay QT.
Import option.
Import QN QT.
Import QQ Qao Qay FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM QAf.
Import QhT QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qay Qao QQ Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdgo QdYL Qdhh QhT QiA.
Import Qdha Qdhm Qdhn.
Import QT QQ QN QbM Qay.
Import Qsx QoT Qhj Qem QJ QeQ Qao Qg2 QaP Qm0 Qcz Qcg QAf.
Import QzV ProtectedGlobal QdVb Q83.
Import IRPreSettled Qdgo.
  Section Spare.
Context {F:Type}(root:prog 64)(start:state 64 F)(C1 C2 D:N).
Local Abbreviation key:=(strlit "heap_ptr").
Definition spare(p:prog 64)(b:N):=forall(s t:state 64 F)r k,reached root start p s ->mapped s ->has_heap s ->evaluate(p,s)=(r,t) ->settles r=true ->source_work YA p s=Some k ->room t=room s \/k+(C1+C2)*room t+D<=b+(C1+C2)*room s.
End Spare.
Definition unused:N:=2000000000000.
Import Qdgo QdYL Qdhh QhT QiA Qdha Qdhm QdVb Qdhn.
Local Opaque row_quote stride_quote cquote squote Yi.
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Quote:forall p n,row_quote p=Some n ->Ybt witness_rate root start p n.
Hypothesis Rows:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ybt witness_rate root start body n.
Hypothesis Rest:Ybt witness_rate root start read_rest rest_fee.
Local Abbreviation piece:=(Qep4.piece root start Quote Rows).
Definition index_flat:N:=1600000000000.
End Index.
End Qep5.
Module Qep6.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdgb Qdgd Qdge Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdgr QiA.
Import QdVc Qdha QdhZ Q83.
Import ProtectedGlobal.
Definition setter_row(f:mlstring):option N:=if bool_decide(f=strlit "htab_set")then Some QdVR.YJ9 else None.
Definition staged p:=squote 200000000000 stride_quote[strlit "bal_ensure_account"]setter_row 60 p.
Definition insertion:=Yh guestFn_add_storage_write.
Definition amount p:=match staged p with Some m=>m|None=>0 end.
Local Opaque stride_quote squote.
Lemma part {F} root(start:state 64 F)p:staged p=Some(amount p) ->settled root start 0 200000000000 p(amount p).
Proof.
intro Price;unfold staged in Price.
refine(Yl5x root start 0 200000000000 stride_quote[strlit "bal_ensure_account"] (stride_free root start)setter_row _ 60 p _ Price).
intros f ps body rt n Lookup Fl R.
unfold setter_row in R;destruct(bool_decide _)eqn:B;[|discriminate].
apply bool_decide_spec in B;subst f;injection R as<-.
assert(J:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_set"))=Some(Yh guestFn_htab_set))by(vm_compute;reflexivity).
rewrite Lookup in J;injection J as ->.
exact(Yri 0 _ _ _ _ Fl(Ydr _ _ _ _(QdVR.YWs F))).
Qed.
  Definition total:N:=8800000000000.
  End Qep6.
Module Qep7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdYL Qdhg Qdhh.
Import Qeon Qeoo Qeot.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yg6=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qeom.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVW.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yg6 base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yg6=Some n/\n<=lean_price L.
Proof.
exact(YmkY lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yg6 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qep7.
Module Qep8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl Qwq QsZ Quc QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ Quc QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Quc QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhg Qdhh.
Import Qeon Qeoo.
Import Qep7.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Local Opaque quick_call lean_price add_fee remove_body_fee.
Import QdgZ.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
End Facts.
End Qep8.
Module Qep9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdYL Qdhg Qdhh.
Import Qeon Qeoo Qeot.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=50000000000.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra row_quote row_open row_rows(quick_call 0)60 Yg6 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yg6=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+300000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qeom.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVW.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra row_quote row_open row_rows Yg6 base_price.
Lemma lean_checked L:exists n,cquote lean_extra row_quote row_open row_rows(quick_call L)60 Yg6=Some n/\n<=lean_price L.
Proof.
exact(YmkY lean_extra row_quote row_open row_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yg6 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qep9.
Module QepA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS QdTj Qcz.
Import QdWs IRPreSettled Qdgg.
Import words alignment.
Import QU QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdWs QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgT QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QdWs.
Import QdXK IRPreSettled Qdgg.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qeos Qeoj Qeol Qeoo Qeoy Qeoa Qeob Qeox Qdyz Qdyl.
Open Scope N_scope.
Lemma list_tail(sys z:state 64 HostMemory.HostMemory)C d:mapped z ->has_heap z ->pair_at 0 sys z ->YmkQ z 0 0 ->room sys<=room z+d ->Ybt C Ybf z Yg6 economical_price ->normal_paid C Ybf z Yg6 scan_limit -> (forall L,(forall q y,List.In q YtO ->reached Ybf z q y ->Qeoo.compact_entry L y) ->normal_paid C Ybf z Yg6(Qep9.lean_price L)) ->YdR C z Ybf(pair_flat+pair_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Few&Le&All) (tx1&sources&Cz& (out1&m1&D&Ts1&Slot1&Cell1&Le1&Top&Peak&Counts) &Compact)B Term Normal Short.
rewrite Ts in Ts1;injection Ts1 as<-.
pose proof(proj2 Slot1)as O;rewrite(proj2 Slot)in O;injection O as<-.
pose proof(proj2 Cell1)as Read;rewrite(proj2 Cell)in Read;injection Read as<-.
set(c:=N.min D((d-128*w2n m)/144)).
assert(Cbound:128*w2n m+144*c<=d).
{ pose proof(N.Div0.mul_div_le(d-128*w2n m)144);unfold c;lia. }
assert(Actual:forall st,reached Ybf z YgN st ->0<=clock st ->exists ptr a,Ya st(strlit "inner")ptr/\Yan st ptr 24 a/\w2n a<=c).
{ intros st R L.
destruct(All st R L)as(ptr&a&P&Sd&_&S).
destruct(Counts st R L)as(ptr1&a1&P1&Sd1&N1).
unfold Ya in P,P1;rewrite P in P1;injection P1 as<-.
pose proof(proj2 Sd1)as T;rewrite(proj2 Sd)in T;injection T as<-.
exists ptr,a;split;[exact P|split;[exact Sd|]].
apply N.min_glb;[exact N1|apply N.div_le_lower_bound;lia]. }
destruct(N.eq_dec D 0)as[Zero|Pos].
- refine(YWJ C z _ _ _(Ymkc C economical_price z scan_limit tx out m c M H Ts Slot Cell Actual Term Normal)_).
apply tail_linear;[exact Cbound|vm_compute;discriminate|].
assert(c=0)as ->by(unfold c;lia);rewrite !N.mul_0_r;apply N.le_0_l.
- set(L:=YmkI 0(w2n m)D).
specialize(Short L(fun q y I R=>Compact _ _ _ _ Cz(proj2 Slot)(proj2 Cell)Peak Pos q y I R(N.le_0_l _))).
refine(YWJ C z _ _ _(Ymkc C economical_price z(Qep9.lean_price L)tx out m c M H Ts Slot Cell Actual Term Short)_).
apply tail_linear;[exact Cbound|exact(Ymkf L(list_top _ _ _))|].
refine(list_product _ _ _ L _ Cbound _ _).
+destruct(proj1 Peak)as[Zero|[Heap _]];[contradiction|].
unfold L,YmkI;rewrite(proj2(N.eqb_neq _ _)Pos).
pose proof(N.Div0.mul_div_le(251658240-128*0-128*w2n m-144*D)40);unfold c;lia.
+pose proof Ymke;pose proof(Qep9.lean_price_small L);lia.
Qed.
End QepA.
Module QepB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdYL Qdhg Qdhh.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Print lean_price.
Print lean_price.
End QepB.
Module QepC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj Qcz QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcz Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr QvJ.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import Qbx.
Import QdgT QdgZ QdVb Qdyc Qdye Qdyf Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QvJ.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdgo.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Yl6Y else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Yl6Y) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YtO)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:List.In q YtO ->row_quote q=Some n ->Ybt witness_rate root start q n ->floor_ok q=true -> (forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)YlQe q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(Yl66 root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(YdS _ s t r Fl M H E(YGi r S))as(Rt&Ht);split;[|exact Ht].
destruct(YlQg s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X&_);unfold owed in X;rewrite(YGi r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YlQd<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in*;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yg6 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Print lean_price.
End QepC.
Module QepD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl Quc Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QaM QbF QJ QN QUY Qsj QlT Qyj QFF QeN QaT Qat Q3l QBf Q7s Qgc QdPw.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qcl Qcn Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qdhg Qdhh.
Local Opaque row_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
End Facts.
End QepD.
Module QepE.
Import Qc4V.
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
Import SourceSemantics Parameters.
Import Qc4c QVC Qb6p Qb85 Qb87 QaD Qh0 Qb9 Qev Qas Qki QeN Qr5 QZ QT Qc4Z Qb7s Qc4b QU Qb3 Qan Qah Qht QzC Qb6r QCP Qb8b Qc4X Qc4k Qc4Y Qc4W QdG QQ Qba Qc1 Qac Qai Qb8a Qb7w Qaf QJ Qc4d Qab QcTg QcTj Qbv Qaww Q5t QB5 QfO Qlq QY QaJ QaR QN QOH Qb6q Q7I Qb6o Qat SiteTracker QG Qaz QvS QBD QaT QfA Qcv QbU QOQ.
Import Qef QmZ.
Open Scope N_scope.
Import QGf SiteTracker.
Import QbaI.
  Theorem window_tracking_sites(reserve:word 64->N->Prop) {F}(start en b x:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->YbA x msg -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlE YbX x Inv2(Ysy YexG) ->forall q y,lreach YbX x q y ->Inv2 y.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YIY reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(Yvh u v bs tx buf arr msg owns X E Mk)]|exact(YmU u v msg E Su)]|].
split;[split|];[change(Yl(Yj v)tx 16=Yl x tx 16);now rewrite E|intros aw H off I;change(Yl(Yj v)aw off=Yl x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yj v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlE YbX x Inv2 Qb6p.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb6p.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeF YbX x site caller f args body ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
unfold Ysy in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Yqi).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yj caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YZg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yezy start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiRX reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:Yru last bs).
{ apply(Yezw u last bs Origin);[|exact(Y67 last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(load_table(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yf00 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YexF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yj last)eq_refl Old)|exact(CF last(Yj last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yj caller)u eq_refl Pre)Old(CF(Yj caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yeyo start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yez6 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YexH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlE YbX x Inv2(fun f=>Ysy Qaww.scan_readers f||Qb6p.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeGc YbX x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
assert(Pin:Inv2(Yj x)).
{ apply(Frame2 x(Yj x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx]. }
intros q y L.
destruct(YgUB YbX x Inv2 C(fun _=>false)_ Calls(fun p Bad=>ltac:(discriminate Bad))checked_account_scan_writers Pin q y L)as[(Py&_)|(p' &y' &B&_)];[|discriminate B].
apply(Frame2(Yj y)y);[destruct y;reflexivity|exact Py].
Qed.
Theorem window_iteration_sites(reserve:word 64->N->Prop)input ctxt s0 k out en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA x msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->(forall p u,reached YbX x p u ->lower<=clock(snd(evaluate(p,u)))) -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry x ->forall q y,lreach YbX x q y ->Inv2 y.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YN _ _(proj1 M)_ _ Sx)as C.
refine(window_tracking_sites reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Ysy[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(Cut _ _ At)as Time;rewrite Ev in Time;cbn[snd]in Time.
destruct(YhSy input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(YIY reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yvh x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiRW reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl)))))Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yeym u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhTC input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhT5 u fin bs tx msg fence first owns Y(proj1(YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yj fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(Yvh fin(Yj fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YIY reserve fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
pose proof(YtY x u fin tx(Yew owns lo bs arr buf) (YDd x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Ysy in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yeyp u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiRM reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:Yru fin bs).
{ apply(Yezw u fin bs Origin);[|exact(Y67 fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YBC fin bs(Ygb u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhT1 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhT0 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YmU(Yj caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhSw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yj fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Ygb u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YIY reserve fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X(Ygb u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(Yvh fin(Yj fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QepE.
Module QepF.
Import QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QQ QG QY Qab QN QT Qaf QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a QTW QcL Qf0 Qag QSq QzC Qat QaT QbE Qa0.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import Qlq QOQ Qat Qc4r.
  Import Qc5I QbaI QaU QGf QepE.
  Inductive rows_from {F}(g:exp 64)(p:prog 64)(s:state 64 F):state 64 F ->Prop:= |rows_none:rows_from g p s s|rows_next x y r w:rows_from g p s x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->rows_from g p s y.
Lemma rows_clock {F} g p(s x:state 64 F):rows_from g p s x ->clock x<=clock s.
Proof.
induction 1 as[|x y r w Rx IH G Nz Ck E O];[lia|].
pose proof(evaluate_clock _ _ _ _ E)as T;change(clock(dec_clock x))with(clock x-1)in T;lia.
Qed.
Theorem account_row_sites(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b scan_loop first_head ->Yj first_head=Yj b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock hd -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry b ->rows_from outer_guard YbX first_head hd ->Inv2 hd/\reached scan_loop first_head scan_loop hd/\ forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YbX(dec_clock hd)q y ->Inv2 y.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybv b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(Yvh u v bs tx buf arr msg owns X E Mk)];exact(YIY reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YmU u v msg E Su)]|].
exact(YtY b u v tx wanted(conj Dsc W)(YDd u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yj first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YDd b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yj first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:forall x u r,reached scan_loop first_head YbX x ->evaluate(YbX,x)=(r,u) ->(r=None \/r=Some panSem.Continue) ->lower<=clock u ->Inv2(Yj x) ->Inv2(Yj u)).
{ intros x u r It Ev Normal Time[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiM YbX account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct Normal as[-> | ->];[reflexivity|cbn in Ordinary;tauto]);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeBY b x tx(Yo item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(YiY input ctxt s0 k out b _ D Root OutB);exact Nib. }
destruct(YiRZ reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(YtY b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
assert(I0:Inv2 first_head)by(apply(Frame2(Yj first_head)first_head);[destruct first_head;reflexivity|exact Start2]).
assert(Prefix:forall a c,rows_from a c first_head hd ->a=outer_guard ->c=YbX ->Inv2 hd/\reached scan_loop first_head scan_loop hd).
{ clear Rows;intros a c Rs;revert Cut;induction Rs as[|x y' r w Rs IH G Nz Ck B Cont];intros Cut -> ->;[exact(conj I0(reached_root _ _))|].
pose proof(evaluate_clock _ _ _ _ B)as Tick;change(clock(dec_clock x))with(clock x-1)in Tick.
assert(Cx:lower<=clock x)by(lia).
destruct(IH Cx eq_refl eq_refl)as(Ix&Rx).
assert(It:reached scan_loop first_head YbX(dec_clock x))by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
assert(Pd:Inv2(Yj(dec_clock x)))by(apply(Frame2 x);[rewrite Id,YgU9;reflexivity|exact Ix]).
pose proof(Step(dec_clock x)y' r It B Cont Cut Pd)as Py.
split;[apply(Frame2(Yj y')y');[destruct y';reflexivity|exact Py]|].
eapply reached_child;[exact Rx|exact(while_next_run _ _ _ _ _ _ G Nz Ck B Cont)]. }
destruct(Prefix _ _ Rows eq_refl eq_refl)as(Ih&Rh);split;[exact Ih|split;[exact Rh|]].
intros w r0 v G Nz Ck Ev0 Cont0 Late q y Lb;pose proof Ih as Ix;pose proof Rh as Rx;rename hd into x0.
set(x:=dec_clock x0)in*.
assert(It:reached scan_loop first_head YbX x)by(eapply reached_child;[exact Rx|exact(while_body_run _ _ _ _ G Nz Ck)]).
assert(Prior:Inv(Yj x)/\Carry(Yj x))by(apply(Frame2 x0);[unfold x;rewrite Id,YgU9;reflexivity|exact Ix]).
destruct Prior as[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeBY b x tx(Yo item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(YiY input ctxt s0 k out b _ D Root OutB);exact Nib. }
assert(TimeAll:forall p u,reached YbX x p u ->lower<=clock(snd(evaluate(p,u)))).
{ intros p u R;pose proof(YaP _ _ _ _ R)as T;rewrite Ev0 in T;cbn[snd]in T;lia. }
pose proof(window_iteration_sites reserve input ctxt s0 k out en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P TimeAll CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx q y Lb)as((End&Du&Wu) &Cu).
exact(conj(conj End(YtY b x y tx wanted(conj Dsc W)(conj Du Wu)))Cu).
Qed.
End QepF.
Module QepG.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz QvS QdZ QGf Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc QGf Qlq QN Qat QG Qaz QvS QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QGf QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX QdgU.
Import QepF QvS Qht SiteTracker QGf.
    Lemma row_key input ctxt s0 k(out en b first_head hd y:state 64 HostMemory.HostMemory)bs tx msg fence first owns q w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b(While outer_guard YbX)first_head ->reached(While outer_guard YbX)first_head(While outer_guard YbX)hd ->eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->lreach YbX(dec_clock hd)q y ->Y7 y bs tx msg fence first owns ->FLOOKUP(globals y)(strlit "sk_buf")=Some(ValWord(YE bs)).
Proof.
intros D start Root Sys Build Visit Rh G Nz Ck Ly Rt.
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ G Nz Ck))as It.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Build)(reached_trans _ _ _ _ _ _ Visit It))(SiteTracker.Y8 _ _ _ _ Ly))as Path.
destruct(Qr5.Yo3 input ctxt s0 k out q y D Root Path)as(bs' &B&Sk).
destruct Rt as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&B2&_).
rewrite B in B2;injection B2 as ->;exact Sk.
Qed.
Definition account_row_facts {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(reserve:word 64->N->Prop),YoQ reserve y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\Yc3 y bs tx buf arr msg owns X/\YbA y msg/\ exists lo hi,owns=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)lo hi/\ Yaj bs tx/\FLOOKUP(globals y)(strlit "sk_buf")=Some(ValWord(YE bs)).
Definition rows_known {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YbX first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YbX(dec_clock hd)q y ->account_row_facts y.
Theorem account_directory packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->rows_known lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(rows_clock _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx)))))))))).
Qed.
End QepG.
Module QepH.
Import Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 Q7a QGs Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QpH QQj QWc QPv QmH QBj QlO QVm QUK QBs QqH QAW Qb5 QV2 Qa9.
Import QKs QTs.
Import Qev Qas QeN QG QGf Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef Qcn3 Q8k Qcn2 Qcn4 QmO QlT QA2 QR3 Q7a QGs Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qb5 Qev Qas QeN QT QJ Qab QpH QqH QPv QBj QQj QBs QGf QN Qat QG QAW Qcv QbU Qae QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QdO.
Import QEc QUQ QTs QWk QaT QVg Qsj QqH QtW Qag Qaf QY Qab Qae Qat Qb5 QH1 QEL Qcox Q7Z QGf QWD QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX QdgU.
Import QepF SiteTracker QGf.
  Import Qc4a QepG QrC Qb6I Qb5 Qau.
  Definition index_site {F}(y:state 64 F):Prop:=exists hp r buf,Yn y hp/\FLOOKUP(globals y)Ybm=Some(ValWord buf) /\w2n buf+64<=dimword 64/\ FLOOKUP(globals y)(Yag false)=Some(ValWord(Yo r)) /\Yaw r=28/\YaB y hp r/\ forall c n,YV r c n ->YU c n buf 64.
Definition indexed_row_facts {F}(y:state 64 F):Prop:=account_row_facts y/\index_site y.
Definition indexed_rows {F}(lower:N)(first_head:state 64 F):Prop:=forall hd,rows_from outer_guard YbX first_head hd ->forall w r v,eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->evaluate(YbX,dec_clock hd)=(r,v) ->(r=None \/r=Some panSem.Continue) ->lower<=clock v ->forall q y,lreach YbX(dec_clock hd)q y ->indexed_row_facts y.
Lemma row_index input ctxt s0 k(out en b first_head hd y:state 64 HostMemory.HostMemory)reserve bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X q w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b(While outer_guard YbX)first_head ->reached(While outer_guard YbX)first_head(While outer_guard YbX)hd ->eval hd outer_guard=Some(ValWord w) ->w<>n2w 0 ->clock hd<>0 ->lreach YbX(dec_clock hd)q y ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->w2n buf+64<=w2n tx ->YoQ reserve y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->index_site y.
Proof.
intros D start Root Sys Build Visit Rh G Nz Ck Ly KB Hi Rx.
pose proof(reached_child _ _ _ _ _ _ Rh(while_body_run _ _ _ _ G Nz Ck))as It.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit It)(SiteTracker.Y8 _ _ _ _ Ly))as Path.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as Cb.
assert(Ky:FLOOKUP(globals y)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope Path));exact KB. }
destruct Rx as((_& (hp&segments&records&zones&old&fresh&index&H&_&_&_&_&_&_&Nm&Sz&_&Rd&_&Ap&_)) &_).
exists hp,index,buf;split;[exact H|split;[exact Ky|split;[pose proof(w2n_lt tx);lia|split;[exact Nm|split;[exact Sz|split;[exact Rd|]]]]]].
intros c n0 Seg;apply or_comm;exact(Ap buf 64 c n0(conj eq_refl eq_refl)Seg).
Qed.
Lemma index_site_clock {F} c(y:state 64 F):index_site(Ycw c y) ->index_site y.
Proof.
intros(hp&r&buf&H&K&Fit&Nm&Sz&Rd&Ap);exists hp,r,buf.
split;[exact H|split;[exact K|split;[exact Fit|split;[exact Nm|split;[exact Sz|split;[|exact Ap]]]]]].
exact(Yeuz(Ycw c y)y eq_refl eq_refl eq_refl hp r Rd).
Qed.
End QepH.
Module QepI.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QG Qaz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX QdgU.
Import QepF Qht SiteTracker.
  Import QepG QepH.
Theorem account_index_directory packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->indexed_rows lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(rows_clock _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
split;[do 18 eexists;exists X;eexists;exact(conj Rx(conj Wx(conj Sx(ex_intro _ packet(ex_intro _ stop(conj eq_refl(conj Ord(row_key input ctxt s0 fuel out en b first_head hd y bs tx msg fence first _ q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly(proj1(proj1 Rx))))))))))|].
exact(row_index input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly KB Hi Rx).
Qed.
End QepI.
Module QepJ.
Import QaQ Qap Qef Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ QpH QPv QBj QQj QBs QCc QN QG Qaz QAW Qcv QbU QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QdgX QdgU.
Import QdjP Qht SiteTracker.
  Import QdjQ QdkE QdwK Qdwf.
Theorem Ymkl packet input ctxt s0 fuel(sys en b first_head:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->keyed_rows lower first_head.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 NibOrder Sponge PL Key BO Bound BA Prior Sites Cached hd Rows wq rq vq Gq Nzq Ckq Evq Contq Lateq.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(rows_clock _ _ _ _ Rows);pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
destruct Init as(X0&_&Reg0&Mk0).
destruct(account_row_sites _ input ctxt s0 fuel out en b first_head hd bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)(fun _ _=>False)(fun _=>True)D Base Root Sys Build Visit Entry1 KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia) (fun _(J:False)=>False_ind _ J) (fun _(J:False)=>False_ind _ J)Msg(ex_intro _ X0(conj(fun _ _(J:False)=>False_ind _ J) (conj Reg0 Mk0)))KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable(fun _(J:False)=>False_ind _ J)U P)as(_&Rh&All);[pose proof(evaluate_clock _ _ _ _ Evq)as Late1;change(clock(dec_clock hd))with(clock hd-1)in Late1;lia|try(repeat intro;exact Logic.I)..|exact Rows|].
intros q y Ly;destruct(All _ _ _ Gq Nzq Ckq Evq Contq Lateq q y Ly)as((((X&_&Rx&Wx) &Sx) &_) &_).
exact(Ylls input ctxt s0 fuel out en b first_head hd y _ bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ X q _ D Root Sys Build Visit Rh Gq Nzq Ckq Ly KB Before Hi Rx).
Qed.
End QepJ.
Module QepK.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QNZ QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QNZ QeN.
Import SiteTracker QdjP QdvJ QrC.
Import QdvL QdjQ QdkE QepI.
  Import QdwK Qdwf QepJ.
Lemma Ymkm {F} c(y:state 64 F):key_site(Ycw c y) ->key_site y.
Proof. intro H;exact(Yllr(Ycw c y)y H eq_refl). Qed.
Definition Ymkn {F}(lower:N)(s:state 64 F):Prop:=forall u,reached YhQ s(While outer_guard YbX)u ->Yj u=Yj s ->keyed_rows lower u.
Lemma Ymko {F} c(s:state 64 F):Ymkn c(Ycw c s) ->Ymkn 0 s.
Proof.
intros H u R E hd Rows w r v G Nz Ck Ev Cont _ q y L.
apply(Ymkm c).
refine(H(Ycw c u)(Yg3 c _ _ _ _ R)E(Ycw c hd)(more_rows c _ _ _ _ Rows)w r(Ycw c v)_ Nz _ _ Cont _ q _ _).
- unfold Ycw;rewrite eval_set_clock;exact G.
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;apply YHf;[exact Ev|destruct Cont as[-> | ->];discriminate].
- unfold Ycw;cbn;lia.
- rewrite YN2 by exact Ck;exact(more_lreach c _ _ _ _ L).
Qed.
Theorem Ymkp input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(s:S),reached QG.entry_call start Yae sys ->reached Yae sys YhQ s ->Ymkn(lower+1)s.
Proof.
intros D start U P Scans sys s Root At fh Vs Fs hd Rs ww rr vv Gg Nz Ck Ev Cont Late.
assert(Tz:lower+1<=clock fh)by(pose proof(rows_clock _ _ _ _ Rs);pose proof(evaluate_clock _ _ _ _ Ev)as T;change(clock(dec_clock hd))with(clock hd-1)in T;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(builder_origin sys s(YN _ _(proj1 M)_ _ Root)At)as(inc&b&Route&Build&Frame&Enter&Fb).
pose proof(reached_trans _ _ _ _ _ _ Enter Vs)as Visit;pose proof(eq_trans Fs Fb)as Entry.
pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(Ymkl out input ctxt s0 k sys inc b fh bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before hd Rs ww rr vv Gg Nz Ck Ev Cont Late).
intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem Ymkq:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YhQ s ->Ymkn 0 s).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(Ymko 1 z(Ymkp input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At))).
Qed.
End Facts.
End QepK.
Module QepL.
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
Import QU QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem Qgc.
Import Qj2 QJ QY QeQ Qao Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QaL QeN QyL QNZ Qcg Qac QdPt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdKs QdPw.
Import HostMemory.
Import Qfl IRBackCapBuilderShift.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QCZ QdjP QdvQ QdkE Qdw5 Qdlx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
  Local Opaque least_rate.
Import Qdw4 SiteTracker Qdve IRPreSettled.
Import QY.
Lemma rows_reached {F} g p(s x:state 64 F):rows_from g p s x ->reached(While g p)s(While g p)x.
Proof.
induction 1 as[|a b r w R IH G N E A B];[apply reached_root|].
exact(reached_child _ _ _ _ _ _ IH(while_next_run _ _ _ _ _ _ G N E A B)).
Qed.
Definition row_budget {F:Type}(C fee:N)root(start:state 64 F):Prop:=forall x:state 64 F,reached root start YbX x -> (forall q y,lreach YbX x q y ->indexed_row_facts y) -> (forall q y,lreach YbX x q y ->Y97 y) -> (forall q y,lreach YbX x q y ->QdwK.key_site y) ->settled YbX x 0 C YbX fee.
Section Price.
Variable fee:N.
Definition low_price m tail:N:=YA YhQ+(YA YKn+(YA YLS+(YA Y08+ (1+((Qdtb.account_row_price+YA account_loop+(YA account_loop+fee)*m)+tail))))).
Local Opaque Qdtb.account_row_price.
Theorem low_counted {F}(C:N)(s:state 64 F)tail tx acc m:@row_budget F C fee YhQ s ->Ylkc 0 s ->QepK.Ymkn 0 s ->mapped s ->has_heap s ->indexed_builder 0 s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s tx 16 acc ->Yan s acc 24 m -> (forall z,reached YhQ s Ybf z ->mapped z ->has_heap z ->YdR C z Ybf tail) ->YdR C s YhQ(low_price(w2n m)tail).
Proof.
intros Budget Slabs Keys M H Known Ts Slot Cell Tail;unfold low_price.
pose proof(reached_root YhQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YA YhQ)with(YA(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YKn))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YKn in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(YkvL y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yan z acc 24 m)by exact Cell.
replace(YA YLS)with(YA(Dec(strlit "cap")One(Ye6K(strlit "aw"))Y08))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YLq z _ acc m c Az Cz Vc)as ->.
rewrite YkvK in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YWJ C u _ _ _(YljP C Qdtb.account_row_price YhQ s u(strlit "i")(strlit "cap")YbX fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Yri C _ _ _ _ YkvJ(Ydr _ _ _ _(Qdtb.account_row_work F)))_(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+intros st gv rr tt kk Rows Mt Ht Test NZ Fuel Run Nm Wk.
pose proof(Known u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Facts.
pose proof(Slabs u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as Layout.
pose proof(Keys u(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))eq_refl st Rows gv rr tt Test NZ Fuel Run Nm(N.le_0_l _))as KeySite.
pose proof(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))as Hd.
pose proof(reached_trans _ _ _ _ _ _ Hd(rows_reached _ _ _ _ Rows))as Hst.
pose proof(reached_child _ _ _ _ _ _ Hst(while_body_run _ _ _ _ Test NZ Fuel))as Body.
exact(proj1(Budget(dec_clock st)Body Facts Layout KeySite(dec_clock st)tt rr kk(reached_root _ _)Mt Ht Run ltac:(destruct Nm as[->| ->];reflexivity)Wk)).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop Ybf)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Price.
End QepL.
Module QepM.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qao Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS QdTj Qcz Q8E.
Import IRPreSettled Qdgg.
Import words alignment.
Import QU QQ.
Import Qao QT.
Import option.
Import QN QT.
Import QQ Qao FrameIterationWork QJ.
Import QaM QU Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY Qao QQ Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat.
Import HostMemory.
Import QaL Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc Qj2 QJ QeQ Qao Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QaL QeN Qcg QdPt QXS Q8E QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz Q8E QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK IRPreSettled Qdgg.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qeos Qeol Qeoo Qeoy Qeob Qeox Qdyz.
Open Scope N_scope.
  Definition list_slope:N:=1896611840.
Lemma Ymkr m c d e:128*m+144*c<=d ->128*m+144*c<=251658240 ->e<=19*8192+400000 ->e*(m*c)<=list_slope*d.
Proof.
intros D Heap Cost.
set(s:=128*m+144*c)in*.
assert(Price:s*e<=73728*list_slope).
{ exact(N.mul_le_mono _ _ _ _ Heap Cost). }
pose proof(square_bound(128*m)(144*c))as P.
replace(4*(128*m*(144*c)))with(73728*(m*c))in P by ring.
apply(N.mul_le_mono_pos_l _ _ 73728 ltac:(lia)).
rewrite(N.mul_comm e),N.mul_assoc.
eapply N.le_trans;[apply N.mul_le_mono_r;exact P|].
change(s*s*e<=73728*(list_slope*d)).
rewrite<-N.mul_assoc,(N.mul_comm s(s*e)),N.mul_assoc.
exact(N.mul_le_mono _ _ _ _ Price D).
Qed.
Definition Ymks:N:=516089.
Definition Ymkt L:=19*L+360441.
Lemma Ymku:YA YJy<=39559.
Proof. vm_compute;discriminate. Qed.
Section Terminal.
Variable terminal:N.
Definition list_unit:N:=Eval vm_compute in(YA outer_loop+row_fixed+Ymks)/128+1.
Definition list_inner:N:=Eval vm_compute in(YA YJy+Ymks)/144+1.
Definition pair_flat:N:=terminal+row_fixed+tail_cost 0 0 0.
Definition pair_byte:N:=Eval vm_compute in list_unit+list_inner+list_slope.
Print pair_byte.
Lemma affine_parts m c d a b i j:128*m+144*c<=d ->a<=i*128 ->b<=j*144 ->a*m+b*c<=(i+j)*d.
Proof.
intros D A B;rewrite N.mul_add_distr_r.
apply N.add_le_mono.
- eapply N.le_trans;[apply N.mul_le_mono_r;exact A|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
- eapply N.le_trans;[apply N.mul_le_mono_r;exact B|rewrite<-N.mul_assoc;apply N.mul_le_mono_l;lia].
Qed.
Local Opaque Ymks list_unit list_inner list_slope.
Lemma tail_arith a b g h i j k l p q r:a<=b+g+h ->i<=j+k ->g+l+k<=p ->h<=q ->r+i+l+a<=r+j+b+(p+q).
Proof. lia. Qed.
Lemma tail_linear e m c d:128*m+144*c<=d ->e<=Ymks -> (YA YJy+e)*(m*c)<=list_slope*d ->Ymkb terminal e m c<=pair_flat+pair_byte*d.
Proof.
intros D E P;unfold Ymkb;pose proof(Ymka e m c)as T.
assert(Row:row_cost e c<=row_fixed+(YA YJy+e)*c).
{ unfold row_cost,row_fixed,Ykv1;match goal with|- context[N.max ?a ?b]=>assert(N.max a b<=a+b)by lia;set(x:=N.max a b)in*end;generalize dependent x;intros x Hx;rewrite N.mul_0_r,N.add_0_r;lia. }
assert(A:YA outer_loop+row_fixed+Ymks<=list_unit*128)by(vm_compute;discriminate).
assert(B:YA YJy+Ymks<=list_inner*144)by(vm_compute;discriminate).
pose proof(affine_parts m c d(YA outer_loop+row_fixed+e) (YA YJy+e)list_unit list_inner D ltac:(lia)ltac:(lia))as K.
change pair_flat with(terminal+row_fixed+tail_cost 0 0 0).
change pair_byte with(list_unit+list_inner+list_slope).
rewrite(N.mul_add_distr_r(list_unit+list_inner)).
rewrite(N.mul_add_distr_r _ e m)in K.
exact(tail_arith _ _ _ _ _ _ _ _ _ _ _ T Row K P).
Qed.
Local Transparent Ymks.
Lemma Ymkv(sys z:state 64 HostMemory.HostMemory)C d:mapped z ->has_heap z ->pair_at 0 sys z ->room sys<=room z+d ->Ybt C Ybf z Yg6 terminal ->normal_paid C Ybf z Yg6(Ymkt 8192) ->YdR C z Ybf(pair_flat+pair_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Few&Le&All)B Term Normal.
set(c:=(N.min d 251658240-128*w2n m)/144).
assert(Cbound:128*w2n m+144*c<=N.min d 251658240).
{ pose proof(N.Div0.mul_div_le(N.min d 251658240-128*w2n m)144);unfold c;lia. }
assert(Actual:forall st,reached Ybf z YgN st ->0<=clock st ->exists ptr a,Ya st(strlit "inner")ptr/\Yan st ptr 24 a/\w2n a<=c).
{ intros st R L.
destruct(All st R L)as(ptr&a&P&Sd&Lim&S).
exists ptr,a;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia. }
refine(YWJ C z _ _ _(Ymkc C terminal z(Ymkt 8192)tx out m c M H Ts Slot Cell Actual Term Normal)_).
apply tail_linear;[lia|exact(N.le_refl _)|].
apply Ymkr;[lia|lia|pose proof Ymku;unfold Ymkt;lia].
Qed.
End Terminal.
Print pair_byte.
End QepM.
Module QepN.
Import QJ9 QtP QB0 Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QfA QdZ QGf QcF Qat QaT QU QWD Qbh QeK Q3C QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgT QdgU.
Definition ordered_entry {F}(y:state 64 F):Prop:=YSf y/\ (forall bs buf,FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals y)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n buf/\w2n buf+64<dimword 64).
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ forall q y,List.In q YtO ->reached Ybf mid q y ->lower<=clock y ->ordered_entry y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YBR pl bo lo a).
{ intros a[E|(Top&Sp&Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YBR pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top&Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as<-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yew owns lo bs arr buf a).
{ intros a J;refine(YiyS bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J)); [unfold lo;change(w2n YG)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1&Tb&_&_&_&_&_&_&_& ((Pr&_) &_)) &_) &_).
split.
2:{ intros b0 k0 B0 K0.
pose proof Tb as(((_&_&_&_&_&_&_&_&_&_&_&_&EntryBs&_) &_) &_).
rewrite EntryBs in B0;injection B0 as<-.
rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay)),KeyMid in K0.
injection K0 as<-;pose proof(w2n_lt tx);lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End QepN.
Module QepO.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QepN Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgT QdgU.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->ordered_entry y.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QepO.
Module QepP.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz Qtz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qtz Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QepN QdgT QdgU.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->ordered_entry y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QepP.
Module QepQ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN QdgT QepP Qya Qyq.
  Lemma entry_facts_clock {F}c(y:state 64 F):ordered_entry(Ycw c y) ->ordered_entry y.
Proof.
intros[H Kord];split;[revert H|exact Kord].
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(YYZ(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YKS(Ycw c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Theorem entries_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1<=clock y ->ordered_entry y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(QepP.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_entries:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->ordered_entry y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At q y Q Ry.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(entry_facts_clock 1 y(entries_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At)q(Ycw 1 y)Q(Yg3 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End QepQ.
Module QepR.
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
Import QbY QT Qag QaVL QaVS Qa6 Qbd Qbs QaX QjN QQ QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QbU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qbd QQ QaW QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW QvK Qbd.
Local Opaque functions keeps_key Qag.entry_ok YF1 forallb.
Import QJb.
Local Transparent Yi.
Import QbU QGg.
Lemma Ymkw(start inc:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start YaY inc ->exists d,reached QG.entry_call start Yf4 d.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct(YAq start inc C R)as(o&Init&_).
destruct output_workspace_checks as(_&_&_&Closed&Root&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad Init)as(q&st&K&Reach&Sub).
pose proof(Yc7 Yeg _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
clear Bad;rename st into u;rename Reach into Path.
assert(Mk:Yeg Yev=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yciu HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
exists d;exact At.
Qed.
End QepR.
Module QepS.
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
Import QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QmQ Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qmo Qbs QG.
Import Qd4 QrC.
Theorem startup_more {F} spare(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YcFm p=true ->reached QG.entry_call start p u ->YcC(Ycw spare start)=Ycw spare(YcC start).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcFn YgO _ entry u p(proj1 M0)eq_refl Mark Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(YcFn YnI _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YcFn Yn3 _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YcFn mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YcFn YD5 _ d u p(proj1 Md)eq_refl Mark T4)as(e&Mpt&T5).
unfold YcC;cbn[List.fold_left];rewrite YN2 by exact Fuel.
change(set_locals FEMPTY(dec_clock start))with entry.
change(set_locals FEMPTY(Ycw spare(dec_clock start)))with(Ycw spare entry).
rewrite(YHf spare _ _ _ _ Mem ltac:(discriminate)),Mem;cbn[snd].
rewrite(YHf spare _ _ _ _ Sha ltac:(discriminate)),Sha;cbn[snd].
rewrite(YHf spare _ _ _ _ Sponge ltac:(discriminate)),Sponge;cbn[snd].
rewrite(YHf spare _ _ _ _ SSZ ltac:(discriminate)),SSZ;cbn[snd].
rewrite(YHf spare _ _ _ _ Mpt ltac:(discriminate)),Mpt;cbn[snd].
reflexivity.
Qed.
End QepS.
Module QepT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QQ Qat QJ QT QG QaX Qab Qa9 QxQ.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT QaoR QJ QxQ Qat QG.
Import lemmas.
Import Qbo7 Qbo9 QbY QT QfS QQ QJ QxQ Qat QG QZl QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB QpQ Qdvb Qdvf Qdvg QrC QepS Qb8o QdZ Qgn QjN QZl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ymkx c(start z d:S):mapped start ->base_addr start=n2w Parameters.sourceBase ->reached QG.entry_call start Yf4 d ->YlkO(Ycw c start)(Ycw c z) /\ registry(Ycw c start)(Ycw c z) ->YlkO start z/\registry start z.
Proof.
intros M Base At(Sl&Reg).
pose proof(startup_more c start d Yf4 M Base eq_refl At)as Eq.
destruct(Yf0d start d Yf4 M Base eq_refl At)as(key&_&_&K&Kd&_).
destruct(Yf0d(Ycw c start)(Ycw c d)Yf4 M Base eq_refl(Yg3 c _ _ _ _ At))as(key' &_&_&K' &Kd' &_).
change(FLOOKUP(globals d)YeE=Some(ValWord key'))in Kd';rewrite Kd in Kd';injection Kd' as<-.
assert(Less:forall a,Yc1(Ycw c start)a ->Yc1 start a).
{ intros a(Sp&Ni&Key&Dig);unfold Ybe in Ni;unfold Yis in Dig.
rewrite Eq in Ni,Dig;split;[exact Sp|split;[exact Ni|split;[|exact Dig]]].
intros kb Lookup;rewrite K in Lookup;injection Lookup as<-;exact(Key key K'). }
split.
- destruct Sl as(ws&bs&tab&nib&W&B&N&A&U&L&R&T&H).
exists ws,bs,tab,nib;refine(conj W(conj B(conj N(conj A(conj U(conj L(conj R(conj T _)))))))).
destruct(YlkL _ _ z _ _ _ H(fun _ _=>eq_refl))as(X&Y&Z&F).
refine(conj X(conj Y(conj _ F)));intros a Bound;exact(conj(Less a(proj1(Z a Bound)))(proj2(Z a Bound))).
- destruct Reg as(ws&lo&hi&W& (B&H&Layout) &L).
exists ws,lo,hi;split;[exact W|split].
+split;[exact B|split;[exact H|]].
unfold Yot in Layout;rewrite Eq in Layout;exact Layout.
+intros a Bound;exact(conj(Less a(proj1(L a Bound)))(proj2(L a Bound))).
Qed.
End QepT.
Module QepU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qat QJ QN QT QG Qaf QaX Qab Qbk Qa9 Qan Qc1.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QaoR Qai Qaf QJ QN Qat QG.
Import lemmas.
Import Qbo7 Qbo9 Qaf QbY Qbk QT Qag QfS Qai QJ QY QN Qat QG QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB QpQ Qdds QdeT QdeW.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdeX QdeG Qdds Qddq Qag Quw Qbb Qddr QdeF QcJ Qdef Qdvb.
Import Qdvc Qdvg Qdw0 Qdw1 Qc1 QSq QY Qaf QGg Qcv QbU QeN Qab Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ymky input ctxt s0 k(inc b z:S)bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 1 ->YB QG.entry_call start 1 ->reached QG.entry_call start YaY inc ->reached YaY inc Ybb b ->Yj b=Yj inc ->reached Ybb b Ybf z ->FLOOKUP(globals inc)(strlit "bs")=Some(ValWord bs) -> (forall a,w2n YG<=w2n a ->(forall n,FLOOKUP(globals b)YaF=Some(ValWord n) ->w2n n+64<=w2n a) ->w2n a+8<=w2n bs ->memory z a=memory b a) ->YlkV start inc 2 ->YlkO start z/\ registry start z.
Proof.
intros D start U P R Build Frame Tail Key Keep(c&sys&cell&Rc&First&Time&Cell&W&B&Low).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YAq start inc C R)as(o&Init&To).
pose proof(reached_trans _ _ _ _ _ _ Build Tail)as Go.
pose proof(YN _ _ C _ _ R)as Ci.
destruct code_pins as(_&Ws&_&Bs).
pose proof(proj2(Yaf _ _ Ws YaY inc _ _ Ci ltac:(vm_compute;reflexivity)Go))as Wz.
pose proof(proj2(Yaf _ _ Bs YaY inc _ _ Ci ltac:(vm_compute;reflexivity)Go))as Bz.
destruct(YlMY input ctxt s0 k c sys 1 D U P Rc First ltac:(lia))as(w&bs0&tab&child&kinds&live&W0&Bs0&End&Fa&Slot&Spot).
rewrite Cell in W0;injection W0 as<-.
rewrite B,Bs0 in Key;injection Key as<-.
pose proof Fa as(_&_&Room&_).
destruct(YlLu c cell tab Slot Room)as(F1&F2).
assert(Same:forall a,Yc1 start a ->w2n a+8<=YOO c cell ->memory z a=memory inc a).
{ intros a(Sp&Ni&_)H.
transitivity(memory b a);[apply Keep;[exact Sp| |lia]|exact(f_equal(fun st:S=>memory st a)Frame)].
intros nn G;apply Ni;rewrite(YiY input ctxt s0 k o b _ D Init(reached_trans _ _ _ _ _ _ To Build))in G;exact G. }
split.
- refine(YlkY input ctxt s0 k c sys 1 o Ybf z cell D U P Rc First ltac:(lia)Init(reached_trans _ _ _ _ _ _ To Go)Cell(eq_trans Wz W) (eq_trans Bz B)_).
intros a A _ Bound;rewrite(Same a(proj1 A)Bound);exact(Low c Rc a A Bound).
- pose proof(Yljl input ctxt s0 k c sys 1 inc cell D U P Rc First ltac:(lia) (eq_trans(YbH _ _ _ _ R)(eq_sym(YbH _ _ _ _ Rc))) (eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Rc)))Cell W B Low)as Reg.
refine(Ylji start inc z Reg(YbH _ _ _ _ Go)(reached_byte_order _ _ _ _ Go)Wz _).
intros w G a A _ H;rewrite W,Cell in G;injection G as<-;exact(Same a A ltac:(lia)).
Qed.
End QepU.
Module QepV.
Import Qc1 Qdva QJ9 QtP QB0 Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qaf QY.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH QAW Qzj QV2 Qyq Qa9 QJ9 QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QN Qau QG Qaz QvS QfA QdZ QGf Qat QaT QU QWD.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgU.
  Theorem Ymkz input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->forall a,w2n YG<=w2n a ->(forall n,FLOOKUP(globals b)YaF=Some(ValWord n) ->w2n n+64<=w2n a) ->w2n a+8<=w2n bs ->memory mid a=memory b a.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
pose proof(Yljh input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as KeepBlock.
intros a Sp Ni Top;specialize(Ni nib Nib);apply KeepBlock;[unfold lo;lia|exact Top].
Qed.
End QepV.
Module QepW.
Import Qc1 Qdva Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QG Qaz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QepV QdgU.
Theorem Yml0 packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists ws,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) /\forall a,w2n YG<=w2n a ->(forall n,FLOOKUP(globals b)YaF=Some(ValWord n) ->w2n n+64<=w2n a) ->w2n a+8<=w2n bs ->memory z a=memory b a.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
pose proof(Ymkz input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as Kept.
exists ws;split;[exact(proj1 WC)|exact Kept].
Qed.
End QepW.
Module QepX.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qem QaI QeN Qfl QrC Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QbU QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI Qag QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN QepP Qya Qyq.
  Lemma entry_facts_clock {F}c(y:state 64 F):ordered_entry(Ycw c y) ->ordered_entry y.
Proof.
intros[H Kord];split;[revert H|exact Kord].
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(YYZ(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YKS(Ycw c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Import QepU Qdw0 Qdvg Qdvb Qdds Qaf.
Theorem tx_mid input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 1 ->YB QG.entry_call start 1 ->YkMx start 0 -> (forall sys inc,reached QG.entry_call start Yae sys ->reached Yae sys YaY inc ->2<=clock inc ->YlkV start inc 2) ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->2<=clock z ->YlkO start z/\registry start z.
Proof.
intros D start U P Scans Words sys z Root At Tz2.
assert(Tz:0+1<=clock z)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(0+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(QepW.Yml0 out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(0+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(world&W&Keep);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
refine(Ymky input ctxt s0 k inc b z1 bs D U P(reached_trans _ _ _ _ _ _ Root Route)Build Frame Tail _ Keep(Words sys inc Root Route ltac:(lia))).
destruct code_pins as(_&_&_&Bs).
rewrite(proj2(Yaf _ _ Bs Yae sys _ _(YN _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)Route)).
exact(proj1(proj1 Cat)).
Qed.
End QepX.
Module QepY.
Import Qc1 Qdva QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 Qc1 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qc1 Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QepV Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgU.
Theorem Yml1 input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists ws,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) /\forall a,w2n YG<=w2n a ->(forall n,FLOOKUP(globals b)YaF=Some(ValWord n) ->w2n n+64<=w2n a) ->w2n a+8<=w2n bs ->memory z a=memory b a.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
pose proof(Ymkz input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as Kept.
exists ws;split;[change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;pose proof LiveEntry as(_&_&_&_&_&KeyW&_);exact KeyW|exact Kept].
Qed.
End QepY.
Module QepZ.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qai Qem QaI QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QepN QdTm QepO QepQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QepU Qdw0 Qdvg Qdvb.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(0+1).
Hypothesis P:YB QG.entry_call start(0+1).
Hypothesis Seeds:YbI start(0+1).
Hypothesis Txs:Yfe start(0+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Hypothesis Words:forall inc,reached QG.entry_call start Yec inc ->2<=clock inc ->YlkV start inc 2.
Theorem Yml2 sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->2<=clock z ->YlkO start z/\registry start z.
Proof.
intros Root0 At Time.
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k 0 inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QepY.Yml1 input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(0+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(world&W&Keep).
refine(Ymky input ctxt s0 k inc b z1 bs D U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To ToEn))Build Frame Tail _ Keep(Words inc(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))).
destruct Facts as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Rest).
cbv zeta in Rest.
do 23(apply proj2 in Rest).
destruct(proj1 Rest)as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&B&_));exact B.
Qed.
End At.
End QepZ.
Module Qepa.
Import Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaX Qab Qa9.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import lemmas.
Import Qbo7 Qbo9 Qi7 Qaf QbY QjC Qb8 Qi5 QT Qag Qah QaI QfS QQ Qac Qai QJ QgC QY QN Qat QG Qo3 QeV QaoR QdE6 QdE7.
Open Scope N_scope.
Import QdEB QpQ Qdds QdeT QdeW QkP.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdds Qddq QdeF Qaf Qaq Qe0 Qo3 QcvZ QdeH QdeM Qddr QG QdK QQ Qah QJ Qac QY Qai QaI QcJ QNp QdeX QdeG Qdef Qded Qdzx QdyV Qde8.
Import Qh5 QcqN QxA QcqL Qb8 Qe8 QeN ProtectedGlobal Qag.
Import Qc3x Qc3k.
Import SiteTracker Q9C QXq Qp1.
Import QTO QTi Qyj Qsj Qhv QpQ QSa QkP QdE9 QdEA QdEB QdDo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdzx Qddr.
Import Qdw0 Qdef QdeG.
Lemma Yml3 input ctxt s0 k b lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b sysbody t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->beacon_entered b lower ->low_kept start cell b t ->YlkV start t lower.
Proof.
intros D start U P Rb Rt W(sys&First&Time)Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Rb)as C.
destruct code_pins as(_&Ws&_&Bs).
exists b,sys,cell;refine(conj Rb(conj First(conj Time(conj W(conj _(conj _ Keep)))))).
- exact(proj2(Yaf _ _ Ws _ _ _ _ C(proj1 system_pins)Rt)).
- exact(proj2(Yaf _ _ Bs _ _ _ _ C(proj2 system_pins)Rt)).
Qed.
Lemma Yml4 input ctxt s0 k high b w sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->YjMv start(high+1) ->Yfe start(high+1) ->beacon_low_words start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaM b ->lreach YaM b request_site w ->reached request_site w sysbody sys ->high+1<=clock sys ->YlkV start sys(high+1).
Proof.
intros D start U0 P0 Seeds Inputs Txs BeaconLow TxLow Rb L Path Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tc:high+1<=clock w)by(pose proof(Yas _ _ _ _ Path);lia).
assert(L0:lreach YaM b Yuh w)by(eapply lrs;[exact L|apply l_seql]).
assert(Here:YJ Yuh(strlit "process_general_purpose_requests")[])by(split;reflexivity).
destruct(QdeH.request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b Yuh w _[]Rb L0 Here Tc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))as(Entered&x&bo&arr&pl&rows&n&bs&cell& (_&Places&_) &Rw& (Cw&LowW) &Lw).
assert(w=x)as ->.
{ change request_site with(Seq Yuh YuT)in Lw.
destruct(lreach_seq _ _ _ _ _ _ _ Lw Here)as[A|(t&_&A)]; [exact(proj2(lreach_plain _ _ _ _ _ A))|pose proof(Y5N _ _ _ _ _ _ A Here)as No;vm_compute in No;discriminate No]. }
pose proof Places as(b1&Rb1&_&Ws&Bsb&_&_&_&KeyLo&BlockLow).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
destruct(count_request_entry_frame start x sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Rw)Path Cw)as(en&Ren&Way& (Se&Ze) &Mem).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_) &_).
destruct(QdeG.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bsb Entered)as(Room&Top).
pose proof Top as(Fit&SlotB&Spot32&Off32&Ge40&RoomF).
assert(SameS:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals b)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)YaM b _ _(YN _ _(proj1 M)_ _ Rb)ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Rw Ren))). }
assert(SpotsS:forall w,FLOOKUP(globals b)(strlit "ws")=Some(ValWord w) ->QpQ.Yc1 start(w+n2w 32)%w/\memory en(w+n2w 32)%w=memory b(w+n2w 32)%w).
{ intros w W;rewrite Ws in W;injection W as<-;split;[exact(proj1 Spot32)|].
rewrite Mem;exact(LowW b Rb _ Spot32 ltac:(rewrite Off32;lia)). }
destruct(reached_request_low input ctxt s0 k high b en sys bo arr pl rows n bs cell log(YOO b cell)D U0 P0 Seeds Inputs Places Rb(reached_trans _ _ _ _ _ _ Rw Ren)Way Cut(proj2 Fit b Rb)RoomF SlotB SameS SpotsS Ze Se Log)as(_&Keep).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
refine(Yml3 input ctxt s0 k b(high+1)sys cell D U P Rb(reached_trans _ _ _ _ _ _ Rw Path)Ws Entered _).
intros c Rc a Spot Le;pose proof(YeT start b c(proj1 M)Rb Rc)as<-.
rewrite(Keep a(proj1 Spot)(conj Le RoomF)),Mem;exact(LowW b Rb a Spot Le).
Qed.
Import QdeX QcJ QNp Qdds QdeG Qdef Qded Qdzx QdyV QdE9 QdeF Qde8.
Theorem Yml5 input ctxt s0 k high b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaM b ->reached YaM b sysbody sys ->high+1<=clock sys ->YlkV start sys(high+1).
Proof.
intros D start U0 P0 Seeds Txs TxLow B R Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R0 Call Entry T A0;exact(U0 p st f args bd ls sh Full R0 Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R0 T X Y;exact(P0 tag st scratch frame R0 ltac:(lia)X Y). }
destruct(YlMW input ctxt s0 k b sys(high+1)D U P B R Time)as(cell&bs&lo&hi&_&Ws&_).
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as Beacon.
destruct(YlnA b sys(path_mapped _ _ _ _ M B)R)as[Same|[(h&Bh&Hs&W)|(w&L&Path)]].
- refine(Yml3 input ctxt s0 k b(high+1)sys cell D U P B R Ws(ex_intro _ sys(conj R Time))_).
intros c Rcc a _ _;now rewrite Same.
- pose proof(reached_trans _ _ _ _ _ _ B Bh)as Rh.
assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Run&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(TH:high+1<=clock h)by(pose proof(Yas _ _ _ _ Hs);lia).
destruct(QdeG.beacon_return input ctxt s0 k high D Beacon b ret cell B Ws Run ltac:(lia))as(Entered&Keep).
refine(Yml3 input ctxt s0 k b(high+1)sys cell D U P B R Ws Entered _).
intros c Rcc a Spot Le;rewrite W,<-(Keep c Rcc a Spot Le);exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)FrameH).
- exact(Yml4 input ctxt s0 k high b w sys D U0 P0 Seeds(Yk4D input ctxt s0 k high D U0 P0 Seeds)Txs Beacon TxLow B L Path Time).
Qed.
End Qepa.
Module Qepb.
Module LowCode.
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
Import Qnx Qr5 QFD Qcb Qcx Qas QaiF QJh QkI Qc4 Qave QaY Qan Qb9 QG QN QT QJ Qaf QQ Qac QY Qai QU Qaz Qab Qah Qaw Qu4 Qba Qt5 QawK QfA Qb8 Qad Qae Qci1 QdO QjP QpQ QdDv.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutFresh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Theorem Yml6 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->QpQ.Yc1 start cell ->exists ready last hp,reached body sys Yml ready/\Ykk(Yml)ready rv last/\ Yj fin=Yj last/\clock fin=clock last/\ Yn ready hp/\w2n hp<=w2n Yy/\w2n cell+8<=w2n hp/\memory ready cell=memory sys cell.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yjai start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&_&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(Ykk(YyN)mid rv fin)in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(YjaL mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YjaA Mid Rest ltac:(code_here)ltac:(off_merge))as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with Ykk _ ?st _ _=>set(ent:=st)in*|evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with Ykk _ ?st _ _=>set(ready:=st)in*|evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Tail)as H|pose proof(Yv1 _ _ _ _ Tail)as H];exact H)as Le;change(clock last<=clock post)in Le;lia. }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
assert(TimeSys:lower<=clock sys)by(pose proof ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeEU bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit)EntryCat Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
exists ready,last,h;split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|split;[exact Hp|split;[exact High|]]]]]].
assert(BsTop:w2n bs+80<=w2n h).
{ destruct(Ranges(n2w 88:word 64)(w2n bs+80-88)ltac:(left;do 5 right;split;reflexivity))as(_&_&E).
change(w2n(n2w 88:word 64))with 88 in E;lia. }
split;[lia|].
change(memory post cell=memory sys cell).
transitivity(memory mid cell).
- exact(Yk3p input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime Spot).
- destruct(Ys3 start sys mid lower M Base FreshSite U P TimeSys Fresh)as(base&H&_&_&_&_&Keep).
pose proof(proj1 Spot)as SpLo.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof S as(_&_&_&hs&dir1&parts1&records1&zones1&keybuf1&top1&Dir1&_&_&_&_&_&Reg1&_).
destruct(proj1 Reg1)as(p1&n1&Seg1&Lo1&Hi1).
pose proof(proj1(proj2(proj2(proj2 Dir1)))p1 n1 Seg1)as(_&_&End1).
pose proof(proj1 Dir1)as Hs;unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
apply Keep;lia.
Qed.
End LowCode.
Module LowWrapper.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qcb Qcx Qas QaD Qba Qu4 Qb9 QSn QQx Qbw QkI Qd7 QaX QG QN QT QJ Qaf QQ Qac QY Qah Qai QU Qaz Qab Qae Qaw Qan QvB QaL QZ Qt5 Qci1 QcvV Qc33 Qc32 QfA Qb8 QpQ QdDv QdE1.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import LowCode.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem Yml7 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->QpQ.Yc1 start cell ->exists wrapper last msg,reached body sys Yh5 wrapper/\ Ykk(Yh5)wrapper rv last/\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\w2n cell+8<=w2n msg/\memory wrapper cell=memory sys cell.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yml6 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon Local Out Site U P Cut Run S CellFit Spot)as(ready&extlast&h&Ready&Ext&Exit&Cl&Ptr&High&Fit&Eq).
destruct(YjaB returning_system_constructor_path Ext ltac:(code_here)ltac:(off_merge))as(wrapper&last&Route&Wrap&Frames&Times).
destruct(Y28 sys ready wrapper h Ms(path_mapped _ _ _ _ Ms Ready)Ptr High Ready Route)as(msg&Name&Low&_&Keep).
exists wrapper,last,msg;split;[exact(reached_trans _ _ _ _ _ _ Ready(YdD _ _ _ _ _ Route))|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Name|]]].
split;[lia|now rewrite Keep by lia].
Qed.
End LowWrapper.
Module LowProcess.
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
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs Qof QDF Qba QBu QbU Qd7 QbB QaH Qgi Qan Qb9 Qai Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5 Qci1 QcvW Qc34 Qaw9 Qc33 QfA Qb8 QavW QavX QpQ QdDv QdE2.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import LowWrapper.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem Yml8 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->QpQ.Yc1 start cell ->exists process mid frame msg before last packet,reached body sys Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ Ykk(Yec)before rv last/\ Yj fin=Yj last/\clock fin=clock last/\Ya process(strlit "msg")msg/\ w2n cell+8<=w2n msg/\memory process cell=memory sys cell/\memory before cell=memory mid cell.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yml7 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit Spot)as(call&end_&msg&CallSite&Wrap&Frame&Clock&Msg&Low&Eq).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
assert(Time:lower<=clock call)by(pose proof ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Wrap)as H|pose proof(Yv1 _ _ _ _ Wrap)as H];exact H);lia).
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YjaA CallSite Wrap ltac:(code_here)ltac:(off_merge))as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YjaC Wrap ltac:(code_here)ltac:(off_merge)EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with Ykk _ ?st _ _=>set(wrapper:=st)in*|evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeDz wrapper returned msg ptr packet(proj1 Mw)Message Region Field Lo R)as(process&mid&frame&result&z&stop&Process&Body&ResultAt&PostFrame&OP&Results&Final&Name&Room&Prefix&Fit&_).
rewrite system_tail_shape in Post,Tail.
destruct(Yja9 Tail ltac:(code_here)eq_refl ltac:(off_merge))as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
eexists process,mid,frame,msg,_,last,packet.
split;[exact(reached_trans _ _ _ _ _ _ E Process)|split;[exact Body|split;[exact Next|split;[reflexivity|split;[exact Remaining|]]]]].
split;[now rewrite Frame|split;[lia|split;[exact Name|]]].
split;[exact Low|split].
- destruct Prefix as[_ _ _ _ _ _ _ _ Keep];rewrite Keep by lia;exact Eq.
- change(memory(Yj returned)cell=memory mid cell);rewrite Final.
change(memory z cell=memory mid cell).
assert(Away:forall i,i<96 ->cell<>(packet+n2w i)%w).
{ intros off Small Same;rewrite Same in Low;rewrite Yq in Low by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeE1 result z packet cell(ValWord packet)(YN _ wrapper(proj1 Mw)_ _ ResultAt)OP Away Results).
change(memory(Yj result)cell=memory(Yj mid)cell);now rewrite PostFrame.
Qed.
End LowProcess.
Module LowReserved.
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
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs Qof QDF Qba QBu QbU Qd7 QbB QaH Qgi Qan Qb9 Qai Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1Y.OpusSystemCutSystemCatalogAtProcess.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem Yml9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ Ykk(Yec)before rv last/\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YgU returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(Yjao input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_process&w_mid&w_frame&w_msg&w_te&w_wrapper&w_returned&w_before&w_last&w_packet&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End LowReserved.
Module LowBefore.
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
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs Qof QDF Qba QBu QbU Qd7 QbB QaH Qgi Qan Qb9 Qai Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5 Qci1 QcvW Qc34 Qaw9 Qc33 QfA Qb8 QavW QavX QpQ QdDv QdE2.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import LowProcess.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YmlA input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yec before -> (forall process mid frame msg,reached body sys Ycq process ->evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) ->Ya process(strlit "msg")msg ->w2n cell+8<=w2n msg ->memory mid cell=memory process cell) ->QpQ.Yc1 start cell ->memory before cell=memory sys cell.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit At Process Spot.
destruct(Yml8 input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit Spot)as(entry&mid&frame&msg&prior&last&packet&Entry&E&Seen&_&_&_&_&Name&Fit&In&Returned).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
destruct incorporate_once_checks as(Closed&Scopes&Body).
assert(prior=before)by(exact(ProofBatch0070.Qaw9.YeFF YGU Yec sys prior before Closed Scopes Body eq_refl(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site)))Seen At));subst prior.
rewrite Returned,(Process entry mid frame msg Entry E Name Fit);exact In.
Qed.
End LowBefore.
Module LowWords.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavk Qcb Qcx Qas QDF Qgk QfF QZ QbU QbB QaH Qb9 Qai Qab Qah QU QN QT QJ Qaf QQ QG Qac QY Qaw2 Qaw QaD Qdw Qb3 QvB QaL QpM Qaa Qt5 QawA Qof Qan Qba QaU QawB.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import LowReserved.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YmlB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YeFJ sys lower bs pl rows n bo arr cell protect ->forall en end_ frame msg,reached body sys Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),end_) ->Ya en(strlit "msg")msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(Yml9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEh input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(YeFI sys en process(proj1(path_mapped _ _ _ _ Mo Site))Enter Body));subst en.
rewrite Call in Process;injection Process as<- <-.
unfold Ya in Name;rewrite Arg in Name;injection Name as<-.
change(memory(Yj end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End LowWords.
Module LowMerge.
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
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs Qof QDF Qba QBu Qd7 QbB QaH Qgi Qan Qb9 Qai Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5.
Import Qddr Qci1 QcvW Qc34 Qaw9 Qc33 QfA QavW QavX QcvX Qcqh Qq2 QcvM QcqE Qci6 QawB QKn Qaz Qb8 QbU Q4Z QpQ QdDv QdE0 QdE2 QdE3.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import LowBefore.
Import LowWords.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YmlC input ctxt s0 k b sys fin lower bs pl rows n bo arr cell rv top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->reached YaM b body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->Ykk(body)sys rv fin ->YbR sys bo arr pl rows n bs cell ->w2n bs+80<=w2n(YE bs) ->lower<=clock(snd(evaluate(body,sys))) ->Qde9.prepared_top start sys lower top ->forall en,reached body sys Yec en ->forall p,QpQ.Yc1 start p ->(w2n p+8<=top/\YY4 start top) ->w2n p+8<=w2n bs ->memory en p=memory sys p.
Proof.
intros D start Rb Pl Root Path U P Cut Run Cat KeyLo Whole Kept en At p Spot PlRoom Room.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Low:88<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1 Spot)as SpP.
assert(CatP:YbR sys bo arr pl rows n bs p).
{ refine(Yj9E sys bo arr pl rows n bs cell p ltac:(lia)_ Cat).
pose proof Cat as(_&_&_&h&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_);lia. }
destruct(YOn start sys body C eq_refl eq_refl Root)as(out&Out&Site).
refine(YmlA input ctxt s0 k b out sys fin lower bs pl rows n bo arr p rv en D Rb Pl Out Site U P Cut Run CatP ltac:(lia)At _ Spot).
intros process mid frame msg PAt PRun Msg Below.
refine(YmlB input ctxt s0 k out sys fin lower bs pl rows n bo arr p rv(fun a=>a=p)D Out Site U P Cut Run CatP ltac:(lia)_ process mid frame msg PAt PRun Msg p eq_refl Below).
refine(Yk3w input ctxt s0 k b out sys lower bs pl rows n bo arr p D Rb Pl Out Site Whole CatP ltac:(lia)SpP Spot U P _).
intros s t child AtS Act Ev T;exact(Kept s t child AtS Act Ev T p Spot PlRoom).
Qed.
End LowMerge.
End Qepb.
Module Qepc.
Module TopPublication.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QdB Qe5 QcC QM1 Q4A Qcfd Qcfc Qcfb QcfS QcfT QcP Qti QcY3 Qcfg Qn4 Qcff Qcfa QrO QaS QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QGq QCc Qu9 Qev QpH QmH.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QbZ QeK Qb9 Qas Qb2 QT QU Qdv Qcb Qj5 Qan Qa3 QaG Qah Qbp QaP QaH Qb7 Qac Qai Qb4 Qd8 QJ Qd3 QeF Qn8 Q1a QgQ Qh4 QcJ Qim Qi4 Qjx QcG QbL Qck QfF Qb0 QY QN Qgn QG Qa2 Qaz QbU Qcp Q4c Qzq Q0O QoU QnZ Qb3 QdZ Qmg QaJ QfJ QWu.
Import FrameIterationWork Qtx Qcd4.
Import Qcd1 Qcd2 Qcd3 QeB Qat QkD QZF QnJ Qek Qcd6 Qcfl Qlp QYX QcWv QMd Qcfq Q60 QfI Qcdw QcXB Qau Qcs Qcdy Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Qcr Q7R Qgo Qcek QlT QcYH Qla Qoi QnK QhK QhO QcZT QcD Qk3 Qlj QaR Qab Qae QQ Qcio Qcip Qciy Qcj1 QtP QmO Q9P QR3 Qcoy QfL QcD5 QaI Qn9 QcF QqH Qctz QcvK QdDq QdDr.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1Y.OpusSystemCutAreaWriter.
Import Qd1Y.OpusSystemCutHistoryFloorLaunch.
Import Qd1Y.OpusSystemCutHistoryStorageSites.
Import Qd1Y.OpusSystemCutSystemDriverStorage.
Import Qd1Z.OpusSystemCutHistoryLaunchLimit.
Import Qd1a.OpusSystemCutHistoryMeterBank.
Import Qd1b.OpusSystemCutHistorySystemMeter.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YmlD input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor top:N):let bytes:=w2n stop-w2n reservation in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in let Live:=fun x=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->top<=w2n bs ->Yk3l sys top ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->Ydg launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Ycj launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbI start high ->Ya out(strlit "pl")pl ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) -> (forall x,reached driver head Yce x ->YbC x log) ->Yjv head msg owns -> (Yoy(Ydf head) ->Yp2 head bs msg(Ydf head)) -> (forall ev,YF head ev ->Ybi head ev msg) -> (forall ev,YF head ev ->Ybw head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Yny owns head ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) -> (forall q,target_clear sys bs tx arr q ->forall b len,YV q b len ->owns b len) -> (forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yav x) /\Ycs x in WideLive head ->YfH dir(w2n arr+128) (w2n tx)wide head ->YLP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YE bs)+64<=w2n log ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbp.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\ live_history Live head x/\YkY x dir/\ Y4c bs arr tx msg fence first dir x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YLn x tailfin tx/\Yb7 tailfin tx) /\Live x/\ YvY sys head x bs tx arr) /\ Yj1 before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yay before w q ->Ylg bs arr tx reservation q/\YhB bs buf q) /\ (forall v prev w q,Yay sys v prev ->Yay before w q ->Yo7 tx prev q) /\ w2n msg+176<=w2n reservation/\ Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\ Ym6 tailfin before tx reservation/\ YpN(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\ YbF before msg/\ YnC before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\ YkY before dir/\YnV before dir tx/\ (forall area,Yin sys(Yc0 area) ->Ydp x dir area) /\ (forall area,Yin sys(Yc0 area) ->Ydp before dir area) /\ YcB before bs/\Yk3n start owns top bo head x.
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run TopBs TopSys Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yjcb input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low) (reached_trans _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(YjbB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbW bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Yg0 start driver head).
{ exists out;exact(conj Out(reached_trans _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yin sys(Yc0 bound) ->Ydp head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(YisD head dir bound tx(proj1(YjbV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head ltac:(intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:Ydp head dir(Yc0(YhD sys)tx) /\(forall m,Ya after(strlit "msg")m ->YbF head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YjbV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(YhD sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YicN head dir tx _ Area)as Seed.
destruct(Yjb4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yn sys hp ->YbY sys hp w q ->YhB bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yn in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhcB sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(YiO8 head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QeB.YeW head hp dir parts records zones b len \/Qat.YV index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yav x) /\Ycs x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:YfH dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=YibQ head(w2n tx)owns).
pose proof(Yhc9 sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(YibS head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(YibR head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Ycg 20 base q ->Ycg 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yjv head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Yny owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YQP input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high Yq0).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YYW input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Yg0 start Qcs.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHW input ctxt s0 k high Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(Yiek bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head high Mhead Own Room Bound Geo Setters)as Pending.
  assert(ReadParts:forall cut,high<=cut ->YkT head cut Live -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a cut ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a(cut+1) ->Yga sel a) -> (forall a,reached driver head Ybo a ->YbC a log ->YGc a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo) /\ YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\ covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycd _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbI start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut Yq0).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbC a log ->YGc a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YHW input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcs.finish_body en ->YbC en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YD b len p ->YZ7 Qcs.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M(Qaw.Yaa _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi14 bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:YfH dir(w2n arr+128) (w2n tx)owns a).
{ exact(YPA a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(YiZm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind _).
exact(YilW bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(Yia1 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>Yild bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev OriginA LiveA Heads Every Epi Kind EntryE) (creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(Yism bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(Qaw.Yaa _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcs.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YD in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YAO Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(YjcA bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path(YjaD sys fin ret high Run ltac:(unfold lower in Cut;lia))Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YAO Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Yms _ _ _ _ O)))))))x Hist On ltac:(lia)in conj(YPA x dir(w2n arr+128) (w2n tx)sel owns Incl Read) (ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YUj _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(Yia4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as Step.
destruct(Yia2 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a lower ->Yga sel a) -> (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->Yk3n start owns top bo head x) /\ (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->YvY sys head x bs tx arr) /\ YiZS Live head dir(w2n tx)high(w2n arr+128)sel/\ (forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->YfH dir(w2n arr+128) (w2n tx)sel x) /\ YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ assert(Floors:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 Prior)))).
assert(OutTime:high<=clock out).
{ pose proof(Yas _ _ _ _ To);pose proof ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H);unfold lower in Cut;lia. }
assert(KeyBo:w2n(YE bs)+64<=w2n bo)by(destruct Geo as(_&GB&_);lia).
assert(ReadsAt:forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YfH dir(w2n arr+128) (w2n tx)sel x).
{ intros x Hx Ox Tx;exact(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x Hx Ox ltac:(lia)). }
assert(CacheSeg:forall v item,Yay head v item ->item=originItem).
{ intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri).
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
refine(Yba head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
assert(ClearBo:Yga(fun b len=>sel b len \/(b=bo/\len=72))head).
{ intros v item Lc b len[Pick|[-> ->]]c q Seg;[exact(ClearHead v item Lc b len Pick c q Seg)|].
pose proof(CacheSeg v item Lc);subst item.
destruct PriorCache as(h0&_&_&_&_&C0).
destruct Cache as(h1&w1&it1&_&_&W1&_&Bands1).
pose proof(YibM sys _ _ _ _ _ _ C0 W1)as Q1;subst it1.
destruct Geo as(GA&GB&GC&GD&GE).
destruct(Bands1 c q Seg)as[LowC|(HighC&_)];[right|left];lia. }
assert(TopHead:Yk3l head top).
{ intros v item Lc;pose proof(CacheSeg v item Lc);subst item;exact(TopSys originWorld originItem PriorCache). }
pose proof(Yk3m head sel top ClearHead TopHead)as ClearLow.
intros x Hx Ox Tx;split.
- intros p InB;exact(YjMR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head high D U0 P0 Seeds Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR ClearBo Incl Sizes Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt x Hx Ox ltac:(unfold lower in Tx;lia)p InB).
- intros lo wid Spot Wide24 Top OwnLo p InB.
exact(YjMX lo wid bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head high D U0 P0 Seeds Site Spot Wide24 ltac:(lia)OwnLo Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR(ClearLow lo wid Top)Incl Sizes Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt x Hx Ox ltac:(unfold lower in Tx;lia)p InB). }
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Yba head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:YiXq bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof ltac:(sub_end(reached_trans _ _ _ _ _ _ Path Hit))as T.
try rewrite Run in T;rewrite E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(Yo8 _ _ _ _ pre a Same(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiNH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(YiXr bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q0O.YilS bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(Yti pre a dir _ Frame(Y7j _ _ _ _ _(YAO Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(YilT bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiNI input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:YkT head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(YeA x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Yk3n start owns top bo head x/\YZG bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) /\YvY sys head x bs tx arr/\YSX x dir tx(dimword 64) /\YkY x dir/\Y4c bs arr tx msg fence first dir x/\ (forall bound,Yin sys(Yc0 bound) ->Ydp x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 Live head a high ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 Live head a lower ->Yga sel a) -> (forall last,live_history Live head last ->lower<clock last ->Y7N head(clock last-1)) ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(EarlyX&Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj(EarlyX x Hist On Time) (conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_))))))).
assert(Away:Yga sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yn in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YibW Live head dir tx high(w2n arr+128)sel Mhead Selected(YibV head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YiZW Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:Yd4 Live head a high)by(exists a;exact(conj(YUj Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(YisE Live head dir bound(w2n tx)high(w2n arr+128)sel Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(YeA x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjbG input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (EarlyNow&WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YCf sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(YeA y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(YiXm input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(YioD bs pl rows n bo arr tx log buf msg fence first head lower Live start Mhead Actions Heads Every)as NonLog.
pose proof(Yio7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi))) (fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yio5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yio3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YinV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head lower Mhead Readers)as Steps.
pose proof(Yell Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ych head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof ltac:(sub_end Path)as Time0;try rewrite Run in Time0;rewrite Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi1E bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&FinalLinks).
pose proof(Yisn final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YI _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:YbF before msg).
{ assert(Continue:YisH head msg high).
{ refine(YisM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Yms _ _ _(high+1)Past0)).
- refine(Yish bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun z OriginZ=>StorageExit z(Yms _ _ _ high OriginZ)) (N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(YisK final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop SourcePub End0 Room Size _).
refine(YisJ head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yin sys(Yc0 area) ->Ydp before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
assert(LinkBefore:YcB before bs).
{ assert(TailLinks:Yav tf).
{ exact(Ycc final0 tf End0 FinalLinks). }
pose proof SourcePub as(RtT&DomT&ByteT&WriteT&KeysT).
pose proof RtT as(ht&_&_&_&_&_&_&_&_&_&_&_&BsT&TsT&_).
refine(Yhgr tf before bs pl rows n bo arr tx log buf msg fence first reservation stop RtT _ BufEnd Room Size DomT ByteT WriteT KeysT _).
- change(w2n YG)with 2701132496 in Sponge;lia.
- exact(proj2(proj2(TailLinks bs tx BsT TsT))). }
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound(conj AtBuilder(conj LinkBefore(conj(proj1 EarlyNow) (fun lo wid Sp Wd Tp Ow=>proj2 EarlyNow lo wid Sp Wd Tp(or_introl Ow))))))))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(YjbH input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L) (fun addr Seed0=>Yine bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(Ying bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z) (Yinj bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yinm bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L)))) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yinq bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yint bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L)) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yiny bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yio1 bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (YioB bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables Heads Every(fun _ z=>z) (YioC bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End TopPublication.
End Qepc.
Module Qepd.
Module TopRequest.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QaR QgQ Qek Qbp QlC QciI Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QN Qau Qat QG Qa2 Qaz Qt5 QcI4 Qcnv QY9 Q7r QciH QaB Qddr QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qe5 QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc Qctd Qco1 QKn Qgo QzF QpQ Q1J QfA Qawi QYM Qawe QY QdDq Qde9 Qepc.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import Qepc.TopPublication.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmlE input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->top<=w2n bs ->Yk3l sys top ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) ->YMk sys bs arr ->prepared_top start sys(high+1)top.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcl input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geometry0.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yixj _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhbE sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(wider:=fun b len=>owns b len \/top_piece top b len).
set(protected:=Yyo sys bs tx arr wider).
pose proof(YSe sys head bs tx arr msg fence first wider ltac:(lia)SeedRows Caller WarmHead(own_top_pieces head bs tx msg fence first owns top TopBs Area Tables))as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl(or_introl O))InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YmlD input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor top D Out To U0 P0 Cut Run TopBs TopSys Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low(fun b len R=>or_introl(or_introl(Sub b len R)))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl(or_introl Own))Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl(or_introl R)))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl(or_introl R))) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl(or_introl R))))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound&LinkBefore&EarlyX).
intros s t child0 AtS ActS RunS CutS.
pose proof(YN _ _(proj1 Map)_ _ Root)as Csys.
assert(Shape:YaA=Seq panLang.Skip(Seq preparation prepared))by reflexivity.
assert(s=ready)by exact(YdZw sys s ready Csys AtS(reached_trans _ _ _ _ _ _ Tail AtReady)).
subst s.
pose proof TailRun as Split;rewrite Shape in Split.
destruct(YaG panLang.Skip(Seq preparation prepared)_ _ _ eq_refl Split)as(e0&SkipRun&Split1).
assert(Es:evaluate(panLang.Skip,after)=(None,after))by(rewrite evaluate_eqn;reflexivity).
rewrite Es in SkipRun;injection SkipRun as<-.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Tail|rewrite Shape;apply seq_right_run;exact Es]|apply seq_left_run]. }
pose proof(YeG1 sys after ready Csys Prep AtS)as PrepRun.
rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1;rewrite fix_clock_evaluate,PrepRun in Split1.
rewrite RunS in Split1;injection Split1 as _ ->.
assert(J88:88<=QaE.YP)by(vm_compute;discriminate).
assert(Sp:2701132496<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;exact Sponge).
assert(Loop:forall b len p,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YD b len p ->memory x p=memory head p ->memory tailfin p=memory ready p).
{ intros b len p Lx0 Zx0 Ex0 Cx0 Same.
exact(eq_trans(OldSegment b len p Lx0 Zx0 Ex0 Cx0)(eq_trans Same(HeadKeep b len p Lx0 Zx0 Ex0 Cx0))). }
pose proof(w2n_lt tx)as TxFit.
assert(PaySpot:Yc1 start pl)by exact(conj Sponge(conj Nib(conj(proj2(Y4W input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl))Digit))).
destruct EarlyX as(OutX&LowX).
intros a Spot0(Fit1&RoomA).
destruct(YlLl start top a Spot0 Fit1 RoomA)as(w0&Spot&Fit0&Inw).
pose proof(proj1 Spot)as Sa;change(w2n YG)with 2701132496 in Sa.
refine(Loop w0 24 a ltac:(lia)ltac:(lia)ltac:(lia)_(LowX w0 24 Spot ltac:(lia)Fit0 _ a _)); [exact Inw|left;right;unfold top_piece;lia|exact Inw].
Qed.
End TopRequest.
End Qepd.
Module Qepe.
Module FirstTop.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QaR QgQ Qek Qbp QlC QciI Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QQf Q3L QciK Q2M QaD QcD Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QN Qau Qat QG Qa2 Qaz Qt5 Qcnv QY9 Q7r QciH QaB Qddr QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc Qctd Qco1 QKn Qgo QzF QpQ Q1J QfA Qawi QYM Qawe QY QdDq QcI4 Q7Y Qde9 Qepc.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import Qepc.TopPublication.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YmlF input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->top<=w2n bs ->Yk3l sys top ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) ->prepared_top start sys(high+1)top.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run TopBs TopSys Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcl input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geometry0.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(wider:=fun b len=>owns b len \/top_piece top b len).
set(protected:=Yyo sys bs tx arr wider).
pose proof(YSe sys head bs tx arr msg fence first wider ltac:(lia)SeedRows Caller WarmHead(own_top_pieces head bs tx msg fence first owns top TopBs Area Tables))as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl(or_introl O))InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YmlD input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor top D Out To U0 P0 Cut Run TopBs TopSys Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds PLName Digit Nib Sponge Low(fun b len R=>or_introl(or_introl(Sub b len R)))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl(or_introl Own))Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl(or_introl R)))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl(or_introl R))) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl(or_introl R))))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound&LinkBefore&EarlyX).
intros s t child0 AtS ActS RunS CutS.
pose proof(YN _ _(proj1 Map)_ _ Root)as Csys.
assert(Shape:YaA=Seq panLang.Skip(Seq preparation prepared))by reflexivity.
assert(s=ready)by exact(YdZw sys s ready Csys AtS(reached_trans _ _ _ _ _ _ Tail AtReady)).
subst s.
pose proof TailRun as Split;rewrite Shape in Split.
destruct(YaG panLang.Skip(Seq preparation prepared)_ _ _ eq_refl Split)as(e0&SkipRun&Split1).
assert(Es:evaluate(panLang.Skip,after)=(None,after))by(rewrite evaluate_eqn;reflexivity).
rewrite Es in SkipRun;injection SkipRun as<-.
assert(Prep:reached(Yh guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Tail|rewrite Shape;apply seq_right_run;exact Es]|apply seq_left_run]. }
pose proof(YeG1 sys after ready Csys Prep AtS)as PrepRun.
rewrite evaluate_eqn in Split1;cbn[evaluate_body]in Split1;rewrite fix_clock_evaluate,PrepRun in Split1.
rewrite RunS in Split1;injection Split1 as _ ->.
assert(J88:88<=QaE.YP)by(vm_compute;discriminate).
assert(Sp:2701132496<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;exact Sponge).
assert(Loop:forall b len p,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YD b len p ->memory x p=memory head p ->memory tailfin p=memory ready p).
{ intros b len p Lx0 Zx0 Ex0 Cx0 Same.
exact(eq_trans(OldSegment b len p Lx0 Zx0 Ex0 Cx0)(eq_trans Same(HeadKeep b len p Lx0 Zx0 Ex0 Cx0))). }
pose proof(w2n_lt tx)as TxFit.
assert(PaySpot:Yc1 start pl)by exact(conj Sponge(conj Nib(conj(proj2(Y4W input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl))Digit))).
destruct EarlyX as(OutX&LowX).
intros a Spot0(Fit1&RoomA).
destruct(YlLl start top a Spot0 Fit1 RoomA)as(w0&Spot&Fit0&Inw).
pose proof(proj1 Spot)as Sa;change(w2n YG)with 2701132496 in Sa.
refine(Loop w0 24 a ltac:(lia)ltac:(lia)ltac:(lia)_(LowX w0 24 Spot ltac:(lia)Fit0 _ a _)); [exact Inw|left;right;unfold top_piece;lia|exact Inw].
Qed.
End FirstTop.
End Qepe.
Module Qepf.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR Qcj4 Q8k Qcj5 Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU Qb1F QcYc QcYd QZg Qcoi QNI QLd QO9 Qb1E Qceo Qcep Qq1 QqG Qcfb QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv QcQM Q5F QcQk Q9b Q7X QcQN QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QvW QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QnI QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE QcXW FrameIterationWork Qqt QhK Qn6 QqK QpX Qo7 Qn4 Qoz QcQK Qpn QcRB Qbu QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ QnK Qoi QoJ Qq6 QiV Qrn Qrk Qrt QfI QLe Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh QTY Q5m Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy Qdf QhI QgP Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaU QaQ QED QiN QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QXq QPz QcqK Qsj Q5P QcvM Q1J QBZ QWk QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QcF QWD Q7m QdO QciA Qcj6 Qcng Qcnr QcjB Qcj9 Qcns QVQ Q4x Q9B Q0C Qa9 QH9 QqH QQj QAW Q69 Qag QPv QUQ QTs.
Import Qcnw Qco0 Qcnc Qc6C Qcnd Qcnf Qd0o Qd0p QUM QTO QcvZ Qhv Qcqh Qq2 Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QZ QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf QciK QcD Qas QT QU Qcb Qaw Qa3 Qah QaI QQ QbF QaH Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QbL QfF QY QN Qat QG Qa2 Qaz Q5j Qt5 QfA QcI4 QbU QkP Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU QaX.
Import panLang.
Import QfS.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import QdeG QdeF Qddr Qde9 QdeZ QdDq QdlA Qdw0 Qepa Qepb Qepc Qepd Qepe.
Import Qepb.LowMerge Qepd.TopRequest Qepe.FirstTop.
  Lemma YmlG input ctxt s0 k high b sys(inc:S)bs cell pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached YaM b body sys ->high+1<=clock inc ->reached body sys Yec inc ->high+1<=clock(snd(evaluate(QG.entry_call,start))) ->YbR sys bo arr pl rows n bs cell ->w2n bs+80<=w2n(YE bs) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->low_kept start cell b sys -> (YOO b cell<=w2n bs ->Yk3l sys(YOO b cell) ->prepared_top start sys(high+1)(YOO b cell)) ->YlkV start inc(high+1).
Proof.
intros D start U0 P0 Rb Pl Hist Time Seen Whole0 Cat KeyLo Wsb Keep Prep.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Ycd _ _ _ U0 P0)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Rb Hist)as Root.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Whole:high+1<=clock(snd(evaluate(body,sys)))).
{ pose proof(YaP _ _ _ _ Root)as T;lia. }
pose proof(YN _ _(proj1 M)_ _ Rb)as Cb.
destruct QdlA.code_pins as(_&KWs&_&KBs).
pose proof(proj2(Yaf _ _ KWs _ _ _ _ Cb(proj1 Qdef.system_pins)Hist))as WsS.
pose proof(proj2(Yaf _ _ KBs _ _ _ _ Cb(proj2 Qdef.system_pins)Hist))as BsS.
pose proof(proj1(proj1 Cat))as Bs;pose proof Bs as Bsb;rewrite BsS in Bsb.
destruct(YlMD input ctxt s0 k b sys(high+1)cell bs D U P Rb Hist ltac:(lia)Wsb Bsb)as(RoomC&Fence).
pose proof(proj2(proj1 Fence)b Rb)as FitTop.
pose proof Fence as(_&_&_&_&_&RoomF).
pose proof(YlME start b sys cell bs Fence Wsb WsS(Keep b Rb))as TopSlot.
assert(TopSys:Yk3l sys(YOO b cell)).
{ intros w item Lc;pose proof Lc as(_&_&_&_&_&W1&Slot1&_&Above&_).
exact(YlLr start sys _ w(Yo item)TopSlot W1 Slot1 Above). }
pose proof(Prep FitTop TopSys)as Kept.
pose proof(YjZy sys inc(ValWord(n2w 0))Seen)as Run.
assert(Low:low_kept start cell sys inc).
{ intros c Rc a(Spot&_)Upto;pose proof(YeT start b c(proj1 M)Rb Rc)as<-.
exact(YmlC input ctxt s0 k b sys inc(high+1)bs pl rows n bo arr cell(ValWord(n2w 0))(YOO b cell)D Rb Pl Root Hist U P Time Run Cat KeyLo Whole Kept inc Seen a Spot(conj Upto RoomF)ltac:(lia)). }
pose proof(YN _ _(proj1 M)_ _ Root)as Cs.
exists b,sys,cell;refine(conj Rb(conj Hist(conj _(conj Wsb(conj _(conj _(low_kept_trans start b sys inc cell Keep Low))))))).
- lia.
- rewrite<-WsS;exact(proj2(Yaf _ _ KWs body sys _ _ Cs ltac:(vm_compute;reflexivity)Seen)).
- rewrite<-BsS;exact(proj2(Yaf _ _ KBs body sys _ _ Cs ltac:(vm_compute;reflexivity)Seen)).
Qed.
Lemma YmlH input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->transaction_low_words start(lower+1+1) ->lower+1+1<=clock(snd(evaluate(QG.entry_call,start))) ->lower+1+1<=clock inc ->YjaR start inc ->YlkV start inc(lower+1+1).
Proof.
intros D start U P Seeds Txs TxLow Whole Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaP sys inc _(proj1 Ms)Late).
destruct(YjaO input ctxt s0 k(lower+1)D U2 P2(Yvd input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&Wsb&Bsb&_&Low&_&KeyLo&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaM b body sys).
{ destruct Target as(target&Target);destruct(YU1 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:Yzl sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Yml5 input ctxt s0 k(lower+1)b sys D U P Seeds Txs TxLow Rb Hist ltac:(lia))as(b2&sys2&cell2&Rb2&_&_&Ws2&_&_&Keep).
pose proof(YeT start b b2(proj1 M)Rb Rb2)as<-;rewrite Wsb in Ws2;injection Ws2 as<-.
refine(YmlG input ctxt s0 k(lower+1)b sys inc bs cell pl rows n bo arr D U P Rb Pl Hist Time Seen Whole Cat KeyLo Wsb Keep _).
intros TopBs TopSys.
exact(YmlE input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell(ValWord(n2w 0))(YOO b cell)D Rb Pl Hist U P Time Late TopBs TopSys Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive).
Qed.
Lemma YmlI input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->lower+1+1<=clock(snd(evaluate(QG.entry_call,start))) ->lower+1+1<=clock inc ->YjaS start inc ->YlkV start inc(lower+1+1).
Proof.
intros D start U P Seeds Whole Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhnq input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&Wsb&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcb.Yx6 b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdM start sys bs arr).
{ change(YdM start(Yj sys)bs arr);rewrite Fr.
exact(YiqZ input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YedW input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
pose proof(Yaf _ _(proj1 Qdf.block_pointer_after_init)YaM b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6p input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:Yzl sys).
{ apply(Yhqb input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yay(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Yba b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yo q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
refine(YmlG input ctxt s0 k(lower+1)b sys inc bs cell pl rows n bo arr D U P Rb PlB Hist Time Seen Whole Cat KeyLo Wsb _ _).
{ intros c Rc a _ _;exact(f_equal(fun u:S=>memory u a)Fr). }
intros TopBs TopSys.
refine(YmlF input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell(ValWord(n2w 0))(YOO b cell)D Rb PlB Hist U P Time Late TopBs TopSys Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed _).
intros key _ w q Lv c l Seg;left;exact(LowCache w q Lv c l Seg).
Qed.
Theorem YmlJ input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->transaction_low_words start(lower+1+1) ->lower+1+1<=clock(snd(evaluate(QG.entry_call,start))) ->reached QG.entry_call start Yec inc ->lower+1+1<=clock inc ->YlkV start inc(lower+1+1).
Proof.
intros D start U P Seeds Txs TxLow Whole At Time.
destruct(YjaV input ctxt s0 k(lower+1)inc D U P At ltac:(lia))as[First|Later].
- exact(YmlI input ctxt s0 k lower inc D U P Seeds Whole Time First).
- exact(YmlH input ctxt s0 k lower inc D U P Seeds Txs TxLow Whole Time Later).
Qed.
End Qepf.
Module Qepg.
Import alist.
Import QT Qqh Qat Qa9 QaQ QvP Qh5.
Import alignment.
Import QbF QUY QQu QA2 QH1 QmO QpH QlT QqH Qyj Qq5 Qti QmH QEL QRP QFF Qcrt Qcrr QGs Qcs4 Qcs3 QSB Qcsy Qcss QzJ QbL QaI.
Import lemmas.
Import extra.
Import asm.
Import Lia.
Import QG QN Qai QaM QcJ Qab QbU QyK Qct6 QFH QX8 Q8W Qq2 QcvP QcvQ QAk QEQ QVg Qsj QW3 QDX Qd2o QQk Qd3R Qd3Q Q8z Qd2n Q52 Q9D Qd3U QJ3 QDo QvG Qxs QBb QBc Qd2z QCD QHx QBO Qd3y Qd3x Qd6M Qd3p Qd2p Qd2m Qd9R Qd9S Qd9T Qd9U QUM Qd0q Qd9P Qd3m Qd9H Qd9V QdBp QdBq QdCD QdCO Q3Y Qpx QsC QdDl QeW QdDm Qso.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QJ Qcl QrC Qdej QdeG Qdw0 Qepf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
  Theorem system_merge_words input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YoL start ->YIO start ->YC root start(0+1) ->YB root start(0+1) ->0+1+1<=clock(snd(evaluate(root,start))) ->forall inc,reached root start Yec inc ->0+1+1<=clock inc ->YlkV start inc(0+1+1).
Proof.
intros D start Meter Runs U P Whole inc At Time.
pose proof(Yas _ _ _ _ At)as Tr.
destruct(Ycd _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&Count).
destruct(proj2 Meter(0+1)U1 P1)as(((Prior1&_) &Next1) &_).
destruct(Next1 ltac:(lia))as((SeedsN&_) &_).
destruct(Runs(0+1)ltac:(lia)U1 P1)as(Returns1&Work1).
refine(YmlJ input ctxt s0 k 0 inc D U P _ Txs _ Whole At Time).
- intros h G;exact(Seeds h ltac:(lia)).
- exact(Qdej.LowTransactionHold.transaction_low_words_hold input ctxt s0 k(0+1)D U1 P1 SeedsN Prior1 Returns1 Count).
Qed.
  Theorem YmlK c:covered_starts(fun _ _ s0 k=>c<=clock(snd(evaluate(root,set_clock(k+c)s0)))).
Proof.
intros input Gas out events E O A P Budget S0 ctxt s0 k res t C D Run Outcome.
assert(G:res<>Some TimeOut)by(intros ->;exact Outcome).
pose proof(YHf c _ _ _ _ Run G)as Q.
change(evaluate(root,set_clock(k+c)s0)=(res,Ycw c t))in Q;rewrite Q.
cbn[snd];unfold Ycw;cbn;lia.
Qed.
End Qepg.
Module Qeph.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso Qa5f QaM QeN Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QdgT QepO QepQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1+1<=clock y ->ordered_entry y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QepO.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem system_entries:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->ordered_entry y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
intros z At q y Q Ry.
exact(entry_facts_clock 2 y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)q(Ycw 2 y)Q(Yg3 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check Ycn. Check Yei.
End Qeph.
Module Qepi.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qay Qao Qdc QPM QaP QaX QWA QbY Qas Qax QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qae Qa9 Qau QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj Qb5 QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QSQ QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS QdgU QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import extra.
Import list.
Import Qsx QoT Qhj Qem QaS QJ QeQ Qao Qg2 QaP Qbt Qax Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz.
Import IRPreSettled.
Import words alignment.
Import QU QQ.
Import QNJ Qao Qay QT.
Import option.
Import QN QT.
Import QQ Qao Qay FrameIterationWork QJ.
Import QaM QU QW0 Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg Qbt QAf QzV.
Import List.
Import QdgU QdgZ QdVb Qdgb Qdgd Qdge Q83 IRPreSettled.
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
Import QT QN QJ QbY Qay Qao QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas Qax QET QaM QG QT QN QJ QQ QU Qow QOD QaQ Qha Qef QhA Qkb Qae QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ QJ QN Qat QG Qae.
Import HostMemory.
Import Qa9 Qau QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj Qb5 QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QSQ QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT Qao QQ QN QbM Qay.
Import list.
Import Qsx QoT Qhj Qem QaS QJ QeQ Qao Qg2 QaP Qbt Qax Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdgo QiA.
Import QdVc Qdha QdhZ Q83.
Import ProtectedGlobal.
Import QdVc Qax Qcz QAf.
Import QzV IRPreSettled Qdhb.
Local Opaque panSem.evaluate.
Import ListNotations.
Import QJ QnC Qdhc.
Import Qdhd QdVb QlQ QyD Qbt Q3o QzS QarM QHT.
Import Qb6I QVI QdVU Qdhe Qhf.
Import Qdho Qdi6.
  Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation preb:=(Yh guestFn_get_pre_tx_storage).
Import QdjI.
Definition YmlL C:=lwalk C YlTD op_loops[] [QdjH.YlT4]200[] (Ye0h true).
Definition YmlM:N:=Eval vm_compute in match YmlL 0 with Some n=>n|None=>0 end.
Print YmlM.
Lemma YmlN C:YmlL C=Some YmlM. Proof. destruct C as[|c];exact_no_check(eq_refl(Some YmlM)). Qed.
Definition YmlO:N:=200+YmlM.
Local Opaque evaluate Yi guestAst source_work flat_quote lwalk YlS2 pre_hit pre_tail index_hit look_price YlS6 YmlM.
Ltac steps:=repeat match goal with|-context[@YA ?q]=>let v:=eval vm_compute in(@YA q)in change(@YA q)with v end;lia.
Section Credit.
Context {F:Type}.
Implicit Types s t u z:state 64 F.
Lemma YmlP C s key sh f args q a b g:mapped s -> (forall body ls rt,QJ.entry_call s f args body ls rt ->forall v t k,mapped s ->has_heap s ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->source_work YA body(set_locals ls(dec_clock s))=Some k ->k+C*room t+g<=a+C*room s/\has_heap t) -> (forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->mapped z ->child_run(DecCall key sh f args q)s q(set_var key v(set_locals(locals s)z)) ->saves C(set_var key v(set_locals(locals s)z))q b 0) ->saves C s(DecCall key sh f args q)(YA(DecCall key sh f args q)+(a+b))g.
Proof.
intros _ P Q M H r t k E S W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lk;[|injection E as<- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;discriminate S|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(P _ _ _ En)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;try solve[injection E as<- <-;discriminate S].
destruct(Bd _ _ _ M H eq_refl J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
destruct(andb _ _)eqn:Sh;[|injection E as<- <-;discriminate S].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as<- <-;destruct(Q _ _ _ v z En B Mz ltac:(eapply continuation_run;eassumption)Mz Y o2 y h Qe S Hw)as(X2&Y2);change(room entry)with(room z)in X2 end.
injection W as<-;split;[lazymatch goal with|-_+C*room ?w+_<=_=>change(room w)with(room y)end;lia|exact Y2].
Qed.
Lemma YmlQ C:QdjH.Yz0<=C ->forall s:state 64 F,saves C s(YhT true)YmlO(C*32).
Proof.
intros Low s M H.
refine(YlRe C s _ _ _ _(YmlP C s(strlit "rec")One(strlit "alloc")[Const(n2w 32)](Ye0h true)100 YmlM(C*32)M _ _)_ M H);[| |unfold YmlO;steps].
- intros body ls rt En v t k _ _ E Wk;pose proof En as(vs&Args&Lk&_);rewrite(proj1 M)in Lk.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lk)as(w0& -> &Lw).
pose proof(Yte s "alloc" _ body ls rt _ M En ltac:(vm_compute;reflexivity))as ->.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
destruct(YTL(set_locals ls(dec_clock s))t(n2w 32)v M H(proj1 Lw)E)as(X&Y);change(w2n(n2w 32:word 64))with 32 in X;change(room(set_locals ls(dec_clock s)))with(room s)in X.
pose proof(QJe.YlBU(strlit "alloc")s _ _ _ rt 100(QnR.YKj F)M En _ _ _ E ltac:(discriminate)Wk)as Kk.
split;[nia|exact Y].
- intros body ls rt v z _ _ Mz _ Mu Hu.
refine(YlRg C _ _ _(lwalk_ok C _ _ _ _(Ye0h true)_(YlTF _ _) (op_loops_hold _ _) (List.Forall_nil _) (List.Forall_cons _(QdjH.YlT7 C _ _ Low) (List.Forall_nil _))200(Ye0h true) []YmlM _(YmlN C)(reached_root _ _)Mu Hu(knows_none _ _))Mu Hu).
Qed.
End Credit.
Section Pre.
Context {F:Type}(C:N).
Hypothesis Rate:12<=C.
Hypothesis Low:QdjH.Yz0<=C.
Variables(B:prog 64)(e:state 64 F)(W tail_fee:N).
Hypothesis World:Ybs C B e(read_row W).
Hypothesis Tail:lwalk C YlSB no_loop[] [read_row W]200[]pre_tail=Some tail_fee.
Hypothesis Fits:pre_fee tail_fee+YmlO<=C*32.
Implicit Types s t u y:state 64 F.
Lemma miss_pays s:reached B e(Yq7 true)s ->mapped s ->has_heap s ->YlRr s ->saves C s(Yq7 true)100 0.
Proof.
intros Re M H Mk.
refine(YlRf C s _(YA(Yq7 true)+((pre_fee tail_fee)+YmlO))(C*32)100 _ _);[|steps].
refine(YlRo C s _ _ _ _ _(pre_fee tail_fee)YmlO(C*32)M _(fun body ls rt v z _ _ _ _=>YmlQ C Low _)).
intros body ls rt En.
assert(D:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(preb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body s _ _ _ _ _ _ _ _(proj1 M)En D)as Eb.
pose proof(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))as Rb;subst body.
apply YlRm;exact(YlSD C Rate B e W tail_fee World Tail _ Rb M H(YlRt s(set_locals ls(dec_clock s))Mk eq_refl)).
Qed.
Theorem index_pays y:reached B e indexb y ->mapped y ->has_heap y ->YSf y ->YlRp y ->saves C y indexb small_index 0.
Proof.
intros Re M H Facts Ord.
destruct(entry_mark y Facts Ord)as(buf&KB&Mk).
destruct Facts as(bs&pl&rows&n&bo&arr&tx&log&bf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Pr&K&Fit).
rewrite KB in K;injection K as<-.
destruct Ts as(RS&_).
pose proof RS as((h1&old&fresh&warm&H1&_&_&_&_&_&_&_&_&_&Old&Fresh&_& (Rdy&_) &_) &hp&parts0&records0&zones0&old0&fresh0&index0&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Name&Size& (Ready&_))) &_).
assert(h1=hp)as ->by(unfold Yn in Hh,H1;rewrite Hh in H1;injection H1 as ->;reflexivity).
destruct(Pr hp old fresh ix Hh Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_&_&Ap).
assert(Apart:forall b m,YV ix b m ->YU b m buf 64).
{ intros b m Seg;pose proof(Ap buf 64 b m(conj eq_refl eq_refl)Seg)as Q;unfold YU in*;tauto. }
clear Ap Pr Rdy Old Fresh RS.
rewrite YlS4 in*.
refine(YlRe C y _ _ _ _(YlRj C y _ _ _ _(1+(40000+(1+(40000+(1+(40000+(1+QdVU.get60+1+YlS6+200)))))))0 _)_);[|unfold small_index;pose proof small_prices as(? & ?);steps].
intros v V _;pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V ltac:(cbn[eval]in V;rewrite KB in V;injection V as<-;reflexivity)))as R1.
cbn[eval]in V;rewrite KB in V;injection V as<-.
set(s1:=set_var(strlit "kb")(ValWord buf)y)in*.
assert(P:placed_index hp ix buf s1/\mark_here buf s1).
{ split;[split;[exact M|split;[exact Name|split;[exact(Yeuz y s1 eq_refl eq_refl eq_refl hp ix Ready)|unfold Ya,s1;apply YnZ]]]|exact(YlRu buf y s1 Mk eq_refl)]. }
clearbody s1.
assert(Piece:forall p q s nn,YvZ p ->reached B e(Seq p q)s ->placed_index hp ix buf s/\mark_here buf s -> (forall u,reached B e q u ->placed_index hp ix buf u/\mark_here buf u ->saves C u q nn 0) ->saves C s(Seq p q)(1+(40000+nn))0).
{ intros p q s nn Kp Rs(Ps&Ms)Q;destruct Ps as(Mm&Nm&Rd&Kb).
intros Ma Ha;revert Ma Ha;apply YlRk.
- intros Ma Ha;refine(YlRi C s p 40000(Yl6V s p Mm Kp)_ Ma Ha).
intros r t E Sr;assert(r=None)as ->.
{ destruct Kp as[->|[->| ->]];exact(YlSA _ _ _ _ _ E Sr). }
destruct(YlRq buf p s t Kp Mm Kb Ms E)as(_&Gl);split;[apply Gl|].
destruct Ha as(low&Al);exists low;unfold YaJ in*;rewrite Gl;exact Al.
- intros u E Mu;apply Q;[exact(reached_child _ _ _ _ _ _ Rs(seq_right_run _ _ _ _ E))|].
split;[exact(Yl6T p s u hp ix buf Kp Fit Size Apart(conj Mm(conj Nm(conj Rd Kb)))E)|exact(proj1(YlRq buf p s u Kp Mm Kb Ms E))]. }
apply Piece;[unfold YvZ;auto|exact R1|exact P|clear P;intros u1 Q1 P1].
apply Piece;[unfold YvZ;auto|exact Q1|exact P1|intros u2 Q2 P2].
apply Piece;[unfold YvZ;auto|exact Q2|exact P2|intros u Q3((Mu&Nm&Rd&Kb) &Mh)].
intros Ma Ha;refine(YlRe C u _ _ _ _(YlRo C u _ _ _ _ _ QdVU.get60(1+(YlS6+100))0 Mu _ _)_ Ma Ha);[| |steps].
- intros body ls rt En.
assert(Args:extra.OPT_MMAP(eval u)[Var Global(Yag true);Var Local(strlit "kb")]=Some[ValWord(Yo ix);ValWord buf])by(cbn[extra.OPT_MMAP eval];rewrite Nm,Kb;reflexivity).
destruct(QdVa.get_entry u _ _ _ body ls rt Mu Args En)as(-> &T&_).
refine(YlRn C _ _ _(QdVU.quick60 _ _ T(YIN u _ _ 60 eq_refl eq_refl(Yl6S u hp ix 60 Mu Rd Size)))_).
intros v t E;pose proof(Qvg.Ysl(set_locals ls(dec_clock u))t v(proj1 Mu)E)as Fr.
change(globals(Yj t)=globals u);rewrite Fr;reflexivity.
- intros body ls rt v z En Ev Mz Step.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body u _ _ _ _ _ _ _ _(proj1 Mu)En D)as ->.
pose proof(Qvg.Ysl(set_locals ls(dec_clock u))z v(proj1 Mu)Ev)as Fr.
set(w:=set_var(strlit "m")v(set_locals(locals u)z)).
pose proof(reached_child _ _ _ _ _ _ Q3 Step)as Rw;fold w in Rw.
assert(Fw:Yj w=Yj u)by(change(Yj w)with(Yj z);rewrite Fr;reflexivity).
pose proof YlS7 as(_&_&_&P4&_&P6).
apply YlRk.
+exact(YlS9 C _ _ _ _ P4(proj2(proj2 floors))P6).
+intros w1 E1 M1;pose proof(reached_child _ _ _ _ _ _ Rw(seq_right_run _ _ _ _ E1))as R4.
destruct YlS8 as(c&r&Hit).
rewrite Hit in E1;pose proof(QlM.skip_none c r w w1 E1)as ->.
intros Mw Hw;exact(miss_pays w R4 Mw Hw(YlRs buf u w Mh Fw)Mw Hw).
Qed.
End Pre.
  Definition YmlR:N:=172000000000.
Theorem YmlS {F} C1 C2(root:prog 64)(start:state 64 F)W:YmlR<=C1+C2 ->W<=YlSF -> (forall y,reached root start indexb y ->mapped y ->has_heap y ->YSf y/\YlRp y/\Ybs(C1+C2)indexb y(read_row W)) ->settled root start C1 C2 indexb small_index.
Proof.
intros Rate Cap Facts y t r k Re M H E Sr Wk.
destruct(Facts y Re M H)as(Ent&Ord&World);destruct(tail_quote(C1+C2)W Cap)as(n&Tail&Le).
assert(Fits:pre_fee n+YmlO<=(C1+C2)*32).
{ assert(X:look_price+YlS6+YlRv+(YlSF+1000)+100+YmlO<=YmlR*32)by(vm_compute;discriminate).
unfold pre_fee;lia. }
destruct(index_pays(C1+C2)ltac:(unfold YmlR in Rate;lia)ltac:(unfold YmlR,QdjH.Yz0 in*;lia)indexb y W n World Tail Fits y(reached_root _ _)M H Ent Ord M H r t k E Sr Wk)as(P&Q).
split;[lia|exact Q].
Qed.
End Qepi.
Module Qepj.
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QQ QJ QT QG QeN Qak QlQ IRPreSettled Qcg Qcl Qcn QcR Qej QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YmlT(z:S)C W:=forall y,reached Ybf z indexb y ->mapped y ->has_heap y ->Ybs C indexb y(Qdho.read_row W).
Theorem YmlU C1 C2 W:YmlR<=C1+C2 ->W<=YlSF ->covered_starts(fun _ _ s0 k=>forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call(set_clock k s0)B sys ->reached B sys Ybf z ->YmlT z(C1+C2)W ->settled Ybf z C1 C2 indexb small_index).
Proof.
intros Rate Cap.
refine(Ya8 _ _ _(Yab _ _(QepQ.transaction_entries Ycn Yei)Qeph.system_entries)).
intros input ctxt s0 k(Tx&Sys)B sys z K R Visit Read.
refine(YmlS C1 C2 Ybf z W Rate Cap _).
intros y Y M H.
assert(E:ordered_entry y).
{ destruct K as[->| ->].
- exact(Tx sys z R Visit _ y(or_introl eq_refl)Y).
- exact(Sys sys R z Visit _ y(or_introl eq_refl)Y). }
exact(conj(proj1 E)(conj(proj2 E)(Read y Y M H))).
Qed.
End Qepj.
Module Qepk.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ Qaf QaM Qab QZH QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qav QdYM QY.
Import QAM QuF Qdfp QbIZ SiteTracker QgJ Qaq.
Import Qdfq Qdfd.
Local Abbreviation idx:=(Yh guestFn_idx_start_storage).
Local Abbreviation pre:=(Yh guestFn_get_pre_tx_storage).
Definition YmlV(f:funname):bool:=bool_decide(f=strlit "get_pre_tx_storage").
Lemma YmlW {F} B(e w:state 64 F):code e=Yi ->B=pre ->reached B e funded_body w ->exists c x args u,lreach B e c x/\YJ c(strlit "ws_get_storage")args/\ reached B e YuV u/\Yj u=Yj x/\reached YuV u funded_body w.
Proof.
intros C Bs At.
assert(Sc:excludes_site scan_mark(fun f=>world_only f||YlPJ f)B=true)by(subst B;vm_compute;reflexivity).
destruct(Yh9 scan_mark world_only YlPJ decoder_closed B e _ w C Sc At eq_refl)as(f&c&x&args&p&ls&rt&N&L&Here&En&Inside).
unfold world_only in N;apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Visit.
pose proof(YN _ _ C _ _ Visit)as Cx.
assert(D:exists ps sh,FLOOKUP Yi(strlit "ws_get_storage")=Some(ps,(YuV,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ Cx En D)as ->.
exists c,x,args,(set_locals ls(dec_clock x));split;[exact L|split;[exact Here|split;[|exact(conj eq_refl Inside)]]].
eapply reached_child;[exact Visit|].
destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [eapply called_run|eapply bound_run];exact En.
Qed.
Lemma YmlX {F} B(e w:state 64 F):code e=Yi ->B=idx ->reached B e funded_body w ->exists c x args u,lreach B e c x/\YJ c(strlit "get_pre_tx_storage")args/\ reached B e pre u/\Yj u=Yj x/\reached pre u funded_body w.
Proof.
intros C Bs At.
assert(Sc:excludes_site scan_mark(fun f=>YmlV f||YlPJ f)B=true)by(subst B;vm_compute;reflexivity).
destruct(Yh9 scan_mark YmlV YlPJ decoder_closed B e _ w C Sc At eq_refl)as(f&c&x&args&p&ls&rt&N&L&Here&En&Inside).
unfold YmlV in N;apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Visit.
pose proof(YN _ _ C _ _ Visit)as Cx.
assert(D:exists ps sh,FLOOKUP Yi(strlit "get_pre_tx_storage")=Some(ps,(pre,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ Cx En D)as ->.
exists c,x,args,(set_locals ls(dec_clock x));split;[exact L|split;[exact Here|split;[|exact(conj eq_refl Inside)]]].
eapply reached_child;[exact Visit|].
destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [eapply called_run|eapply bound_run];exact En.
Qed.
Theorem YmlY {F}(s:state 64 F):code s=Yi -> (forall y,reached idx s YuV y ->Y9Q YuV y) ->Y9Q idx s.
Proof.
intros C Worlds t R.
destruct(YmlX _ _ _ C eq_refl R)as(? & ? & ? &p&_&_&P&_&Inside).
destruct(YmlW _ _ _(YN _ _ C _ _ P)eq_refl Inside)as(? & ? & ? &y&_&_&Y&_&At).
exact(Worlds y(reached_trans _ _ _ _ _ _ P Y)t At).
Qed.
End Qepk.
Module Qepl.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ QaM Qab QZH QN QT Qa0x QtU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi QY.
Import QAM Qdfp QbIZ SiteTracker.
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Import HostMemory.
Import SourceSemantics.
Import Qdfd QeaJ Qdfq QeaK Qdvb QeaI QdjA Qepk Qdj9 Qai.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Theorem YmlZ input ctxt s0 k(e:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start indexb e ->mapped e -> (forall w,reached indexb e YuV w ->leaf_here w) -> (forall w,reached indexb e YuV w ->registry start w) ->Y9Q indexb e.
Proof.
intros D start U P R M Leaf Reg.
refine(YmlY e(proj1 M)_).
intros u Visit.
destruct(Leaf u Visit)as(top&ws&child&nib&kinds&live&hp& (Ws&_&_&_&_&_&_&_&Room&_) &Hp&Hi&Lim).
refine(Ylp7 input ctxt s0 k u hp D U P(reached_trans _ _ _ _ _ _ R Visit) (Reg u Visit)Hp Lim _).
intros db E;rewrite Ws in E;injection E as<-;lia.
Qed.
End Qepl.
Module Qepm.
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QQ QJ QT QG QeN Qak IRPreSettled Qcg Qcl Qcn QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qepj QdmW Qdfd QdmV QdjG QdjE QdjA.
Import QY.
Definition Ymla(y:S):Prop:=Y9Q indexb y/\Y7z indexb y/\ (forall w,reached indexb y(Yh guestFn_ws_get_storage)w ->leaf_here w) /\ YlSm indexb y.
Theorem scan_price C1 C2:YYR<=C1+C2 ->covered_starts(fun _ _ s0 k=>forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call(set_clock k s0)B sys ->reached B sys Ybf z -> (forall y,reached Ybf z indexb y ->mapped y ->has_heap y ->Ymla y) ->settled Ybf z C1 C2 indexb small_index).
Proof.
intros Rate.
refine(Ya8 _ _ _(Yab _ _ YlWx(Qepj.YmlU C1 C2 QdjG.world_price(N.le_trans YmlR YYR _ ltac:(change(172000000000<=300000000000);vm_compute;discriminate)Rate)ltac:(vm_compute;discriminate)))).
intros input ctxt s0 k(Read&Both)B sys z K R Visit Inputs.
apply(Both B sys z K R Visit).
intros y Y M H.
destruct(Inputs y Y M H)as(Dec&Ex&Leaf&Leaves).
exact(Read indexb y(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Visit Y))Dec Ex Leaf Leaves _ Rate).
Qed.
End Qepm.
Module Qepn.
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QQ QJ QT QG QeN Qak IRPreSettled Qcg Qcl Qcn QcR Qej QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qepj QdmV QdjG QdjE QdjA.
Import QY.
Import Qcy Qaw Qb6 Qepl Qdvb Qepm.
Definition Ymlb(start y:S):Prop:=Y7z indexb y/\YlSm indexb y/\ (forall w,reached indexb y(Yh guestFn_ws_get_storage)w ->leaf_here w/\registry start w).
Theorem Ymlc C1 C2:YYR<=C1+C2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z -> (forall y,reached Ybf z indexb y ->mapped y ->has_heap y ->ordered_entry y ->Ymlb start y) ->settled Ybf z C1 C2 indexb small_index).
Proof.
intros Rate.
refine(Ya8 _ _ _(Yab _ _(scan_price C1 C2 Rate) (Yab _ _(QepQ.transaction_entries Ycn Yei) (Yab _ _ Qeph.system_entries(Yab _ _ Ye5 Ycn))))).
intros input ctxt s0 k(Scan&Tx&Sys&D&Facts).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U&P).
intros start B sys z K R Visit Inputs.
apply(Scan B sys z K R Visit).
intros y Y My H.
assert(E:ordered_entry y).
{ destruct K as[->| ->].
- exact(Tx sys z R Visit _ y(or_introl eq_refl)Y).
- exact(Sys sys R z Visit _ y(or_introl eq_refl)Y). }
destruct(Inputs y Y My H E)as(Ex&L&World).
refine(conj _(conj Ex(conj(fun w W=>proj1(World w W))L))).
exact(YmlZ input ctxt s0 k y D U P(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Visit Y))My(fun w W=>proj1(World w W)) (fun w W=>proj2(World w W))).
Qed.
End Qepn.
Module Qepo.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QdO QaD Qb5 Qas QT Qb3 QTp QMF Qau Qat QfA Qae Qa9.
Open Scope N_scope.
Import panLang.
Import QbpJ.
  Import lemmas.
Definition Ymld(pl:N) (lo:N) (p:word 64) (len:N):=lo<=w2n p/\len=24/\w2n p+24<=pl.
Lemma Ymle pl lo r(X:word 64->N->Prop): (forall p k,YV r p k ->pl<=w2n p) ->Yau X r ->Yau(fun p k=>X p k \/Ymld pl lo p k)r.
Proof.
intros Hi Old p k b n[H|H]B;[exact(Old p k b n H B)|].
left;unfold Ymld in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma extend_reads {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma Ymlf {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P(cap lo:N) (wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s hp ->Y4n s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->cap<=w2n bs ->lo+24<=cap ->88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp -> (forall a,wanted a ->Yf6 pl bo a \/(lo<=w2n a/\w2n a+8<=cap)) -> (forall Y,P Y ->P(fun p k=>Y p k \/Ymld cap lo p k)) ->exists X,P X/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\lo<=w2n b/\YU b len buf 64) /\ Yj7 s bs tx msg owns X/\ YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Cap Room Base Low Top Widen Extend.
destruct(Yh1G s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P L A B O K T F0 Hp PropY)as(Y&PY&Bounds&Look&RC&Ix&Early).
exists(fun p k=>Y p k \/Ymld cap lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k[C|C].
+destruct(Bounds p k C)as(H&I&J&D&E);exact(conj H(conj I(conj J(conj(N.le_trans _ _ _ Low D)E)))).
+unfold Ymld in C;repeat split;try lia;left;lia.
- split.
+intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b&k&J&V).
exists b,k;exact(conj(or_introl J)V).
+split;[exact(extend_reads s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y(fun p k=>Y p k \/Ymld cap lo p k)RC(fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
*destruct(Early a H)as(b&k&J&V);exists b,k;exact(conj(or_introl J)V).
*set(b:=n2w(N.max lo(w2n a-16)):word 64).
assert(E:w2n b=N.max lo(w2n a-16))by(unfold b;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt a);lia).
exists b,24;unfold YD,Ymld;split;[right|];lia.
Qed.
End Qepo.
Module Qepp.
Import Qcn7 QcnA QbR QZ QqW Qb9 QSq Qcn5.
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
Import QdO QaD QbpZ Qbpa QqW Qzj Qbpj QcA7 QbpJ QbrC QbrE QbrF Qbpc Q3C QF5 Qbpb QbpY QcAE Qev Qas QB8 QeN QZ QT Qag QU Qbow Qb3 Qan Qah QbpE QbpG Qya Qboq QQ Qba Qac Qai Q6S QJ QaU QbR Qab QcF Qceu QcfE QcfA Qcev QY QN Qat QG Qo3 Qaz QvS Qaya Qayc QlC Qyq QayT Qr3 QfA Qae Qa9 QcC QdZ Qcr QcfG QcfD QcfF Qbph.
Open Scope N_scope.
Import alignment.
Import panLang.
Import QcfH Q3C.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Import Qepo.
Lemma Ymlg {F}(cut:word 64)(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item cap lo:cap<=w2n bs ->(forall p k,YV item p k ->cap<=w2n p) ->w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->w2n bs<=w2n cut ->Yn s h ->YimU cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs<=w2n h/\ (forall Y,Yz7 s h buf Y/\Yau Y item/\Yau(YV st)item ->Yz7 s h buf(fun p k=>Y p k \/Ymld cap lo p k) /\ Yau(fun p k=>Y p k \/Ymld cap lo p k)item/\Yau(YV st)item).
Proof.
intros Cap All PL BA BC H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Yba s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Ymld in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Ymle cap lo item Y);[|exact Old]|exact Gap].
intros p k Seg;exact(All p k Seg).
Qed.
Theorem Ymlh(cut:word 64)input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item(wanted:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yaq in reached QG.entry_call start root sys ->reached root sys index_body en ->Ya1 start ws ->lower<=clock(snd(evaluate(index_body,en))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->aligned 3 buf ->Yc3 en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybm=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\Ynr en tx addr) ->Yjp en bs tx buf arr ->Yll en bs bo buf(Yc9 sources) ->Yj9 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->YlA en msg ->YhF en ws bs pl cut X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) -> (forall p len,YdL cut item p len ->YMy buf tx packet p len) ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Y2p cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item -> (forall a,wanted a ->w2n a+8<=w2n(Yo item) /\w2n YG<=w2n a/\Ybe start a) ->Yh21 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources.
Proof.
intros D start root Sys At Work Time U Pair Nib Front PL B O A K ArrFloor Above Below Fit Room Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Band Ord KeyBound Old.
intro Need.
split;[exact Heads|].
intros hp r H Ret.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(Floor:w2n bs<=floor)by lia.
assert(End:w2n ws+40<=w2n bs).
{ pose proof Data as(_& (l0&h0&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yl in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->;lia. }
destruct(YimV cut en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Fit ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Data Band Old)as(st&Res).
pose proof(Yxv en ws bs pl cut X(YdL cut item)item Data(fun p l J _=>J))as Exact.
assert(PacketBounds:w2n tx<=w2n packet/\w2n packet+96<=w2n hp).
{ pose proof(proj1(proj1 LoopU))as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(proj2(proj2(Limits packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)))));lia. }
assert(Cache:YbY en hp ws item).
{ refine(YWp en ws bs pl cut _ item hp Exact World ltac:(lia)_).
pose proof(proj1(proj2 Old))as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros p len J;exact(proj2(proj2(Limits p len J))). }
pose proof(Yimh cut en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r st Workspace Ord KeyBound L PL B O ArrFloor A K H Ret Data Old Band Res)as Safe.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&Nx&_).
pose proof(Nib nib Nx)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
set(cap:=w2n(Yo item)).
assert(Cap:cap<=w2n bs/\low+24<=cap).
{ destruct Data as(PW& (l0&h0&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yl in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->;unfold cap;lia. }
assert(Wide:forall a,wanted a ->Yf6 pl bo a \/(low<=w2n a/\w2n a+8<=cap)).
{ intros a I;right;destruct(Need a I)as(Hi&Sp&Lo);unfold low,cap;specialize(Lo nib Nx);lia. }
assert(LocAll:forall p k,YV item p k ->cap<=w2n p).
{ destruct Data as(_&_&_&_&_& (t&Ready) &_);exact(ready_segments_above en t item Ready). }
assert(Marked:forall u,reached index_body en Ycy u ->exists h,Yn u h/\YbY u h ws item/\ Y4n u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit.
destruct(Yimb cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as(Ru&Words).
pose proof Ru as(_&_&_&_&_&_& (h&_&_&_&Ptr&_) &_).
exists h;split;[exact Ptr|split].
- refine(proj2(Yh4b en u ws bs pl cut X item hp h L End H Ptr _ Data Cache Words)).
exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)index_body en Ycy u(proj1 Me)ltac:(vm_compute;reflexivity)Hit)).
- destruct(Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Ru)as(Runtime&top&ps&rs&zs&os&fs&ix&P&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
split;[exact Runtime|exists top,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros q Nq Q;exact(proj1(proj2(proj2(Protect q Nq Q)))). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj Cache(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Marked u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yn in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Ymlf u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ cap low wanted L PL B O A K Floor Hu Regions(proj1 Cap) (proj2 Cap)LL LP ltac:(lia)Wide(fun Y=>Ymle cap low item Y LocAll))as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(YiY input ctxt s0 k sys u Ycy D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(Yiyb input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))).
- intros u h Hit Tables Hu.
destruct(Yimd cut en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Ymlg cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item cap low(proj1 Cap)LocAll PL ltac:(lia)ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Ymlf u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ cap low wanted L PL B O A K Floor Hu(scan_region_weaken u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 u h buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) (fun Y J=>proj2 J)) (proj1 Cap) (proj2 Cap)LL LP TopLow Wide Widen)as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Marked before Seen)as(top&Ptr&Ready&_).
destruct(Ymlg cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item cap low(proj1 Cap)LocAll PL ltac:(lia)ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Ymlf before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ cap low wanted L PL B O A K Floor Ptr(scan_region_weaken before bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _(fun Y=>Yz7 before top buf Y/\Yau Y item/\Yau(YV st)item) (Yimf cut before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) (fun Y J=>proj2 J)) (proj1 Cap) (proj2 Cap)LL LP TopLow Wide Widen)as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh1o before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Yba before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(YiY input ctxt s0 k sys before Ycy D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Seen))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(YiyY input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y wanted D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(Yh1 before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(Yiyb input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Marked u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(Yiyb input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh25 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qepp.
Module Qepq.
Import Qat QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import Qd3G Qd3D QbR QZ Qb9 Qat QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgT QdgU Qepp.
Definition Ymli {F}(start:state 64 F)(tab a:word 64):Prop:=w2n a+8<=w2n tab/\w2n YG<=w2n a/\Ybe start a.
Theorem Ymlj(cut:word 64)input ctxt s0 k sys scan(tab:word 64)(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=Ymli start tab in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) -> (forall ws,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->memory scan(ws+n2w 32)%w=Word tab/\wanted(ws+n2w 32)%w) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Space Ptr.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) & (_&Obs) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeN1 start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf scan _ _(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh22 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
refine(Ymlh cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item wanted D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High _).
destruct(Ptr ws W)as(Slot&Keep).
destruct Data as(_&_& (_&Cell) &_).
unfold Yl in Cell;rewrite(Obs _ Keep),Slot in Cell;injection Cell as<-.
exact(fun _ J=>J).
- intros t v RunIdx Post _ _.
destruct(Yjjo cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End Qepq.
Module Qepr.
Import QUF QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT Qd37 Qd3G.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import QbR QqW Qb9 QUF QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT Qd37 Qd3G.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgV QdgT QdgU Qepq.
Theorem Ymlk input ctxt s0 k sys scan ws(tab:word 64) (bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=Ydx arr in let wanted:=Ymli start tab in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->forall reserve X,YoQ reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 scan bs tx buf arr msg owns X ->Yhf scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Y0M cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcB bentry bs ->YcB scan bs) ->YnK bentry bs bo arr tx buf wlo scan -> (forall a,YD tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->memory scan(ws+n2w 32)%w=Word tab ->wanted(ws+n2w 32)%w -> (forall p k,watched p k ->X p k) -> (forall item,YhF scan ws bs pl cut X item ->Yjjd scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Slot Want Inc Context.
pose proof(YiRK scan dir buf tx reserve Window)as Span.
assert(HeadFloor:YWv scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yin7 scan bs tx msg fence first bo buf dir owns(Yc9 sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhbz scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbF scan msg ->YlA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4g scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YNc cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YJg scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YDd scan scan tx wanted eq_refl)(YQ7 scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y7M;lia).
pose proof(Ymlj cut input ctxt s0 k sys scan tab bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
apply Done;intros w Named;rewrite Name in Named;injection Named as<-;exact(conj Slot Want).
Qed.
End Qepr.
Module Qeps.
Import QJ9 QtP QB0 Qzj QZ Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qaa Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qtz Qr3 QfA QdZ QGf QcF Qat QZ QaT QU QWD Qbh QeK QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgT QdgU.
Import QepN Qepq Qepr Qaa.
Definition band_kept {F}(start mid y:state 64 F):Prop:=forall ws tab,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->memory mid(ws+n2w 32)%w=Word tab ->forall a,Ymli start tab a ->memory y a=memory mid a.
Theorem Ymll input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->exists h0 outer sources,Yhu mid tx h0 outer sources/\ Y7 mid bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) /\ forall q y,List.In q YtO ->reached Ybf mid q y ->lower<=clock y ->ordered_entry y/\band_kept start mid y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
set(tab:=Yo item).
pose proof MidData as(PW0& (l0&h1&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yl in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->.
change(memory mid(ws+n2w 32)%w=Word tab)in Tab0.
assert(Stop0:w2n tab+88<=w2n bs)by exact Fit0.
assert(Want:Ymli start tab(ws+n2w 32)%w).
{ assert(A32:w2n(ws+n2w 32)%w=w2n ws+32)by(apply Yq;pose proof(w2n_lt bs);lia).
unfold Ymli,tab;split;[lia|split;[lia|]];intros nd N0;specialize(Input nd N0);lia. }
assert(WordsAll:forall a,Ymli start tab a ->Yew owns lo bs arr buf a).
{ intros a(U0&L0&Ni);specialize(Ni nib NibOrigin).
assert(B88:88<=w2n a)by(change(w2n YG)with 2701132496 in L0;lia).
unfold Yew,lo;split;[lia|split;[assumption|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(Ymlk input ctxt s0 fuel out mid ws tab b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name Tab0 Want _ _)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1&Tb&_&_&_&_&_&_&_& ((Pr&_) &_)) &_) & (_&KeepBand) &_).
split.
2:{ intros w t W T;rewrite Name in W;injection W as<-;rewrite Tab0 in T;injection T as<-;exact KeepBand. }
split.
2:{ intros b0 k0 B0 K0.
pose proof Tb as(((_&_&_&_&_&_&_&_&_&_&_&_&EntryBs&_) &_) &_).
rewrite EntryBs in B0;injection B0 as<-.
rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay)),KeyMid in K0.
injection K0 as<-;pose proof(w2n_lt tx);lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End Qeps.
Module Qept.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QaR QG Qaz Qtz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qtz Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QepN QdgT QdgU Qeps Qepq QSq Qc1.
Definition band_entry {F}(z y:state 64 F):Prop:=ordered_entry y/\ (forall ws tab,FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) ->memory z(ws+n2w 32)%w=Word tab ->forall a,w2n a+8<=w2n tab ->w2n YG<=w2n a -> (forall nib,FLOOKUP(globals z)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory y a=memory z a).
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->band_entry z y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(Ymll input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|]].
intros q y Hit Path TimeY;destruct(All q y Hit Path TimeY)as(Ent&WordsKept).
split;[exact Ent|].
intros ws1 tab1 Named Slot1 a L1 Sp1 N1.
refine(WordsKept ws1 tab1 Named Slot1 a(conj L1(conj Sp1 _))).
intros nn G;apply N1.
rewrite(YiY input ctxt s0 fuel out z _ D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))).
exact G.
Qed.
End Qept.
Module Qepu.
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
Import words.
Import lemmas.
Import asm.
Import QJ Qab QN QT QJe Qdzj Qdzk Qdzm QeaI FirstDirectRows Qjy SiteTracker QwW QCJ Qkm QjJ Qdfl Qdj9.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation code:=panSem.code.
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation worldb:=(Yh guestFn_ws_get_storage).
Import QeaI Qdzm.
Local Abbreviation RR:=(state 64 HostMemory.HostMemory).
Import Qaf QnI Qag QeN QdPw QGg QnM QSq Qc1 Qd4 QY Qak.
Lemma Ymlm(mid y:RR)q:panSem.code mid=Yi ->reached Ybf mid q y ->forall k,List.In k(strlit "bs"::YiO) ->FLOOKUP(globals y)k=FLOOKUP(globals mid)k.
Proof.
intros C R k[<-|I].
- exact(proj2(Yaf _ _(proj1 QnI.block_pointer_after_init)Ybf mid q y C ltac:(vm_compute;reflexivity)R)).
- assert(Ok:List.forallb(fun k=>keeps_key k past_start Ybf)YiO=true)by(vm_compute;reflexivity).
exact(proj2(Yaf k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)Ok k I)R)).
Qed.
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ymln input ctxt s0 k B(sys mid:RR):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf mid ->FLOOKUP(globals mid)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start[->| ->]Root Visit;[|exact(YjX input ctxt s0 k sys _ mid D Root Visit)].
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YkvI sys mid(YN _ _ C _ _ Root)Visit)as(inc&b&fh&z&Route&Build&_&_&_&_&Tail& ->).
destruct(YAq start inc C(reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
exact(YiY input ctxt s0 k o z _ D Init(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Build Tail))).
Qed.
End Qepu.
Module Qepv.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA QSq Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QaR QG Qtz Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA QSq Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qtz Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QaR QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import Qtz QeN QepN Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgT QdgU Qeps Qepq QSq Qept.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->exists tx msg fence first h0 outer sources,Yhu z tx h0 outer sources/\ (exists owns,Y7 z bs tx msg fence first owns) /\ forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->band_entry z y.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(Ymll input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))as(h0&outer&sources&Dir0&Rt&All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|]].
intros q y Hit Path TimeY;destruct(All q y Hit Path TimeY)as(Ent&WordsKept).
split;[exact Ent|].
intros ws1 tab1 Named Slot1 a L1 Sp1 N1.
refine(WordsKept ws1 tab1 Named Slot1 a(conj L1(conj Sp1 _))).
intros nn Gnn;apply N1.
rewrite(YiY input ctxt s0 fuel out z _ D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))).
exact Gnn.
Qed.
End Qepv.
Module Qepw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN QdgT Qept Qya Qyq.
  Lemma entry_facts_clock {F}c(y:state 64 F):ordered_entry(Ycw c y) ->ordered_entry y.
Proof.
intros[H Kord];split;[revert H|exact Kord].
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&T&Pr&K&Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(YYZ(Ycw c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YKS(Ycw c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Lemma Ymlo {F}c(z y:state 64 F):band_entry(Ycw c z)(Ycw c y) ->band_entry z y.
Proof. intros(Ordered&Words);exact(conj(entry_facts_clock c y Ordered)Words). Qed.
Theorem entries_from_scans input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S),reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1<=clock y ->band_entry z y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
destruct(Qept.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_entries:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->band_entry z y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys z Root At q y Q Ry.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(Ymlo 1 z y(entries_from_scans input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (Yg3 1 _ _ _ _ Root) (Yg3 1 _ _ _ _ At)q(Ycw 1 y)Q(Yg3 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End Qepw.
Module Qepx.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QdgT Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1+1<=clock y ->band_entry z y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Qepv.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)as(tx&msg&fence&first&h0&outer&sources&Dir& (owns&Tabs) &All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem system_entries:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->band_entry z y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
intros z At q y Q Ry.
exact(Ymlo 2 z y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)q(Ycw 2 y)Q(Yg3 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check Ycn. Check Yei.
End Qepx.
Module Qepy.
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QJ QT QG QeN Qak IRPreSettled Qcg Qcl Qcn QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qepj QdmV QdjG QdjE.
Import QY.
Import Qepl Qdvb Qepm.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import Qepn Qdve.
Lemma Ymlp start(y w:S):registry start y ->Y97 y -> (forall bs,FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs) ->way bs y w) ->registry start w.
Proof.
intros R(bs&Bs&ws&c&nib&ki&li&lo&hi&Sl&_)Frame.
destruct(Frame bs Bs)as((Keys&Keep) &Dom&Byte).
destruct Sl as(Ws&_&_&_&_&_&_&_&Room&_).
refine(Ylji start y w R Dom Byte(Keys _(or_introl eq_refl))_).
intros u Wu a _ L U;rewrite Ws in Wu;injection Wu as<-;apply Keep;lia.
Qed.
Theorem Ymlq C1 C2:YYR<=C1+C2 ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z -> (forall y,reached Ybf z indexb y ->ordered_entry y ->Y97 y/\registry start y) ->settled Ybf z C1 C2 indexb small_index).
Proof.
intros Rate.
refine(Ya8 _ _ _(Yab _ _(Ymlc C1 C2 Rate)YlkF)).
intros input ctxt s0 k(Scan&World)start B sys z K R Visit Inputs.
apply(Scan B sys z K R Visit).
intros y Y My H E.
destruct(Inputs y Y E)as(Slab&Reg).
destruct(World y(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Visit Y)) (proj1 E) (proj2 E)Slab)as(Ex&Lf&L&Frame).
refine(conj Ex(conj L _)).
intros w W;exact(conj(Lf w W)(Ymlp start y w Reg Slab(fun bs G=>Frame bs G w W))).
Qed.
End Qepy.
Module Qepz.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhh.
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Qdho.small_index else if bool_decide(f=strlit "add_storage_write")then Some add_fee else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Qdho.small_index) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Definition Ymlr:N:=300000000000.
Definition no_rows(f:mlstring):option N:=None.
Definition Ymls:N:=Eval vm_compute in match cquote lean_extra stride_quote row_open no_rows quick_call 60 Yg6 with Some n=>n|None=>0 end.
Print Ymls.
Lemma YjEQ:match cquote lean_extra stride_quote row_open no_rows quick_call 60 Yg6 with Some n=>n=?Ymls|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Section Meter.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma Ymlt p n:stride_quote p=Some n ->Ybt Ymlr root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(YHv _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yri _ _ _ _ _ Fl),Ydr;intros s r t k M E Nt W;destruct(Ykg8 F)as(Nm&All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(Ykg0 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
End Meter.
End Qepz.
Module Qeq0.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN Qbx QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdTj QhT.
Import IRPreSettled Qdgf.
Import words alignment.
Import QT.
Import option.
Import QN QT.
Import Qbx FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl Qcg Qvu QbM QdKt Qgc QAf.
Import QhT QdWr.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import Qbx.
Import QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY Qdc.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QJ QN Qat.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QN Qbx QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qbx Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift QhT.
Import Qab QdPy QdQ9 QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhg Qdhh.
Import Qeon Qeoo Qeot.
Definition no_rows(f:mlstring):option N:=None.
Definition quick_call(L:N)(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Qdho.small_index else if bool_decide(f=strlit "add_storage_write")then Some(add_fee L)else if bool_decide(f=strlit "remove_storage_write")then Some(remove_body_fee L)else None.
Lemma quick_cases L f n:quick_call L f=Some n ->(f=strlit "idx_start_storage" /\n=Qdho.small_index) \/(f=strlit "add_storage_write" /\n=add_fee L) \/(f=strlit "remove_storage_write" /\n=remove_body_fee L).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Definition lean_extra:N:=0.
Definition base_price:N:=Eval vm_compute in match cquote lean_extra stride_quote row_open no_rows(quick_call 0)60 Yg6 with Some n=>n|None=>0 end.
Lemma base_checked:match cquote lean_extra stride_quote row_open no_rows(quick_call 0)60 Yg6 with Some n=>n=?base_price|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition list_call(f:mlstring):bool:=bool_decide(f=strlit "add_storage_write")||bool_decide(f=strlit "remove_storage_write").
Lemma one_list_call:marked_calls row_open list_call 60 Yg6=1.
Proof. vm_compute;reflexivity. Qed.
Definition lean_price(L:N):N:=19*L+base_price.
Lemma lean_price_small L:lean_price L<=19*L+600000.
Proof. unfold lean_price;apply N.add_le_mono_l;vm_compute;discriminate. Qed.
Print base_price.
Local Opaque stride_quote leaf_rows YoX sharp_rows Yea paid_quote YaI Yma full_rate YHv changed squote cquote Yg6.
Lemma quick_none L f:quick_call 0 f=None ->quick_call L f=None/\list_call f=false.
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[discriminate|].
destruct(bool_decide(f=strlit "add_storage_write"));[discriminate|destruct(bool_decide(f=strlit "remove_storage_write"));[discriminate|split;reflexivity]].
Qed.
Lemma quick_near L f n:quick_call 0 f=Some n ->exists m,quick_call L f=Some m/\m<=n+(if list_call f then 19*L else 0).
Proof.
unfold quick_call,list_call;destruct(bool_decide(f=strlit "idx_start_storage"));[intros[= <-];eexists;split;[reflexivity|lia]|].
destruct(bool_decide(f=strlit "add_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold add_fee,Qeom.upsert_fee;lia]|].
destruct(bool_decide(f=strlit "remove_storage_write"));[intros[= <-];eexists;split;[reflexivity|cbn[orb];unfold remove_body_fee,QdVW.remove_fee;lia]|discriminate].
Qed.
Local Opaque cquote marked_calls quick_call lean_extra stride_quote row_open no_rows Yg6 base_price.
Lemma lean_checked L:exists n,cquote lean_extra stride_quote row_open no_rows(quick_call L)60 Yg6=Some n/\n<=lean_price L.
Proof.
exact(YmkY lean_extra stride_quote row_open no_rows(quick_call 0)(quick_call L)list_call(19*L)60 Yg6 base_price(lean_price L) (quick_none L)(quick_near L)base_checked one_list_call(N.le_refl _)).
Qed.
End Qeq0.
Module Qeq1.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgU QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz.
Import IRPreSettled Qdgf.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import QdgT QdgU QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhh.
Import Qepz Qdho.
Local Opaque stride_quote no_rows quick_call cquote Yg6.
Theorem scan_step(start z:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start Ybf z -> (forall q y,List.In q YtO ->reached Ybf z q y ->YSf y) ->settled Ybf z Ymlr lean_extra(Yh guestFn_idx_start_storage)small_index ->settled Ybf z Ymlr lean_extra Yg6 Ymls.
Proof.
intros M Rz Entries Price.
pose proof YjEQ as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl69 Ybf z Ymlr lean_extra stride_quote row_open _ no_rows _ quick_call _ 60 Yg6 _ Q).
- exact(Ymlt Ybf z).
- intros f ps body rt n Lk Fl Qf;discriminate Qf.
- intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
exact Price.
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YtO)by(right;left;reflexivity).
refine(Qep2.Ymkk _ z Ymlr lean_extra _ M Rz ltac:(vm_compute;discriminate) (fun y Ry=>(Entries _ y I Ry))_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YtO)by(right;right;left;reflexivity).
refine(Qep3.remove_at_rate Ybf z Ymlr lean_extra _ _);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries _ y I Ry)).
Qed.
End Qeq1.
Module Qeq2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgU QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz.
Import IRPreSettled Qdgf.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import QdgT QdgU QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhh.
Import Qeon Qeoo.
Import Qepz Qdho Qeq0 QdgZ.
Local Opaque stride_quote no_rows quick_call cquote Yg6.
Theorem scan_step L(start z:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start Ybf z -> (forall q y,List.In q YtO ->reached Ybf z q y ->YSf y) ->settled Ybf z Ymlr lean_extra(Yh guestFn_idx_start_storage)small_index -> (forall q y,List.In q YtO ->reached Ybf z q y ->compact_entry L y) ->settled Ybf z Ymlr lean_extra Yg6(lean_price L).
Proof.
intros M Rz Entries Price Compact.
destruct(lean_checked L)as(price&Q&Small).
refine(QdkC.YlTu Ybf z Ymlr lean_extra Yg6 price(lean_price L)_ Small).
refine(Yl69 Ybf z Ymlr lean_extra stride_quote row_open _ no_rows _(quick_call L)_ 60 Yg6 _ Q).
- exact(Ymlt Ybf z).
- intros f ps body rt n Lk Fl Qf;discriminate Qf.
- intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
exact Price.
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YtO)by(right;left;reflexivity).
refine(Qep2.Ymkk _ z Ymlr lean_extra _ M Rz ltac:(vm_compute;discriminate) (fun y Ry=>(Entries _ y I Ry))_);intros y Ry;exact(Qeoo.add_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YtO)by(right;right;left;reflexivity).
refine(Qep3.remove_at_rate Ybf z Ymlr lean_extra _ _);intros y Ry;exact(Qeoo.remove_at_entry L _ z y M Rz Ry(Compact _ y I Ry)).
Qed.
End Qeq2.
Module Qeq3.
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QJ QT QG QeN Qak IRPreSettled Qcg Qcl Qcn QcR Qej QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qepj QdmV QdjG QdjE.
Import QY.
Import Qepl Qdvb Qepm.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import Qepn Qdve.
Import Qaf Qept Qepu Qepx Qepw Qdvf Qdvg Qepy Qbb Qy0 QdgT QdgU Qepz.
Theorem Ymlu:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z ->YlkO start z ->registry start z -> (forall q y,List.In q YtO ->reached Ybf z q y ->YSf y) /\ settled Ybf z Ymlr lean_extra indexb small_index).
Proof.
refine(Ya8 _ _ _(Yab _ _(Ymlq Ymlr lean_extra ltac:(vm_compute;discriminate)) (Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _(Qepw.transaction_entries Ycn Yei)Qepx.system_entries))))).
intros input ctxt s0 k(Scan&D&Facts&Tx&Sys)start B sys z Kind R Visit Sl Reg.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Each:forall q y,List.In q YtO ->reached Ybf z q y ->band_entry z y).
{ destruct Kind as[->| ->];[exact(Tx sys z R Visit)|exact(Sys sys R z Visit)]. }
split;[exact(fun q y I Y=>proj1(proj1(Each q y I Y)))|].
apply(Scan B sys z Kind R Visit).
intros y Y _.
pose proof(proj2(Each indexb y(or_introl eq_refl)Y))as Keep.
pose proof(Ymlm z y indexb(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R Visit))Y)as Keys.
split;[exact(YlkP start z y Sl Keys Keep)|].
refine(Ylji start z y Reg(YbH _ _ _ _ Y)(reached_byte_order _ _ _ _ Y) (Keys _(or_intror(or_introl eq_refl)))_).
destruct Sl as(ws&bs&tab&nib&Ws&_&_&_&_&_&_&Tab& (Room&_)).
intros u Wu a(Sp&Ni&_)_ Low;rewrite Ws in Wu;injection Wu as<-.
refine(Keep ws tab Ws Tab a ltac:(lia)Sp _).
intros nn G;apply Ni;exact(eq_trans(eq_sym(Ymln input ctxt s0 k B sys z D Kind R Visit))G).
Qed.
Import Qeoo.
  End Qeq3.
Module Qeq4.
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
Import QT QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ QQ QbU Qaf Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q6x Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QjN QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QepO QepQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QepR QepT QepX QepZ Qepg Qdw0 Qdvb Qdvg Qwq QdPw Qeq3 QjN Qak.
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ymlv:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z ->YlkO start z/\registry start z).
Proof.
refine(Ya8 _ _ _(Yab _ _(YmlK 2)(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))))).
intros input ctxt s0 k(Spare&D&Facts&Meter&Runs&_)start Prog sys z Kind Root At.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
assert(M0:mapped start)by exact M.
assert(Init:exists d,reached QG.entry_call start Yf4 d).
{ pose proof(YN _ _(proj1 M0)_ _ Root)as C.
destruct Kind as[->| ->].
- destruct(YkvI sys z C At)as(inc&b&fh&endp&Route&_).
exact(Ymkw start inc M0(reached_trans _ _ _ _ _ _ Root Route)).
- destruct(Ykve sys z C At)as(inc&b&fh&endp&Route&_).
apply(Ymkw start inc M0);eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root Route)|rewrite system_incorporate_shape;apply seq_left_run]. }
destruct Init as(d&Inp);apply(Ymkx 2 start z d M0 B Inp).
pose proof(Yg3 2 _ _ _ _ Root)as R;pose proof(Yg3 2 _ _ _ _ At)as V.
assert(T:2<=clock(Ycw 2 z))by exact(N.le_add_l _ _).
destruct Kind as[->| ->].
- pose proof(YkMz input ctxt s0(k+2)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(tx_mid input ctxt s0(k+2)D U1 P1 Scans(transaction_merge_words input ctxt s0(k+2)D Meter Runs U1 P1)_ _ R V T).
- exact(Yml2 input ctxt s0(k+2)D U1 P1 Seeds Txs(system_merge_words input ctxt s0(k+2)D Meter Runs U1 P1 Spare)_ _ R V T).
Qed.
Import Qeoo IRPreSettled.
End Qeq4.
Module Qeq5.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbX QJ Qaf QaM Qab QZH QN QT Qa0x QtU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition decode_root_body:=Yh guestFn__decode_witness_node.
Import QaWi Qav QdYM QY.
Import QAM QuF Qdfp SiteTracker QgJ Qaq.
Import Qdfq Qdfd.
Local Abbreviation idx:=(Yh guestFn_idx_start_storage).
Local Abbreviation pre:=(Yh guestFn_get_pre_tx_storage).
Import Base.
Import panLang.
Import panSem.
Import Ast HostMemory.
Import QJ QN QT QG QeN Qak IRPreSettled Qcg Qcl Qcn QcR Qej QepN QepQ Qeph Qdhe Qdho Qepi.
Open Scope N_scope.
Local Abbreviation indexb:=(Yh guestFn_idx_start_storage).
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qepj Qdfd QdmV QdjG QdjE QdjA.
Import QY.
Import Qcy Qaw Qb6 Qepl Qdvb Qepm.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import Qepn Qdve.
Import Qaf Qept Qepu Qepx Qepw Qdvf Qdvg Qepy Qbb Qy0 QdgT Qepz.
Import Qeq4 Qac.
Definition Ymlw(f:funname):bool:=bool_decide(f=strlit "idx_start_storage").
Lemma Ymlx {F} B(e w:state 64 F):code e=Yi ->B=Ybf ->reached B e funded_body w ->exists c x args u,lreach B e c x/\YJ c(strlit "idx_start_storage")args/\ reached B e indexb u/\Yj u=Yj x/\reached indexb u funded_body w.
Proof.
intros C Bs At.
assert(Sc:excludes_site scan_mark(fun f=>Ymlw f||YlPJ f)B=true)by(subst B;vm_compute;reflexivity).
destruct(Yh9 scan_mark Ymlw YlPJ decoder_closed B e _ w C Sc At eq_refl)as(f&c&x&args&p&ls&rt&N&L&Here&En&Inside).
unfold Ymlw in N;apply bool_decide_spec in N;subst f.
pose proof(Y8 _ _ _ _ L)as Visit.
pose proof(YN _ _ C _ _ Visit)as Cx.
assert(D:exists ps sh,FLOOKUP Yi(strlit "idx_start_storage")=Some(ps,(indexb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps&sh&D);pose proof(QgJ.lookup_body x _ _ _ _ _ _ _ _ Cx En D)as ->.
exists c,x,args,(set_locals ls(dec_clock x));split;[exact L|split;[exact Here|split;[|exact(conj eq_refl Inside)]]].
eapply reached_child;[exact Visit|].
destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->]; [eapply called_run|eapply bound_run];exact En.
Qed.
Theorem scan_scope:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z ->Y9Q Ybf z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ymlv(Yab _ _ YlkF(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _(Qepw.transaction_entries Ycn Yei)Qepx.system_entries)))))).
intros input ctxt s0 k(Ready&World&D&Facts&Tx&Sys)start B sys z Kind R Visit.
destruct(Ready B sys z Kind R Visit)as(Sl&Reg).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U&P).
assert(Each:forall q y,List.In q YtO ->reached Ybf z q y ->band_entry z y).
{ destruct Kind as[->| ->];[exact(Tx sys z R Visit)|exact(Sys sys R z Visit)]. }
intros t T.
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Z.
destruct(Ymlx _ z t(YN _ _(proj1 M)_ _ Z)eq_refl T)as(c&x&args&y&_&_&Y&_&Inner).
pose proof(reached_trans _ _ _ _ _ _ Z Y)as Ry.
pose proof(proj1(Each indexb y(or_introl eq_refl)Y))as E.
assert(Both:Y97 y/\registry start y).
{
pose proof(proj2(Each indexb y(or_introl eq_refl)Y))as Keep.
pose proof(Ymlm z y indexb(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R Visit))Y)as Keys.
split;[exact(YlkP start z y Sl Keys Keep)|].
refine(Ylji start z y Reg(YbH _ _ _ _ Y)(reached_byte_order _ _ _ _ Y) (Keys _(or_intror(or_introl eq_refl)))_).
destruct Sl as(ws&bs&tab&nib&Ws&_&_&_&_&_&_&Tab& (Room&_)).
intros u Wu a(Sp&Ni&_)_ Low;rewrite Ws in Wu;injection Wu as<-.
refine(Keep ws tab Ws Tab a ltac:(lia)Sp _).
intros nn G;apply Ni;exact(eq_trans(eq_sym(Ymln input ctxt s0 k B sys z D Kind R Visit))G).
}
destruct Both as(Slab&Live).
destruct(World y Ry(proj1 E)(proj2 E)Slab)as(_&Leaf&_&Frame).
refine(YmlZ input ctxt s0 k y D U P Ry(path_mapped _ _ _ _ M Ry)Leaf _ t Inner).
intros w W;exact(Ymlp start y w Live Slab(fun bs G=>Frame bs G w W)).
Qed.
End Qeq5.
Module Qeq6.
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
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qcl Qcn Qfl Qj2 Qyl QaP QbM QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qys QzH Qwh QJ QY.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QyO QzQ Qzt Qwh Qzw Qff QdYL QdYN.
Import ListNotations.
Open Scope hol_string_scope.
Import Qdhf Qdfd Qdg0 Qdg1.
Definition ws_prices:=paid_table(over limb_set)funded_prices Qwc.Ykda.
Definition ws_layers:=Eval vm_compute in match ws_prices with Some l=>l|None=>[]end.
Lemma ws_checked:ws_prices=Some ws_layers.
Proof. vm_compute;reflexivity. Qed.
Theorem ws_environment:covered_starts(fun _ _ s0 k=>forall p z,reached QG.entry_call(set_clock k s0)p z ->Y9Q p z ->YcM witness_rate p z(Ybh ws_layers)).
Proof.
refine(Ya8 _ _ _(Yab _ _ limb_set_ok Qdg1.funded_environment)).
intros input ctxt s0 k(E&R)p z At Scope.
refine(Y53 witness_rate p z(over limb_set)Qwc.Ykda _ _ _(R p z At Scope)ws_checked).
intros f ps body sh m L Q s r t n V;exact(E f ps body sh m L Q s r t n(reached_trans _ _ _ _ _ _ At V)).
Qed.
End Qeq6.
Module Qeq7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import QN QT.
Open Scope N_scope.
Import Qao Qay Qbx FrameIterationWork QJ QbM.
Import QaM QkT Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qjq Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qeq6 Qdg0 QhT QCZ QjS.
  Definition leaf_given:=[(strlit "trie_lookup",QI1.trie_lookup_price);(strlit "ws_account_leaf",QdYY.leaf_steps);(strlit "decode_account_from_leaf",Qdhi.leaf_cost)].
Definition leaf_chain:=List.map strlit["ws_get_account_optional";"ws_storage_root_of"].
Definition leaf_rows:=List.fold_left(Ykdm leaf_given)leaf_chain(YBM leaf_given).
Definition rest_quote:=Qff.paid_quote(YaI leaf_rows)ws_layers read_rest.
Lemma leaf_holds {F} root(start:state 64 F):List.Forall(YaW root start)leaf_given.
Proof.
assert(T:List.Forall(YaW root start)QdUF.trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(QI1.trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
constructor;[exact(List.Forall_inv T)|constructor;[|constructor;[|constructor]]].
- refine(YdK _ _ "ws_account_leaf" _ _ _(Ydr _ _ _ _(QdYY.YRQ F)));vm_compute;reflexivity.
- refine(YdK _ _ "decode_account_from_leaf" _ _ _(Ydr _ _ _ _(@Qdhi.account_price F)));vm_compute;reflexivity.
Qed.
Lemma leaf_env {F} root(start:state 64 F):Yhi root start(YaI leaf_rows).
Proof.
pose proof(leaf_holds root start)as G.
exact(YPk root start leaf_given _ _(YPk root start leaf_given _ _(YMa root start leaf_given G))).
Qed.
Definition read_flat:=(Yrk leaf_rows(Yh guestFn_ws_storage_root_of),YaI Yma(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YA read_rest+(n+100))(m-56*C)in Some(YA YQS+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(full_rate C)no_mark 60 Yg6.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma leaf_rows.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Hypothesis Dec:YaW root start YYI.
Lemma entry_env:Yhi root start(YaI Yma).
Proof. exact(YkgD root start[YYI](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ybt C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ybt C root start YQS n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(QdWq.read_paid root start C a m r _(YTh root start leaf_rows(leaf_env root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QrN.YhwR Q2).
intros s R M H;refine(YGH witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(Qff.paid_quote_ok _ _ _ _ _ _ _(leaf_env root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->Ybt C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ybt C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"YQS. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yrk Yma)(YaI Yma)rate no_mark 60 p=Some n ->Ybt C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yrk Yma)(YaI Yma)rate no_mark root start(YTh root start Yma entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ybt C root start Yg6 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition exit_price:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print exit_price.
Lemma check_exit:entry_rate witness_rate=Some exit_price.
Proof. vm_compute;reflexivity. Qed.
End Qeq7.
Module Qeq8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import QN QT QY.
Open Scope N_scope.
Import Qay FrameIterationWork QY QJ Qak QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM Qgc QAf.
Import QpK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QhT.
Import Qeq5 Qeq6 Qeq7 Qdg0 Qak QeN QY.
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Theorem exit_cost:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z ->Ybt witness_rate Ybf z Yg6 exit_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkOD(Yab _ _ ws_environment scan_scope))).
intros input ctxt s0 k(D&Env&Scope)start B sys z Kind Root Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Z.
refine(entry_rate_ok Ybf z witness_rate(N.le_refl _) (Env _ _ Z(Scope B sys z Kind Root Visit))_ _ check_exit).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->.
intros s r t n V;exact(D s r t n(reached_trans _ _ _ _ _ _ Z V)).
Qed.
Print Qeoa.economical_price.
End Qeq8.
Module Qeq9.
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
Import QN QT QU Qbe Qf0 Q1d Qab QZ QaQ QQ.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf QzV.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg QzV.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdVV QdVW QdVX QWO Qvg QqU Qab QHH QVI.
Import lemmas.
Import Q0l QSw QaL QZ Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVX QdVZ QdVb.
Import extra.
Import QWq Qks QeN Qat.
Import QqU SiteTracker QR8 QaxO Qvg Qjy QVI.
Import QdVY Qcz Qcg QzV Q83 QdVU QdVV QdVW.
Import extra.
Import QdVW QdVc Qeom.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qdr Qiy QaL Qvg.
  Definition short_at {F}(L:N)(s:state 64 F)out l:=forall data used slots,used<dimword 64 ->YLA s out l data used slots 40 ->short_vector L l used.
Definition Ymly {F}(L:N)(s:state 64 F)out acc:=YmE s acc(fun rec=>forall T,memory s rec=Word T ->YmE s T(short_at L s out)).
Lemma Ymlz {F}(X:word 64->N->Prop)(s0 s:state 64 F)heap rows R out l data used slots:Yd6 X s0 s heap rows R out ->R l 24 ->YLA s out l data used slots 40 ->used<dimword 64.
Proof.
intros(_&Below&Data&_)Rl Form;pose proof(Below _ _(Data l data used slots Rl Form))as(_&_&End).
destruct Form as(_&Le&_);pose proof(w2n_lt heap)as Hl;lia.
Qed.
Lemma Ymm0 {F}(s:state 64 F)args tab key P Q body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->YmE s tab P ->YmE s tab Q ->Yj z=Yj s/\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->P p/\Q p).
Proof.
intros M A E B Hp Hq.
destruct(get_result s args tab key P body ls rt v z M A E B Hp)as(Fr& [Miss|(w&Ew&Pw)]);(split;[exact Fr|]);[left;exact Miss|right].
destruct(get_result s args tab key Q body ls rt v z M A E B Hq)as(_& [Miss|(w1&Ew1&Qw)]).
- exfalso;rewrite Miss in Ew;injection Ew as Z;revert Z;vm_compute;discriminate.
- rewrite Ew in Ew1;injection Ew1 as<-;exists w;split;[exact Ew|intros p H;split;[exact(Pw p H)|exact(Qw p H)]].
Qed.
Lemma Ymm1 {F}(s t:state 64 F)accounts key ptr(P Q:word 64->Prop):mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord accounts) ->Ya s(strlit "addr")key ->YmE s accounts P ->YmE s accounts Q ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) -> ((P ptr/\Q ptr) /\Yj t=Yj s) \/exists entry fin,reached(Yh guestFn_bal_ensure_account)s YDp entry/\evaluate(YDp,entry)=(Some(panSem.Return(ValWord ptr)),fin) /\ Yj entry=Yj s/\Ya entry(strlit "addr")key/\Yj t=Yj fin.
Proof.
intros M A K Hp Hq E.
destruct(Ye8r s t accounts key ptr P M A K Hp E)as[(Pp&Fr)|R];[|right;exact R].
destruct(Ye8r s t accounts key ptr Q M A K Hq E)as[(Qp&_)|R];[left;auto|right;exact R].
Qed.
Lemma Ymm2 {F}(s t:state 64 F)tab P:memory t=memory s ->memaddrs t=memaddrs s ->YmE s tab P ->YmE t tab P.
Proof.
intros E Dm[H|(bytes&nodes&root&live&tag&H)];[left|right;exists bytes,nodes,root,live,tag].
- unfold YeB,Yl in*;rewrite E;exact H.
- unfold Yan,YpQ,YkV,Yl,Qbg.YfZ in*;rewrite !Dm,!E;exact H.
Qed.
Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee(L:N):N:=300+(get20+(get32+(remove_fee L+del32))).
Theorem remove_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->Ymly L s out acc ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros Inv Small M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee L+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(Ymm0 s _ acc addr _ _ body ls rt v z M Args En B Outer Small)as(Fr&Val);clear En B.
lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yj s1=Yj s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee L+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val as[->|(w& -> &Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee L+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as((r&Hr) &Deep).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(O3:YmE s2(Yo r)(short_at L s out)).
{ change(YmE s1(Yo r)(short_at L s out));apply(Ymm2 s s1);[exact(f_equal(@memory 64 F)F1)|exact(f_equal(@memaddrs 64 F)F1)|apply Deep;rewrite<-Gr;exact(f_equal(fun q:state 64 F=>memory q rec)(eq_sym F1))]. }
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold YeIK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee L+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(Ymm0 s2 _ _ key _ _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2 O3)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
assert(I3:Yd6 X s0 s3 heap rows R out)by(apply(Yl0 X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee L+del32));[lia|by_quote|].
intros u Eu _ _;destruct(Yl6E _ _ _ _ Eu)as(-> &G);clear Eu.
destruct Val2 as[->|(w& -> &Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee L)(130+del32);[lia| |].
- unfold YeIJ;by_drop(remove_fee L);[fee|].
intros body3 ls3 rt3 En3;pose proof(Yte s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct En3 as(vs&Args3&Look&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look; [injection Look as<- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(proj1(Own2 lw eq_refl)))as(data&used&slots&Form).
assert(Cnt:used<dimword 64)by(refine(Ymlz X s0 s heap rows R out lw data used slots Inv(proj1(Own2 lw eq_refl))_);change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form).
refine(Qeom.remove_calm L _ lw used _ _ _ _(proj2(Own2 lw eq_refl)data used slots _ _));[exact M3|reflexivity|reflexivity| |exact Cnt|].
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold YeIJ in Cl.
destruct(call_none _ _ _ _ Cl)as(b2&ls3&rt3&v3&z3&Entry&Body& ->);clear Cl.
pose proof Entry as(vs2&Args3&Look2&_).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as<-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(proj1(Own2 lw eq_refl))as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 s3);[reflexivity|exact I3]).
pose proof(YeLg X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4&_) &_) &_).
destruct(Rows4 rec r Hr)as(_&_& (_&Row4&_) &_).
set(w2:=set_locals(locals s3)z3)in*.
assert(R4:ripe w2(Yo r)32)by exact(YIN z3 w2 _ _ eq_refl eq_refl(Yl6A z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yo r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yo r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold YeII.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(Yte w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yo r)_(YIN w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _;reflexivity.
Qed.
End Remove.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YDp(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YDp in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Yl6W k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply Yl4F;[reflexivity|apply(Yl4K 12);vm_compute;reflexivity|apply Yl4C;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")] (Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YDp))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(Yl5z _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee(L:N):N:=ensure_fee+(get32+(500+(upsert_fee L))).
Theorem add_quick(L:N)(s:state 64 F)rows heap R out acc addr key idx:Yd6 X s0 s heap rows R out ->Ymly L s out acc ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->calm s(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros Inv Small M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+(upsert_fee L)));[fee| |].
{ intros body ls rt En.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply stays_floor;vm_compute;reflexivity|].
lazymatch goal with|-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YIN s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(Y5h s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with|-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Fz:Yj s1=Yj z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+(upsert_fee L)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:((exists r,rows rec r) /\forall T,memory s rec=Word T ->YmE s T(short_at L s out)) /\Yj z=Yj en).
{ destruct(Ymm1 en z acc addr rec(fun rec=>exists r,rows rec r)(fun rec=>forall T,memory s rec=Word T ->YmE s T(short_at L s out))M Acc eq_refl Outer Small B)as[Hit|(entry&fin&_&Run&Fe&_&Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yj entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less&_).
assert(R1:room fin=room z)by(change(room(Yj fin)=room(Yj z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yj entry)=room(Yj en));rewrite Fe;reflexivity).
lia. }
destruct Hit as(((r&Hr) &Deep) &Fr);clear B Rm.
assert(F1:Yj s1=Yj s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yj s1));rewrite F1;exact Hh).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows&_) &_) & (_&_&_&Formed&_)).
destruct(Rows rec r Hr)as(Gr&Mr& (B32&Row&_&Owned) &_).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as<-.
change(Val(Word(Yo r)))with(ValWord(Yo r)).
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yo r)32)by exact(YIN s1 s2 _ _ eq_refl eq_refl(Yl6A s1 heap r 32 M1 Row B32)).
assert(O2:YmE s2(Yo r)(fun l=>R l 24))by(change(YmE s1(Yo r)(fun l=>R l 24));refine(YXk s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(O3:YmE s2(Yo r)(short_at L s out)).
{ change(YmE s1(Yo r)(short_at L s out));apply(Ymm2 s s1);[exact(f_equal(@memory 64 F)F1)|exact(f_equal(@memaddrs 64 F)F1)|apply Deep;rewrite<-Gr;exact(f_equal(fun q:state 64 F=>memory q rec)(eq_sym F1))]. }
assert(L2:YeHm s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(Fprior:Yj s2=Yj s)by exact F1;clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yo r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+(upsert_fee L));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(Ymm0 s2 _ _ key _ _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2 O3)as(Fr2&Val2);clear En2 Bd2.
lazymatch goal with|-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yj s3=Yj s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YnZ).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yke by exact Nk;reflexivity).
clearbody s3;by_dec(230+(upsert_fee L));[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as<-.
lazymatch goal with|-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yj s4=Yj s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yj s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yke by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YnZ).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+(upsert_fee L));[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(Yl5z _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,(R lw 24/\short_at L s out lw) /\Yj u=Yj s4/\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w& -> &Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less&_);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_:bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as<-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YnZ]]. }
destruct Got as(lw&Rl&Fu&Lu);clear Eu Ru.
unfold add_list;by_bind(upsert_fee L)100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(Yte u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply stays_floor;vm_compute;reflexivity|].
destruct(L2 lw(proj1 Rl))as(data&used&slots&Form).
pose proof E5 as(vs&A5&Lk&_);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as<-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_&&_)%bool in Lk;[|discriminate Lk];injection Lk as _<- _.
assert(Cnt:used<dimword 64)by(refine(Ymlz X s0 s heap rows R out lw data used slots Inv(proj1 Rl)_);change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form).
lazymatch goal with|-calm ?w _ _=>refine(Qeom.upsert_calm L w lw used Mu eq_refl eq_refl _(proj2 Rl data used slots Cnt _))end.
2:{ change(YLA(Yj s)out lw data used slots 40);rewrite<-Fprior;exact Form. }
refine(YXm s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
End Qeq9.
Module QeqA.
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
Import QN QT Qbe Qf0 Qab QaQ QQ.
Import panSem.
Import panProps.
Import QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QtM Qab.
Import lemmas.
Import Qya Q0l Qa9 Qat QQ Qayi QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qac QeN Qat.
Import SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qayi QdVb QdhY Qeon.
Open Scope N_scope.
  Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Definition compact_entry(L:N)y:Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,Yj9 y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\ Qeq9.Ymly L y packet dir.
Lemma remove_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_remove_storage_write)y ->compact_entry L y ->calm y(Yh guestFn_remove_storage_write)(remove_body_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeNW start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&_&_&_&A&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
exact(Qeq9.remove_quick X origin L y src hp R packet dir addr slot idx Before Small M Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry(L:N)start z y:mapped start ->reached QG.entry_call start Ybf z ->reached Ybf z(Yh guestFn_add_storage_write)y ->compact_entry L y ->calm y(Yh guestFn_add_storage_write)(add_fee L).
Proof.
intros M0 Rz Ry(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&Small).
destruct(YeNQ start z y(proj1 M0)Rz Ry)as(_&addr&slot&idx&nv&_&_&_&A&S&I&_).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
destruct AI as(Acc&_&AS).
intros M' Hh;exact(Qeq9.add_quick X origin L y src hp R packet dir addr slot idx Before Small M Hh Acc(Yl6H y hp dir _ _ M AS)(YeM2 y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End QeqA.
Module QeqB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qhv Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgT QdgU QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz.
Import IRPreSettled Qdgf.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QJ.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf QzV.
Import List.
Import QdgT QdgU QdgZ QdVb QdVZ QdVc QdhY Q83 Qdgf IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ Qem Qgc QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS.
Import QdXK Qdgf IRPreSettled.
Import QdTm Qdgi Q83 Qdgl Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qdhh.
Import Qeon QeqA.
Import Qepz Qdho Qeq0 QdgZ.
Local Opaque stride_quote no_rows quick_call cquote Yg6.
Theorem scan_step L(start z:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start Ybf z -> (forall q y,List.In q YtO ->reached Ybf z q y ->YSf y) ->settled Ybf z Ymlr lean_extra(Yh guestFn_idx_start_storage)small_index -> (forall q y,(q=Yh guestFn_add_storage_write \/q=Yh guestFn_remove_storage_write) ->reached Ybf z q y ->QeqA.compact_entry L y) ->settled Ybf z Ymlr lean_extra Yg6(lean_price L).
Proof.
intros M Rz Entries Price Compact.
destruct(lean_checked L)as(price&Q&Small).
refine(QdkC.YlTu Ybf z Ymlr lean_extra Yg6 price(lean_price L)_ Small).
refine(Yl69 Ybf z Ymlr lean_extra stride_quote row_open _ no_rows _(quick_call L)_ 60 Yg6 _ Q).
- exact(Ymlt Ybf z).
- intros f ps body rt n Lk Fl Qf;discriminate Qf.
- intros f ps body rt n Lk Sp;destruct(quick_cases L f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
exact Price.
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YtO)by(right;left;reflexivity).
refine(Qep2.Ymkk _ z Ymlr lean_extra _ M Rz ltac:(vm_compute;discriminate) (fun y Ry=>(Entries _ y I Ry))_);intros y Ry;exact(QeqA.add_at_entry L _ z y M Rz Ry(Compact _ y(or_introl eq_refl)Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yl4I _ _ _ _ Lk)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YtO)by(right;right;left;reflexivity).
refine(Qep3.remove_at_rate Ybf z Ymlr lean_extra _ _);intros y Ry;exact(QeqA.remove_at_entry L _ z y M Rz Ry(Compact _ y(or_intror eq_refl)Ry)).
Qed.
End QeqB.
Module QeqC.
Import Base Classical.
Import words.
Import panSem panProps.
Import QZ.
Open Scope N_scope.
  Section Steps.
Context {F:Type}.
Implicit Types s t:state 64 F.
Definition stepped s(data:word 64)(width n top:N):Prop:=forall i,i<n ->exists k:word 64,Yl s data(i*width)=Word k/\i<=w2n k/\w2n k<=top.
Lemma Ymm3 s data width top:stepped s data width 0 top.
Proof. intros i H;exfalso;exact(N.nlt_0_r i H). Qed.
Lemma Ymm4 s data width n top:stepped s data width n top ->n<=top+1.
Proof.
intros H;destruct(N.eq_dec n 0)as[-> |Pos];[apply N.le_0_l|].
destruct(H(n-1)ltac:(lia))as(k&_&Low&High);lia.
Qed.
Lemma Ymm5 s data width n top next:top<=next ->stepped s data width n top ->stepped s data width n next.
Proof. intros L H i B;destruct(H i B)as(k&C&Low&High);exists k;split;[exact C|split;[exact Low|exact(N.le_trans _ _ _ High L)]]. Qed.
  Lemma Ymm6 s t data next width n top: (forall i,i<n ->Yl t next(i*width)=Yl s data(i*width)) ->stepped s data width n top ->stepped t next width n top.
Proof. intros Same H i B;destruct(H i B)as(k&C&R);exists k;split;[rewrite(Same i B);exact C|exact R]. Qed.
  Lemma Ymm7 s data width n(idx:word 64):stepped s data width n(w2n idx) -> (forall i,i<n ->Yl s data(i*width)<>Word idx) ->n<=w2n idx.
Proof.
intros H Absent;destruct(N.eq_dec n 0)as[-> |Pos];[apply N.le_0_l|].
destruct(H(n-1)ltac:(lia))as(k&C&Low&High).
assert(Ne:w2n k<>w2n idx).
{ intros E;apply(Absent(n-1)ltac:(lia));rewrite C;f_equal.
rewrite<-(n2w_w2n k),<-(n2w_w2n idx),E;reflexivity. }
lia.
Qed.
Theorem Ymm8 s t data next width n(idx:word 64):stepped s data width n(w2n idx) -> (forall i,i<n ->Yl s data(i*width)<>Word idx) -> (forall i,i<n ->Yl t next(i*width)=Yl s data(i*width)) ->Yl t next(n*width)=Word idx ->stepped t next width(n+1) (w2n idx).
Proof.
intros H Absent Same New i B;destruct(N.eq_dec i n)as[-> |Ne].
- exists idx;split;[exact New|split;[exact(Ymm7 s data width n idx H Absent)|apply N.le_refl]].
- exact(Ymm6 s t data next width n(w2n idx)Same H i ltac:(lia)).
Qed.
Theorem Ymm9 s t data width n j top:stepped s data width n top ->j<n -> (forall i,i<n-1 ->i<>j ->Yl t data(i*width)=Yl s data(i*width)) -> (j<n-1 ->Yl t data(j*width)=Yl s data((n-1)*width)) ->stepped t data width(n-1)top.
Proof.
intros H J Same Moved i B;destruct(N.eq_dec i j)as[-> |Ne].
- destruct(H(n-1)ltac:(lia))as(k&C&Low&High);exists k;split;[rewrite(Moved B);exact C|split;[lia|exact High]].
- destruct(H i ltac:(lia))as(k&C&R);exists k;split;[rewrite(Same i B Ne);exact C|exact R].
Qed.
End Steps.
  Definition YmmA {F}(s t:state 64 F)(data:word 64)cap top:=forall i,i<cap ->Yl t data(i*40)=Yl s data(i*40) \/exists k:word 64,Yl t data(i*40)=Word k/\i<=w2n k/\w2n k<=top.
  Definition YmmB {F}(s t:state 64 F)(l data:word 64)cap(hp:word 64)top:=YmmA s t data cap top/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n l \/w2n l+24<=w2n a) ->(w2n a+8<=w2n data \/w2n data+40*cap<=w2n a) ->memory t a=memory s a.
Lemma YmmC {F}(s t:state 64 F)l data cap hp top:memory t=memory s ->YmmB s t l data cap hp top.
Proof. intros E;split;[intros i _;left;unfold Yl;now rewrite E|intros a _ _ _;now rewrite E]. Qed.
End QeqC.
Module QeqD.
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
Import QN QT QU Qda Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q2j Qf0 Q1d Qab Q5M QZ QcQ QeqC.
Import Lia ZArith.
Open Scope N_scope.
  Lemma small_index i:i<2^63 ->YeS(n2w i)=i+2^63.
Proof.
intros H;unfold YeS;rewrite w2n_n2w;change(INT_MIN 64)with(2^63);change(dimword 64)with(2^63+2^63).
rewrite(N.mod_small i)by lia;apply N.mod_small;lia.
Qed.
Lemma row_word {F}(s:state 64 F)data i width idx flag:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->eval s Ye0A=Some(ValWord flag) -> (flag<>n2w 0 ->Yl s data(i*width)=Word idx) /\(flag=n2w 0 ->Yl s data(i*width)<>Word idx).
Proof.
intros Id P W X G.
assert(E:eval s(Ye04(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ cbn[Ye04 loc eval extra.OPT_MMAP];rewrite P,Id,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
unfold Ye0A in G;cbn[eval]in G;rewrite E in G;cbn[loc eval]in G;rewrite X in G.
unfold Yl;cbn in G.
destruct(classical_dec _)as[_|_]in G;[|discriminate G].
destruct(memory s _)as[w]in G|-*;cbv beta iota in G.
destruct(bool_decide(w=idx))eqn:T;injection G as<-;split;intros H.
- apply bool_decide_spec in T;rewrite T;reflexivity.
- discriminate H.
- exfalso;apply H;reflexivity.
- intros Q;injection Q as Q;rewrite(proj2(bool_decide_spec _)Q)in T;discriminate T.
Qed.
  Lemma step_word {F}(s t:state 64 F)data i width idx r:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->evaluate(Ye0J,s)=(r,t) ->match r with None=>Yl s data(i*width)<>Word idx|Some(panSem.Return _)=>Yl s data(i*width)=Word idx/\memory t=memory s|_=>True end.
Proof.
intros Id P W X E;unfold Ye0J in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye0A)as[[[test]| | ]|]eqn:G in E;try solve[injection E as<- <-;exact I].
destruct(row_word s data i width idx test Id P W X G)as(Yes&No).
destruct(bool_decide(test=n2w 0))eqn:T in E;cbn[negb]in E.
- pose proof(proj1(bool_decide_spec _)T)as Z.
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(evaluate(Assign _ _ _,s))as[r1 u]eqn:A in E;rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite(Ybj _ _ _ _ Id)in A.
destruct(is_valid_value _ _ _ _)in A;injection A as<- <-;injection E as<- <-;[exact(No Z)|exact I].
- assert(NZ:test<>n2w 0)by(intros Q;rewrite(proj2(bool_decide_spec _)Q)in T;discriminate T).
unfold Ye0I in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ye04 loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as<- <-;split;[exact(Yes NZ)|reflexivity].
Qed.
  Theorem YmmD {F}data n width idx i(s t:state 64 F)r:n<2^63 ->i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx -> (forall j,j<i ->Yl s data(j*width)<>Word idx) ->evaluate(YwP,s)=(r,t) ->match r with None=>memory t=memory s/\(forall j,j<n ->Yl s data(j*width)<>Word idx) |Some(panSem.Return rv)=>memory t=memory s/\exists j,j<n/\rv=ValWord(data+n2w(j*width))%w/\Yl s data(j*width)=Word idx|_=>True end.
Proof.
intros Small;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Le P Id Nn W X Seen E.
unfold YwP in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;exact I].
cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs in Guard.
assert(Order:(Zs(n2w i:word 64)<Zs(n2w n:word 64))%Z<->i<n).
{ pose proof(signed_index_Z(n2w i:word 64))as A;pose proof(signed_index_Z(n2w n:word 64))as B.
rewrite(small_index i(N.le_lt_trans _ _ _ Le Small))in A;rewrite(small_index n Small)in B.
change(INT_MIN 64)with 9223372036854775808 in A,B;change(2^63)with 9223372036854775808 in A,B.
clear -A B;revert A B;generalize(Zs(n2w i:word 64))(Zs(n2w n:word 64));intros x y A B;lia. }
destruct(Z.ltb_spec(Zs(n2w i:word 64))(Zs(n2w n:word 64)))as[Lt|Ge];injection Guard as<-;[apply Order in Lt|].
2:{ cbn in E;injection E as<- <-;split;[reflexivity|intros j J;apply Seen;destruct(N.lt_ge_cases i n)as[L|L];[apply Order in L;lia|lia]]. }
change(negb _)with true in E.
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;exact I|apply N.eqb_neq in Tick].
destruct(evaluate(Ye0J,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye0K(dec_clock s)u data i width _ Id P W Row)as Case;pose proof(step_word(dec_clock s)u data i width idx _ Id P W X Row)as Seat.
- destruct res;try solve[injection E as<- <-;exact I];try contradiction.
destruct Seat as(Cell&Mem);injection E as<- <-;split;[exact Mem|exists i;split;[lia|split;[exact Case|exact Cell]]].
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];try(rewrite FLOOKUP_UPDATE;try reflexivity;assumption).
intros j J;destruct(N.eq_dec j i)as[-> |Ne];[exact Seat|exact(Seen j ltac:(lia))].
Qed.
End QeqD.
