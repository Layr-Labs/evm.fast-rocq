From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0002 ProofBatch0028 ProofBatch0023 ProofBatch0010 ProofBatch0029 ProofBatch0039 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0014 ProofBatch0059 ProofBatch0006 ProofBatch0045 ProofBatch0044 ProofBatch0026 ProofBatch0049 ProofBatch0022 ProofBatch0018 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0021 ProofBatch0013 ProofBatch0046 ProofBatch0024 ProofBatch0060 ProofBatch0047 ProofBatch0040 ProofBatch0005 ProofBatch0038 ProofBatch0034 ProofBatch0032 ProofBatch0139 ProofBatch0119 ProofBatch0075 ProofBatch0077 ProofBatch0080 ProofBatch0082 ProofBatch0043 ProofBatch0073 ProofBatch0074 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0106 ProofBatch0070 ProofBatch0057 ProofBatch0068 ProofBatch0063 ProofBatch0089 ProofBatch0085 ProofBatch0090 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0120 ProofBatch0069 ProofBatch0065 ProofBatch0092 ProofBatch0062 ProofBatch0054 ProofBatch0127 ProofBatch0125 ProofBatch0053 ProofBatch0056 ProofBatch0137 ProofBatch0051 ProofBatch0095 ProofBatch0102 ProofBatch0055 ProofBatch0131 ProofBatch0041 ProofBatch0132 ProofBatch0103 ProofBatch0076 ProofBatch0050 ProofBatch0081 ProofBatch0058 ProofBatch0064 ProofBatch0086 ProofBatch0083 ProofBatch0087 ProofBatch0088 ProofBatch0078 ProofBatch0071 ProofBatch0105 ProofBatch0097 ProofBatch0130 ProofBatch0019 ProofBatch0072 ProofBatch0112 ProofBatch0104 ProofBatch0138 ProofBatch0096 ProofBatch0099 ProofBatch0123 ProofBatch0111 ProofBatch0101 ProofBatch0037 ProofBatch0134 ProofBatch0067 ProofBatch0009 ProofBatch0079 ProofBatch0114 ProofBatch0115 ProofBatch0129 ProofBatch0126 ProofBatch0113 ProofBatch0042 ProofBatch0118 ProofBatch0084 ProofBatch0124 ProofBatch0116 ProofBatch0133 ProofBatch0004 ProofBatch0135 ProofBatch0136 ProofBatch0066 ProofBatch0128 ProofBatch0121 ProofBatch0091 ProofBatch0117.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require List FunctionalExtensionality PropExtensionality Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcqK.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QCm QRb Q0d QNI QYb QPt QSt.
Definition YjB3:=Seq YsG YAm.
Lemma YjB4:List.forallb(YaG YsV outside_transaction)(functions guestAst)=true/\
enclosing_on_spine YjAS YsV outside_transaction Yb4=Some Y7W/\
enclosing_on_spine YjAW YsV outside_transaction Y7W=Some YjAX/\
checked_spine YsV outside_transaction YjAX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjB5 {F}(s z:state 64 F):mapped s ->reached Yb4 s YjB3 z ->exists u v,caller_path YjAS Y7W u Yb4 s/\
caller_path YjAW YjAX v Y7W u/\
caller_path YsV YjB3 z YjAX v.
Proof.
intros M R;destruct YjB4 as(Closed&Outer&Inner&Spine).
destruct(Y3a _ _ _ Closed _ _ Outer s z _(proj1 M)R eq_refl)as(u&U&Rest).
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(Y3a _ _ _ Closed _ _ Inner u z _ Cu Rest eq_refl)as(v&V&Tail).
pose proof(YP _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
exists u,v;split;[exact U|split;[exact V|exact(YUs _ _ Closed _ Spine v z _ Cv Tail eq_refl)]].
Qed.
Definition YjB6(tail:prog 64):=Seq(Store(YP5 false)(YVv false))
(Seq(Store(YP5 true)(YVv true))tail).
Definition YjB7:prog 64:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YdVK YjB3)).
Lemma YjB8:YjAa=YjB6 YjB7.
Proof. reflexivity. Qed.
End QcqK.
Module QcqL.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QCm QRb Q0d QNI QYb QPt QSt.
Import QcqK Qcpy Qby QtW.
Lemma YjB9 {F}(s z:state 64 F)logs c:Ya s(strlit "logs")logs ->caller_path YsV YjB3 z YjB7 s ->Ya z(strlit "nl")c ->w2n c=Ynl s logs.
Proof.
intros L Path Nl;unfold YjB7 in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(n&Read&R).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe s _ _(n2w 8)L)(Qby.loaded_word _ _)Read)as ->.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(lp&_&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(b&Zero&Last).
pose proof(YSE _ _ _ _ Last eq_refl)as ->.
destruct(YcY _ _ _ _ Zero)as(w&_&->).
unfold Ya in Nl;cbn[set_var set_locals locals]in Nl;rewrite !FLOOKUP_UPDATE in Nl.
injection Nl as<-;reflexivity.
Qed.
Definition YjBA {F}(s:state 64 F):=forall high u dst,reached Yb4 s(Store(YP5 high)(YVv high))u ->eval u(YP5 high)=Some(ValWord dst) ->w2n dst<w2n Yz.
Lemma YjBB {F}(s u v:state 64 F)high logs:code s=Yh ->YjBA s ->w2n Yz<=w2n(logs+n2w 8)%w ->reached Yb4 s(Store(YP5 high)(YVv high))u ->evaluate(Store(YP5 high)(YVv high),u)=(None,v) ->locals v=locals u/\Ynl v logs=Ynl u logs.
Proof.
intros C Slots High At E.
destruct(Y8S _ _ _ _ E)as(L&_&_&K);split;[exact L|].
unfold Ynl,Yaa;rewrite K;[reflexivity|].
intros dst val Ad V.
destruct(YdX6 s u _ _ _ C At ltac:(destruct high;reflexivity)V)as(w&->).
split;[intro Eq;pose proof(Slots high u dst At Ad)as Below;subst dst;exact(N.lt_irrefl _(N.le_lt_trans _ _ _ High Below))|exact I].
Qed.
End QcqL.
Module QcqM.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QCm QRb Q0d QNI QYb QPt QSt.
Import QcqK Qcpy Qby QtW.
Import QcqL QcqH QcqF Qcpw.
Lemma YjBC {F}(v z:state 64 F):code v=Yh ->caller_path YsV YjB3 z YjAX v ->exists ls rt rv t,QJ.entry_call v(strlit "encode_receipt")YjAZ(Yi guestFn_encode_receipt)ls rt/\
evaluate(Yi guestFn_encode_receipt,set_locals ls(dec_clock v))=(Some(panSem.Return rv),t) /\
shape_of rv=Comb[One;One] /\shape_of rv=rt/\
caller_path YsV YjB3 z(YjB6 YjB7)
(set_var(strlit "rc")rv(set_locals(locals v)t)).
Proof.
intros C Path;rewrite YjAb,YjB8 in Path.
inversion Path;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&Look&_)end.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,_,_,_;split;[eassumption|split;[eassumption|split;[assumption|split;[reflexivity|assumption]]]].
Qed.
Lemma YjBD {F}(s x z:state 64 F)logs c:code s=Yh ->YjBA s ->w2n Yz<=w2n(logs+n2w 8)%w ->reached Yb4 s(YjB6 YjB7)x ->caller_path YsV YjB3 z(YjB6 YjB7)x ->Ya x(strlit "logs")logs ->Ya z(strlit "nl")c ->w2n c=Ynl x logs.
Proof.
intros C Slots High At Path L Nl;unfold YjB6 in Path,At.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(a&A&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&B&Rest).
destruct(YjBB s x a false logs C Slots High(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))A)as(La&Ca).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
destruct(YjBB s a b true logs C Slots High(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))B)as(Lb&Cb).
rewrite<-Ca,<-Cb;apply(YjB9 b z logs c);[unfold Ya;rewrite Lb,La;exact L|exact Rest|exact Nl].
Qed.
End QcqM.
Module QcqN.
Import alist.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QiA QaP.
Import QAt Qagf QcqB Qcq8 Qcq4.
Import QWk Qbw Qbj Qax.
Import QcqC Qkg.
Import QbJ QcqD Qb3D Qb8t Qji.
Import QcqE QCm QRb Q0d QNI QYb QPt QSt.
Import QcqK Qcpy Qby QtW.
Import QcqL QcqH QcqF Qcpw.
Import Qaa QcqM.
Theorem YjBE {F}(s:state 64 F)out logs base:mapped s ->Yb5 s Yc9 Yc8 YG ->logs<>n2w 0 ->YD4 s logs(Ysl YG base) ->YjAr s out logs base ->YjBA s ->w2n Yz<=w2n(logs+n2w 8)%w ->forall z c,reached Yb4 s YjB3 z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64.
Proof.
intros M Layout Nz Data Carry Slots High z c At Nl.
destruct(YjB5 s z M At)as(u&v&U&V&Path).
destruct(Carry u U)as(Out&Slot&Hp&Keep).
destruct(YjAm u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ U)(cut_path_reaches _ _ _ _ _ V))as Rc.
pose proof(YP _ _(proj1 M)_ _ Rc)as Cv.
destruct(YjBC v z Cv Path)as(ls&rt&rv&t&Enter&Run&Shape&Result&Post).
rewrite YjAb,YjB8 in Rc.
set(en:=set_locals ls(dec_clock v))in*.
assert(Re:reached Yb4 s(Yi guestFn_encode_receipt)en).
{ eapply reached_child;[exact Rc|eapply bound_run;exact Enter]. }
set(x:=set_var(strlit "rc")rv(set_locals(locals v)t))in*.
assert(Rx:reached Yb4 s(YjB6 YjB7)x).
{ eapply reached_child;[exact Rc|eapply continuation_run;[exact Enter|exact Run|exact Shape|exact Result]]. }
assert(Lx:Ya x(strlit "logs")logs)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
rewrite(YjBD s x z logs c(proj1 M)Slots High Rx Post Lx Nl).
assert(Ct:Ynl x logs=Ynl s logs).
{ pose proof(proj2(YjAs s out logs base M Layout Nz Data Carry en rv t Re Run)_ High)as W.
change(memory t(logs+n2w 8)%w=memory v(logs+n2w 8)%w)in W.
rewrite Mem,Keep in W by(right;left;reflexivity).
change(Ynl t logs=Ynl s logs);unfold Ynl,Yaa;rewrite W;reflexivity. }
rewrite Ct;destruct Data as(_&_&(Bound&_)&_).
assert(Lim:8*4294967296<dimword 64)by(vm_compute;reflexivity);lia.
Qed.
End QcqN.
Module QcqO.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qah Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP QagL Qagf QcV Qbe Qwa QagN Qagh Qbu QdN QA0 QaG Qak Qgy QCm.
Import Qac QAt QcqC QcqI QCE Qb0e.
Import QcqJ QcqH QcqN QcqL QcqK QcqF Qcq4 Qcq8 Qkg.
Definition YjBF {F}(s:state 64 F)out logs:=forall p args,List.In p(YefQ YjAv YjAS Yb4) ->YN p(strlit "create_ether")args ->forall a,YjAu s out logs a ->YcF Yb4 s(YjAy s a)p(strlit "create_ether")args.
Theorem YjBG {F}(s:state 64 F)bo out logs base:mapped s ->Ya s(strlit "out")out ->Yj s out 16=panSem.Word logs ->YjJ(Yky(w2n base))s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
(forall a,YjAu s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->YjBF s out logs ->YjAr s out logs base.
Proof.
intros M Out Slot Floor Bo Apart Credits u Path.
assert(Keep:forall a,YjAu s out logs a ->memory u a=memory s a).
{ intros a In;refine(YjB2 s bo a M Bo(Apart a In)_ u Path).
intros p args Site Here;exact(Credits p args Site Here a In). }
split;[unfold Ya;rewrite(path_local _ _ _ _ _ _ Path(proj1 YjAt));exact Out|].
split;[unfold Yj;rewrite Keep by(now left);exact Slot|].
split;[|intros a D;apply Keep;right;exact D].
exact(Yph YjAS Yb4 s u Y7W _(proj2 YjAt)
(proj1 M)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Path)eq_refl).
Qed.
End QcqO.
Module QcqP.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QTd QmO QDX QcV QaG QY Qak QaO QaC Qag Qbc QJy QLG Q0n QSt QCm Qkj Qdq QdJ Qaa.
Local Opaque guestAst Yh Ybf Yeu.
Import QcGw Qb1L QLG QED Qqt Qah7 QL6 QAL QAt Qsv Qgo QZ Qbu Qc4.
Local Opaque guestAst Yh Ybf Yeu.
Import Qan Qad QZ QED QcGx QcqL.
Theorem YjBH {F}(s:state 64 F)bo arr out j:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Ya s(strlit "index")(n2w j) ->Yj s bo 32=panSem.Word arr ->w2n YG<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->YjJ(Yky(w2n out+96))s ->YdWB s out ->
(forall p args,YN p(strlit "create_ether")args ->YcF Yb4 s(field_word bo arr)p(strlit "create_ether")args) ->YjBA s.
Proof.
intros M Bo Id Init Front Above Room Floor Sponge Create high u dst At D.
pose proof(proj1 M)as C.
assert(Iw:Ya u(strlit "index")(n2w j))by(unfold Ya;rewrite(YejO high s u C At);exact Id).
pose proof(YhrQ s bo arr out j(j+1)C Bo Id ltac:(lia)Above Room)as Dest.
assert(Fit:w2n out+96<=w2n Yz)by(destruct Floor as(hp&_&Lo&Hi);lia).
pose proof(w2n_lt Yz)as Top.
pose proof(YdXK s bo arr out M Bo ltac:(lia)ltac:(lia)Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(YhrO high u j dst Iw D)as(b&p&Bu&Read& ->).
rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as<-;unfold Yj in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as<-.
destruct high;rewrite Yq by lia;lia.
Qed.
End QcqP.
Module QcqQ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qah Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP QagL Qagf QcV Qbe Qwa QagN Qagh Qbu QdN QA0 QaG Qak Qgy QCm.
Import Qac QAt QcqC QcqI QCE Qb0e.
Import QcqJ QcqH QcqN QcqL QcqK QcqF Qcq4 Qcq8 Qkg.
Import QcqO QcqP.
Theorem YjBI {F}(s:state 64 F)bo arr out logs hp j:mapped s ->Ya s(strlit "out")out ->Yj s out 16=panSem.Word logs ->logs<>n2w 0 ->w2n Yz<=w2n(logs+n2w 8)%w ->Yo s hp ->w2n out+96<=w2n hp<=w2n Yz ->YdWB s out ->YD4 s logs(Ysl YG hp) ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Ya s(strlit "index")(n2w j) ->Yj s bo 32=panSem.Word arr ->w2n YG<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->
(forall a,YjAu s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->YjBF s out logs ->
(forall p args,YN p(strlit "create_ether")args ->YcF Yb4 s(field_word bo arr)p(strlit "create_ether")args) ->
(forall en rv t,reached Yb4 s(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n Yz<=w2n a ->memory t a=memory en a) /\
(forall z c,reached Yb4 s YjB3 z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros M Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Credits Create.
assert(Floor:YjJ(Yky(w2n out+96))s)by(exists hp;auto).
assert(Top:YjJ(Yky(w2n hp))s)by(exists hp;split;[exact H|lia]).
pose proof(YjBG s bo out logs hp M Out Slot Top Bo Apart Credits)as Carry.
pose proof(YjBH s bo arr out j M Bo Id Cell Front Above Room Floor Sponge Create)as Slots.
split;[exact(YjAs s out logs hp M(proj2 Sponge)Nz Data Carry)|exact(YjBE s out logs hp M(proj2 Sponge)Nz Data Carry Slots High)].
Qed.
End QcqQ.
Module QcqR.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qam Qbt Qao QSt Qfl QfE Qco QbL Qgo Qbw Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm Q1s QUI Qwa QaN Qkg Qc4 Qcps Qcpt Qcpu.
Import QcqQ QED Qcq8 Qcq4 QaU QPw QagN QcqI QcqO QcqJ Qbu Qao.
Definition YjBJ(p:prog 64):=match p with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "create_ether")|_=>false end.
Definition YjBK f args:=YXu f args&&negb(Yj8y f).
Example create_walk:forallb(YaG YjBJ late)(functions guestAst)=true/\
walk YXv YjBJ late(fun _=>false)Yj91 YjBK(fun _ _=>false)Yb4=true.
Proof. vm_compute;split;reflexivity. Qed.
Example division_scratch:forallb(Qag.entry_ok(strlit "scratch_ptr")YXK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Scratch:Yb5 caller Yc9 Yc8 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKP O item bs arr tx msg(Yy3 bo rcs j).
Hypothesis Facts:Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Definition credit_live(u:S):=Before u/\held caller u.
Lemma YjBL(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YXv ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->credit_live s ->credit_live t.
Proof.
intros G D B K(Inv&Held);split.
- exact(Yj98 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t G D B K Inv).
- exact(held_data caller s t G Held).
Qed.
Lemma YjBM p u f args b ls rt v t:YjBK f args=true ->YN p f args ->reached Yb4 caller p u ->credit_live u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->credit_live(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Hk)Enter Run;unfold YjBK in Good;apply andb_true_iff in Good as(Good&No);split.
{ exact(Yj9C O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(Yj9K caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold YXu in Good.
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(YYy f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(YdKv f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(Yj9I u)). }
destruct(YSL f)eqn:Div.
{ unfold YSL in Div;apply bool_decide_spec in Div;subst f.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*;split.
- exact(Yar(strlit "scratch_ptr")YXK division_scratch(b,en)(proj1 M)(YAn(strlit "scratch_ptr")YXK division_scratch u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run).
- intros a _;refine(Yg3 b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
change(Yj8y f=true)in Good;rewrite Good in No;discriminate.
Qed.
Theorem credit_sites cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->forall q u,reached Yb4 caller q u ->YjBJ q=true ->credit_live u/\Yj91 q=true.
Proof.
intros P Run q u At0 Mark0.
destruct create_walk as(Closed&Walk).
refine(Yj7V YXv YjBJ late(fun _=>false)Yj91 YjBK(fun _ _=>false)Yb4 caller credit_live(fun q u=>credit_live u/\Yj91 q=true)
(proj1(path_mapped _ _ _ _ M0 Root))Closed YjBL _ YjBM _ _ Yb4 Walk caller q u(reached_root _ _)(Yj7N _ _ _ Run)
(conj(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(Yj9I caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[Yj91]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya2 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer YjBJ late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yh)Quiet Next);congruence. }
destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.
Definition credit_address a:=steady O bs log(Yy3 bo rcs j)a \/Yj9H caller a.
Lemma YjBN u a:credit_live u ->credit_address a ->memory u a=memory caller a.
Proof.
intros((C&_) &Hk)[Steady|Hi].
- exact(proj2(proj2 C)a Steady).
- exact(proj2 Hk a Hi).
Qed.
Lemma credit_memory cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->forall p args,YN p(strlit "create_ether")args ->forall a,credit_address a ->forall u b ls rt r t,reached Yb4 caller p u ->QJ.entry_call u(strlit "create_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->memory t a=memory u a.
Proof.
intros P Run p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:YjBJ p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites cut P Run p u At Mark)as(Inv&Cut).
assert(Effect:YjBK(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with Yj91(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true&&sender_args args=true)in Cut;cbn in Cut.
change(sender_args args&&true=true);rewrite Cut;reflexivity. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(YjBM p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(YjBN _ a After Addr)(eq_sym(YjBN _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed&Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(Yer _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(YdVp _ _ Closed(b,set_locals ls(dec_clock u))Cu Good err t E).
Qed.
Theorem credit_frames cut out logs:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->
(forall a,YjAu caller out logs a ->credit_address a) ->YjBF caller out logs/\
forall p args,YN p(strlit "create_ether")args ->YcF Yb4 caller(field_word bo rcs)p(strlit "create_ether")args.
Proof.
intros P Run Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold YjAy in*;rewrite(credit_memory cut P Run p args Here a(Cells a In)u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_&_&_&_& (_&Steady) &_).
unfold field_word in*;rewrite(credit_memory cut P Run p args Here _(or_introl Steady)u b ls rt r t At Enter E Finish);exact Same.
Qed.
 
Theorem credit_scan cut out logs hp:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->Ya caller(strlit "out")out ->Yj caller out 16=panSem.Word logs ->logs<>n2w 0 ->w2n Yz<=w2n(logs+n2w 8)%w ->Yo caller hp ->w2n out+96<=w2n hp<=w2n Yz ->YdWB caller out ->YD4 caller logs(Ysl YG hp) ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out ->
(forall a,YjAu caller out logs a ->credit_address a) ->
(forall en rv t,reached Yb4 caller(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros P Run Out Slot Nz High H Fit Sponge Data Front Above Room Cells.
destruct(credit_frames cut out logs P Run Cells)as(Logs&Field).
destruct Facts as(Bo&_&_&Id& (Cell&_) &_).
assert(Apart:forall a,YjAu caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W:Yy3 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yq in Hi by(pose proof(w2n_lt hp);lia);lia. }
destruct(YjBI caller bo rcs out logs hp j(path_mapped _ _ _ _ M0 Root)Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Logs Field)as(Encoder&Count).
split;[|exact Count];intros en rv t At E;destruct(Encoder en rv t At E)as(K&Keep).
split;[exact K|intros a(Hi&_);exact(Keep a Hi)].
Qed.
End Before.
Definition YjBO O bs log bo rcs j(caller:S)out(del:word 64):=del<>n2w 0 ->exists logs hp,Yj caller out 16=panSem.Word logs/\
logs<>n2w 0/\w2n Yz<=w2n(logs+n2w 8)%w/\
Yo caller hp/\w2n out+96<=w2n hp<=w2n Yz/\
YD4 caller logs(Ysl YG hp) /\
w2n YG<=w2n bo/\w2n bo+88<=w2n rcs/\w2n rcs+16*(j+1)+16<=w2n out/\
forall a,YjAu caller out logs a ->credit_address O bs bo log caller rcs j a.
End QcqR.
Module QcqS.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX QOg Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax.
Import Q17 Q0d Qah Qbw Qlk QX9 Qcpu.
Local Opaque YfFV.
 
Local Example tail_shape:YfFO=YfFa.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:forallb(YaG YqB outside_transaction)(functions guestAst)=true/\
excludes_site YqB outside_transaction YfFV=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yh ->reached stable_site s q t ->YqB q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya2 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site YqB outside_transaction child=true).
{ pose proof(YaU _ _(proj1 exclude_stable_push)child v q t(Yfi _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply Yer;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Theorem YjBP {F}(s z len zero t:state 64 F)hp ls rv read n cap:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap) ->Ya s(strlit "nl")n ->w2n n<=w2n cap ->8*w2n cap<dimword 64 ->evaluate(Yi guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in
evaluate(YdL5,writer)=(None,len) ->eval len YdLG=Some read ->evaluate(YdVK,set_var(strlit "stable_lp")read len)=(None,zero) ->evaluate(YdLM,zero)=(None,t) ->forall a,YpM a ->memory t a=memory s a.
Proof.
intros M H Limit Els Nl Le Fit Run.
destruct(YdL3(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)as(esz&c&Width&Count&Stop&Span& -> &Header&Base&Eight&Sixteen).
assert(esz=n2w 8/\c=cap)as(-> & ->).
{ subst ls;unfold Ya in Width,Count;cbn[set_locals locals]in Width,Count;rewrite !FLOOKUP_UPDATE in Width,Count.
repeat match type of Width with context[decide ?P]=>destruct(decide P)as[E|E];[try discriminate E|try contradiction(E eq_refl)]end;repeat match type of Count with context[decide ?P]=>destruct(decide P)as[E'|E'];[try discriminate E'|try contradiction(E' eq_refl)]end;injection Width as<-;injection Count as<-;split;reflexivity. }
assert(Size:w2n(n2w 8*cap)%w=8*w2n cap)by(rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;reflexivity).
rewrite Size in Span.
set(data:=Yab hp(n2w 24))in*;intros writer Put Read Zero Loop a Hi.
assert(Mz:mapped z)by(exact(YQ _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YQ _ _ _ _ Put Mz)).
pose proof(w2n_lt Yz)as Small.
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybe;apply YaS).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yq by lia;reflexivity).
assert(Nw:Ya writer(strlit "nl")n)by(apply Yat;[discriminate|exact Nl]).
pose proof(YbK writer len _(Var Local(strlit "nl"))_ n Addr Nw Put)as(_&_&Away).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));apply YaS).
assert(B:Yj len hp 0=panSem.Word data).
{ unfold Yj in*;rewrite Away;[exact Base|intro E;pose proof(f_equal w2n E)as E1;rewrite Off,Yq in E1 by lia;lia]. }
pose proof(Ytb len _ hp 0 data read L B Read)as ->.
destruct(YcY _ _ _ _ Zero)as(v& [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in*.
assert(Ne:Ya en(strlit "nl")n).
{ apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact Nw]]. }
assert(Pe:Ya en(strlit "stable_lp")data)by(apply Yat;[discriminate|apply YaS]).
assert(Ie:Ya en(strlit "i")(n2w 0))by apply YaS.
rewrite(Yj9i en t data n Ml Pe Ie Ne ltac:(lia)Loop a Hi).
change(memory len a=memory s a);rewrite Away.
- exact(Yj9d(set_locals ls(dec_clock s))z hp _ a(proj1 M)H Limit Run Hi).
- apply Yj9c;[exact Hi|rewrite Off;lia].
Qed.
Local Ltac YdQR Path Edge Tail Mark:=let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(p&v&Edge&Tail)];[rewrite<-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark:=lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;let Off:=fresh in assert(Off:excludes_site YqB outside_transaction p=true)by reflexivity;pose proof(YaU _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Lemma YjBQ {F}(x y:state 64 F)n:Ya x(strlit "stable_log_cap")n ->Ya x(strlit "nl")n ->8*w2n n<dimword 64 ->evaluate(YfFW,x)=(None,y) ->exists cap,Ya y(strlit "stable_log_cap")cap/\Ya y(strlit "nl")n/\w2n n<=w2n cap/\8*w2n cap<dimword 64.
Proof.
intros Cap Nl Fit Run.
assert(G:eval x(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Cap;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
unfold bool_decide;destruct(decide _);reflexivity. }
rewrite evaluate_eqn in Run;unfold YfFW in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run.
destruct(decide(n=n2w 0))as[Z|Z].
- subst n;rewrite ?fix_clock_evaluate in Run.
change(evaluate(Assign Local(strlit "stable_log_cap")(Const(n2w 1)),x)=(None,y))in Run.
destruct(YcY _ _ _ _ Run)as(v& [= <-] & ->).
exists(n2w 1);split;[apply YaS|split;[apply Yat;[discriminate|exact Nl]|split;vm_compute;[discriminate|reflexivity]]].
- change(evaluate(panLang.Skip,x)=(None,y))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exists n;split;[exact Cap|split;[exact Nl|split;[lia|exact Fit]]].
Qed.
Lemma YjBR {F}(y:state 64 F)body ls rt cap:code y=Yh ->Ya y(strlit "stable_log_cap")cap ->QJ.entry_call y(strlit "lst_new")YfFY body ls rt ->body=Yi guestFn_lst_new/\ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap).
Proof.
intros C Cap(vs&Args&L&_).
assert(Two:extra.OPT_MMAP(eval y)YfFY=Some[ValWord(n2w 8);ValWord cap]).
{ unfold YfFY;cbn[extra.OPT_MMAP].
change(eval y(Var Local(strlit "stable_log_cap")))with(FLOOKUP(locals y)(strlit "stable_log_cap"));rewrite Cap;reflexivity. }
rewrite Two in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _;split;reflexivity.
Qed.
Theorem YjBS {F}(s u:state 64 F)q hp n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "nl")n ->8*w2n n<dimword 64 ->reached YfFO s q u ->YqB q=true ->forall a,YpM a ->memory u a=memory s a.
Proof.
intros M H Limit Nl Fit At Mark a Hi;rewrite tail_shape in At;unfold YfFa in At.
YdQR At E1 P1 Mark.
YdQR P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with V:eval s(Var Local(strlit "nl"))=Some ?v|- _=>change(FLOOKUP(locals s)(strlit "nl")=Some v)in V;unfold Ya in Nl;rewrite Nl in V;injection V as<- end.
match goal with Run:evaluate(YfFW,?x)=(None,?y) |- _=>assert(Cx:Ya x(strlit "stable_log_cap")n)by apply YaS;assert(Nx:Ya x(strlit "nl")n)by(apply Yat;[discriminate|exact Nl]);destruct(YjBQ x y n Cx Nx Fit Run)as(cap&Cy&Ny&Le&Fc);pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfFW eq_refl x y None(proj1 M)Run)as Keep;change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;assert(My:mapped y)by(exact(YQ _ _ _ _ Run M));assert(Hy:Yo y hp)by(unfold Yo;rewrite G;exact H)end.
unfold YfFZ in P2;YdQR P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>assert(Off:excludes_site YqB outside_transaction body=true)by(eapply Yer;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);pose proof(YaU _ _(proj1 exclude_stable_push)body x q u(Yfi _ _ _ _(proj1 My)E3)Off P3);congruence end.
- lazymatch goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body ?ls _|- _=>destruct(YjBR y body ls _ cap(proj1 My)Cy Ent)as(-> &Els)end.
assert(C3:=Yfi _ _ _ _(proj1 My)E3).
unfold YfFX in P3;YdQR P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=Yfi _ _ _ _ C3 E4).
YdQR P4 E5 P5 Mark.
assert(C5:=Yfi _ _ _ _ C4 E5).
YdQR P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=Yfi _ _ _ _ C5 E6).
YdQR P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(Yfi _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yi guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),S:evaluate(YdL5,_)=(None,?st),V:eval ?st YdLG=Some ?read,Z:evaluate(YdVK,_)=(None,?zero),Loop:evaluate(YdLM,?zero)=(None,?last) |- _=>rewrite(YjBP y z st zero last hp ls rv read n cap My Hy Limit ltac:(first[exact Els|reflexivity])Ny Le Fc R S V Z Loop a Hi),Mem;reflexivity end.
Qed.
End QcqS.
Module Q9T.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qao Qsq QaP Qbj Qde Qqo QaH Qfl QfE Qco QbL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm QaN Qkg Qc4 QZH QLv QQS QsU Qf7 QaC Qa0 QcmX QcG Q0y QYt.
 
Definition Yym:=Yhrg true.
Example rows_push:stable_push=Yhrf true Yym.
Proof. vm_compute;reflexivity. Qed.
Import Qcpu Qcpt QcqS.
 
Definition YjBT f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["alloc";"lst_new";"lst_push";"memcpy";"trap_with"]).
Example rows_scan:spine_target[strlit "out"]store_leaf YqB(fun f _=>YjBT f)receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example list_pointer:forallb(Qag.entry_ok(strlit "scratch_ptr")YjBT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjBU {F}(u t:state 64 F)f args b ls rt v:code u=Yh ->YjBT f=true ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals u)(strlit "scratch_ptr").
Proof.
intros C L Enter Run.
exact(Yar(strlit "scratch_ptr")YjBT list_pointer(b,set_locals ls(dec_clock u))C(YAn(strlit "scratch_ptr")YjBT list_pointer u _ _ _ _ _ C Enter L)_ t Run).
Qed.
Example YjBV:QcA.keeps_local(strlit "nl")YsG=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_sites:enclosing_on_spine YqB YPj late receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example rows_loop_marks:(YjY[]YsG&&Yhm YsG&&excludes_site Yl1 Ymb YsG)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_tail_marks:(YjY[]YAm&&Yhm YAm&&excludes_site Yl1 Ymb YAm)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_push_marks:(YjY[](Yi guestFn_lst_push) &&Yhm(Yi guestFn_lst_push) &&excludes_site Yl1 Ymb(Yi guestFn_lst_push))%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_observed:forallb(YaG YqB writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_mark:YqB stable_push=true.
Proof. vm_compute;reflexivity. Qed.
Lemma entry_same {F}(s:state 64 F)f args b ls rt b' ls' rt':QJ.entry_call s f args b ls rt ->QJ.entry_call s f args b' ls' rt' ->b'=b/\ls'=ls/\rt'=rt.
Proof. intros(vs&A1&L1&_)(vs' &A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;auto. Qed.
Lemma YjBW {F} mark p p'(s u u':state 64 F)x:caller_path mark p u x s ->caller_path mark p' u' x s ->p=p' /\u=u'.
Proof.
intro A;revert p' u';induction A as[H|k sh e b s v Off E Sh _ IH|a b s mid Off E _ IH|k sh f args q s pc ls rt v mid Off Enter E S1 S2 _ IH];intros p1 u1 B.
- inversion B;subst;try congruence;auto.
- inversion B;subst;[congruence|].
match goal with X:eval s e=Some ?w|- _=>assert(w=v)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:evaluate(a,s)=(None,?w) |- _=>assert(w=mid)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:QJ.entry_call _ _ _ _ _ _,Y:QJ.entry_call _ _ _ _ _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ X Y)as(? & ? & ?);subst end.
match goal with X:evaluate(?b,?e)=(Some(panSem.Return ?w),?z),Y:evaluate(?b,?e)=(Some(panSem.Return ?w'),?z') |- _=>assert(w=w')by congruence;assert(z=z')by congruence;subst end.
apply IH;assumption.
Qed.
 
Lemma YjBX(c x t:S)bo l P:mapped c ->reached Yb4 c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->Yan x bo 72 l ->YB4 x l P ->evaluate(stable_push,x)=(None,t) ->exists w u,evaluate(Yym,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\
(forall a,P a ->memory w a=memory x a) /\mapped w/\memaddrs w=memaddrs x/\be w=be x/\
(forall lo,YjJ(YNp lo)x ->YjJ(YNp lo)w) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,YpM a ->memory w a=memory x a) /\
reached stable_push x Yym w/\
forall q z,reached stable_push x q z ->YPj q=true ->reached Yym w q z.
Proof.
intros Mc From M Bo(Dom&Ptr)Live Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold Yhrf in Run.
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(YIk _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(Y0h true)pc ls rt)as Enter.
assert(Types:shape_of rv=One/\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
destruct(Ya3 _ _ _ _ Tail)as(w&Store&Rest).
destruct(YdVj true x pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YLf x _ _ _(YdC x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Ya9(strlit "bo")(YQ8 true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YIh true)rv(set_locals(locals x)z))(Y6b true)=Some(ValWord v)).
{ destruct(YtR _ _ _ _ Store)as(v&Ev).
refine((fun H=>_)(YdVX c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YdVV List.In];auto)Ev));
[destruct H as(w0& ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YdVb true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold Yhrf.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v&Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(YfAH x z w l P(YIh true)(Y6b true)rv v M Live Call Val Store)as(_&Keep).
destruct(Ybl _ _ _ _ Store)as(Loc&Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ Store)as(D2&_&B2&_).
exists w,u;split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(Yat _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YQ _ _ _ _ Store(YQ _ _ _ _ Call0 M)).
- intros lo Top;unfold YjJ;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
exact(Yj8p _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(YjBU x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(Yj9e x z w l P(YIh true)(Y6b true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x Yym w).
{ rewrite Shape;unfold Yhrf;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold Yhrf in At.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(p&v0&E1&N1)];[discriminate Mark|].
inversion E1;subst.
+match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y|- _=>pose proof(Yer YPj late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock x))=Yh)Quiet N);congruence end.
+match goal with E:QJ.entry_call x _ _ ?b0 _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as<- <- end.
destruct(Ya2 _ _ _ _ N1)as[(<- &_)|(p1&v1&E2&N2)];[discriminate Mark|].
inversion E2;subst.
*destruct(Ya2 _ _ _ _ N2)as[(<- &_)|(p2&v2&E3&_)];[discriminate Mark|inversion E3].
*match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y|- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
Import Qbg Q1A.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy3 bo rcs j).
Local Abbreviation Inv0:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Definition Yhu(b:word 64)(len:N):=Writes0 b len \/
((b=raw/\len=24) \/(b=rd/\len=8*rc)) \/(b=stb/\len=24) \/(b=sd/\len=8*sc).
Local Abbreviation Steady:=(steady O bs log Yhu).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhu caller).
Hypothesis Free:YKP O item bs arr tx msg Yhu.
 
Definition YjBY(off:N)(l d:word 64)(count cap:N):=Yan caller bo off l/\Steady(bo+n2w off)%w/\
Yfg caller l d count cap/\0<cap/\count<=cap/\w2n l+24<=w2n d/\
forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w.
Definition YjBZ:=YjBY 40 raw rd rn rc/\YjBY 72 stb sd sn sc/\
YV raw 24 stb 24/\YV rd(8*rc)stb 24.
Hypothesis Facts:YjBZ.
Lemma YNc a:Steady a ->Steady0 a.
Proof. intros(In0&Out);split;[exact In0|intros b len W;exact(Out b len(or_introl W))]. Qed.
Lemma YX8 z hp off l d count cap(P:footprint):Inv0 z ->Yo z hp ->mapped z ->YjBY off l d count cap ->Yhu d(8*cap) ->(forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n d \/w2n d+8*cap<=w2n a)) ->Yan z bo off l/\YB4 z l P.
Proof.
intros((Pz&_&Sy) &_)H Mz((Dom&Cell) &Sc& (V1&V2&V3) &Pos&Size&Hd&Hw)Reg Apart.
unfold Yj in*.
split.
- split.
+rewrite(proj2 Mz);rewrite<-(proj2 Mc);exact Dom.
+unfold Yj;rewrite(Sy _(YNc _ Sc));exact Cell.
- exists hp,d,count,cap;split;[exact H|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[|exact Apart]]]]]].
+unfold Yfg,Yj;rewrite !Sy by(apply Hw;cbn;auto);auto.
+pose proof Pz as(_& (hq&_&_&_&Hq&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq.
destruct(Free _ _ Reg)as((B&L&I&B1&B2) &_);destruct(Fit B L I)as(_&_&End);lia.
Qed.
Theorem YjBa z t:Inv0 z ->reached Yb4 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->exists w u,reached Yb4 caller Yym w/\Carry w/\
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yym,w)=(None,u) /\
Yy t=Yy u/\memaddrs t=memaddrs u/\be t=be u/\
(forall q y,reached receipt_rows z q y ->YPj q=true ->reached Yym w q y) /\
forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj94 Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
destruct(Yj8x[strlit "out"]store_leaf YqB(fun f _=>YjBT f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybl _ _ _ _ Ev));exact E|rewrite(proj2(Ybl _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjBU u0 t0 f args b ls rt v(YP _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YsG,z)=(None,?m),B:caller_path _ _ _ YAm ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YQ _ _ _ _ Loop Mz)as M1.
 
set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhu a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\outside Yhu a).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhu b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhu raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhu rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhu stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhu sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YX8 z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YV in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YNc _ Sc))). }
destruct(YfFJ z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(Yj8q YsG z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfFb u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(Yhrm YqB stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YAm u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(Yj8o YAm u1(w2n hp)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(YX8 z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi&Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(Yc3 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YNc _ Sc))). }
assert(Live2:YB4 x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfg,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
destruct(YjBX caller x t1 bo stb P2 Mc Atx Mx Bx Slot72x Live2 Push)as(w&u&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(Yn _ _ _ _ _ _ Atx Edge)as Atw.
exists w,u;split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(YNc a A))]]. }
refine(Yj8v O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhu Free caller z w hp Cz H(Topw _ Top2)_ _ _ _).
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(exact(conj Hi Free1));apply Kept;exact(conj Hi(or_introl Free1)).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y3a YqB YPj late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjBW _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-  
intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcA.YeJ(strlit "nl")(YsG,z)YjBV _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(YjBS u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(Yhrm YqB stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(Yj9g z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End Q9T.
Module QcqT.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qam Qbt Qao QSt Qfl QfE Qco QbL Qgo Qbw Qbj.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QL6 QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QCm Q1s QUI Qwa QaN Qkg Qc4 Qcps Q9T Qcpt Qcpu.
 
Definition YjBb(caller:S)(del:word 64):=del<>n2w 0 ->forall en rv t,reached Yb4 caller(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition YjBc(caller:S)(del:word 64):=del<>n2w 0 ->forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64.
Example division_scratch:forallb(Qag.entry_ok(strlit "scratch_ptr")YXK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Scratch:Yb5 caller Yc9 Yc8 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKP O item bs arr tx msg(Yy3 bo rcs j).
Hypothesis Facts:Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Encoder:forall en rv t,reached Yb4 caller(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition both(u:S):=Before u/\held caller u.
Lemma owned_below(u:S)b len:Pk u ->O b len ->w2n b+len<=w2n Yz.
Proof.
intros(_& (hp&r1&r2&r3&Ptr&Al&Lim&Rest) &_)I.
decompose[and]Rest;match goal with X:forall b0 len0,O b0 len0 ->_|- _=>pose proof(X b len I)end;lia.
Qed.
Lemma YjBd p s t:before_leaf p=true ->reached Yb4 caller p s ->both s ->evaluate(p,s)=(None,t) ->both t.
Proof.
intros Leaf At(Inv&Hk)Run;split.
- exact(Yj9A O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j Free Facts p s t Leaf At Inv Run).
- assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
destruct(Yj99 O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts a e s t Leaf At Inv Run)as(dst&w&Ea&Ev&Reg).
destruct(Free dst 8 Reg)as((B&L&Ob&Lo&Hi) &_).
pose proof(owned_below s B L(proj1(proj1 Inv))Ob)as Cap.
refine(Yj9K caller s t Hk(conj(f_equal(fun g=>FLOOKUP g(strlit "scratch_ptr"))(proj2(Ybl _ _ _ _ Run)))_)).
intros x(High&_);refine(proj2(proj2(YbK s t a e dst w Ea Ev Run))x _);intro E;subst x;lia.
Qed.
Lemma YjBe p u f args b ls rt v t:YXu f args=true ->YN p f args ->reached Yb4 caller p u ->both u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->both(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Hk)Enter Run;split.
{ exact(Yj9C O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(Yj9K caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold YXu in Good.
destruct(Yj8w O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(YYy f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(YdKv f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(Yj9I u)). }
destruct(YSL f)eqn:Div.
{ unfold YSL in Div;apply bool_decide_spec in Div;subst f.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*;split.
- exact(Yar(strlit "scratch_ptr")YXK division_scratch(b,en)(proj1 M)(YAn(strlit "scratch_ptr")YXK division_scratch u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run).
- intros a _;refine(Yg3 b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
change(Yj8y f=true)in Good;unfold Yj8y in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
+split;[exact(YjBU u t(strlit "lst_new")args b ls rt v(proj1 M)eq_refl Enter Run)|intros a(High&_)].
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yaj u _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(Yj9d(set_locals ls(dec_clock u))t hp v a(proj1 M)H Lim Run High).
+assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
assert(Eb:b=Yi guestFn_encode_receipt)by(destruct Enter as(vs&_&Look&_);exact(Yaj u _ _ _ _ _ _ _ _(proj1 M)Fn Look));subst b.
refine(Yj9L u ls t(Encoder _ v t _ Run)).
eapply reached_child;[exact At|];destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
Theorem YjBf cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->exists z t,caller_path YsV receipt_rows z Yb4 caller/\both z/\evaluate(receipt_rows,z)=(None,t) /\
Yy cut=Yy t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
intros P Run.
refine(Yj8x YXv before_leaf YsV YXu Yb4 caller both
_ YjBd YjBe Yb4 receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(conj _(Yj9I caller))Run).
- intros s t D Dm B Lo(Inv&Hk);split;[|exact(held_data caller s t D Hk)].
exact(Yj98 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t D Dm B Lo Inv).
- exact(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P).
Qed.
End Before.
End QcqT.
Module Q8B.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qbj Qef.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qac QaL Qax Qao QaE4 Qbc Qaw Qak QaH QaC Qa0 Qeq Qam Qa9 Qkj.
 
Definition YjBg:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "out");panLang.Const(n2w 24)]).
Definition YjBh:list(exp 64):=[Var Local(strlit "del");Var Local(strlit "i")].
Definition clear_args(args:list(exp 64)):=match args with[RField k(Var Local x)]=>bool_decide(k=1)&&bool_decide(x=strlit "s")|_=>false end.
Definition clear_effect(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "clear_account_preserving_balance")&&clear_args args.
Definition YjBi(p:prog 64):=match p with panLang.Call(Some(None,None))f args=>clear_effect f args|_=>false end.
Definition scan_step(p:prog 64):=match p with|DecCall s sh f[Var Local a;Var Local b]q=>bool_decide(s=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(a=strlit "del")&&bool_decide(b=strlit "i")&&
(keeps[strlit "del";strlit "s"]YCZ clear_effect q&&walk[strlit "del";strlit "s"]YPj late YCZ YjBi clear_effect(fun _ _=>false)q)
|_=>false end.
Definition YjBj(f:funname)(args:list(exp 64)):=false.
Definition YjBk p:=match p with|Dec k One e(Seq(If g a panLang.Skip)panLang.Skip)=>bool_decide(k=strlit "del")&&(keeps[strlit "del"]scan_step YjBj a&&walk[strlit "del"]YPj late scan_step scan_step YjBj YjBj a)
|_=>false end.
Definition scan_body:=match Yym with Dec _ _ _(Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "del"))(panLang.Const(n2w 0)).
Example scan_shape:Yym=Dec(strlit "del")One YjBg(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip).
Proof. vm_compute;reflexivity. Qed.
Example scan_checked:YjBk Yym=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjBl(u:S)x(a b c:panSem.v 64)v:FLOOKUP(locals u)x=Some(panSem.RStruct[a;b;c]) ->eval u(RField 1(Var Local x))=Some v ->v=b.
Proof. intros L E;cbn[eval lookup_kvar]in E;rewrite L in E;vm_compute in E;congruence. Qed.
Import Qcpt.
Section Scan.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variable W:word 64->N->Prop.
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller).
Local Abbreviation Ok:=(Yj9D O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(out del:word 64).
 
Definition YjBm(a:word 64):=steady O bs log W a \/Yj9H caller a.
Local Abbreviation Steady:=YjBm.
 
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
 
Definition YjBn:=exists count stride keys ord,
(Yj caller del 24=Word count/\Steady(del+n2w 24)%w) /\(Yj caller del 8=Word stride/\Steady(del+n2w 8)%w) /\
(Yj caller del 32=Word keys/\Steady(del+n2w 32)%w) /\(Yj caller del 48=Word ord/\Steady(del+n2w 48)%w) /\
(forall off,List.In off[8;24;32;48] ->memaddrs caller(del+n2w off)%w) /\
forall index,w2n index<w2n count ->exists leaf,memory caller(Yfq ord index)=Word leaf/\Steady(Yfq ord index) /\
Key caller(keys+leaf*stride)%w.
Definition YjBo:=Ya caller(strlit "out")out/\Yj caller out 24=Word del/\steady O bs log W(out+n2w 24)%w/\(del<>n2w 0 ->YjBn).
Hypothesis Facts:YjBo.
Lemma YjBp:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma YjBq p u:reached Yb4 caller p u ->mapped u.
Proof. exact(path_mapped _ _ _ _ YjBp). Qed.
Lemma YjBr u:Pk u ->Key u(n2w 0).
Proof.
intro P;left;left;pose proof(Yj6I O ws item bs pl rows n bo arr tx log buf msg fence first u P).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
 
Definition YjBs(u:S):=Carry u/\(del<>n2w 0 ->held caller u).
Lemma YjBt u a:del<>n2w 0 ->YjBs u ->YjBm a ->memory u a=memory caller a.
Proof. intros Nz(C&Hk) [A|A];[exact(proj2(proj2 C)a A)|exact(proj2(Hk Nz)a A)]. Qed.
Definition scan_inv(u:S):=YjBs u/\Ya u(strlit "del")del.
Definition row_inv(u:S):=scan_inv u/\exists flag key v,FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[flag;ValWord key;v]) /\Key u key.
Lemma row_same K(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->List.In(strlit "del")K ->
(scan_inv s ->scan_inv t) /\(List.In(strlit "s")K ->row_inv s ->row_inv t).
Proof.
intros D Dm B L Id.
assert(A:scan_inv s ->scan_inv t).
{ intros((C&Hk) &X);split;[exact(conj(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first W caller s t D Dm B C)(fun Nz0=>held_data caller s t D(Hk Nz0)))|unfold Ya in*;now rewrite L]. }
split;[exact A|intros Is(X&flag&key&v&E&Kk);split;[exact(A X)|exists flag,key,v;split;[now rewrite L|]]].
exact(YSC bs tx log msg fence first s t key(Yj7d bs tx log msg fence first s t D Dm B)Kk).
Qed.
 
Lemma YjBu p u f args b ls rt:clear_effect f args=true ->reached Yb4 caller p u ->row_inv u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Good At(((C&_) &_) &flag&key&v&L&K)Enter;split;[exact(proj1 C)|exists key;split;[exact K|]].
unfold clear_effect in Good;apply andb_true_iff in Good as(Name&Good);apply bool_decide_spec in Name;subst f.
assert(Shape:exists k x,args=[RField k(Var Local x)] /\k=1/\x=strlit "s").
{ unfold clear_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
apply andb_true_iff in Good as(G1&G2);apply bool_decide_spec in G1,G2;do 2 eexists;repeat split;assumption. }
destruct Shape as(k&x& -> & -> & ->).
destruct(Yj7k u _ _ b ls rt _ _ _(proj1(YjBq _ u At))(proj2(proj2 credit_decls))Enter)as(_&w&E& ->).
pose proof(YjBl u _ _ _ _ _ L E)as X;injection X as ->.
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma clear_keeps p u f args b ls rt v t:clear_effect f args=true ->YN p f args ->reached Yb4 caller p u ->row_inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->row_inv(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run.
destruct(YjBu p u f args b ls rt Good At Inv Enter)as(P&key0&K0&A0).
assert(Writer:account_writer f args=true).
{ unfold clear_effect in Good;apply andb_true_iff in Good as(Name&_);unfold account_writer;rewrite Name;now rewrite orb_true_r. }
destruct(Yj8X O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt
Writer Here At Enter P key0 K0 A0 v t Run)as(_&Pt&Kt).
pose proof(Yj87 bs tx log msg fence first u t ls Kt)as Ku.
pose proof(Writers p u f args b ls rt key0 v t Writer Here At Enter P K0 A0 Run)as Hw.
destruct Inv as(((C&Hk) &X) &flag&key&w&L&K).
split;[split;[|exact X]|exists flag,key,w;split;[exact L|]].
- split;[exact(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first W caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl(Yj8t O ws item bs pl rows n bo arr tx log buf msg fence first W caller u t C Pt Ku))|].
exact(fun Nz0=>held_data caller t(set_locals(locals u)t)eq_refl(Yj9K caller u t(Hk Nz0)Hw)).
- exact(YSC bs tx log msg fence first u(set_locals(locals u)t)key(Yj81 bs tx log msg fence first u t(locals u)Ku)K).
Qed.
 
Lemma item_row p u i b ls rt v z:del<>n2w 0 ->reached Yb4 caller p u ->scan_inv u ->QJ.entry_call u(strlit "htab_item")[Var Local(strlit "del");i]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->row_inv(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros Nz At(C&X)Enter Run;pose proof(YjBq p u At)as M.
assert(Fn:FLOOKUP Yh(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yi guestFn_htab_item,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(@YdKv HostMemory.HostMemory(strlit "htab_item")eq_refl)as Read.
assert(Data:Yy z=Yy u).
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look;exact(Read vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run). }
destruct(Yj7l u _ _ _ b ls rt _ _ _ _(proj1 M)Fn Enter)as(-> &w1&index&E1&_&Ls).
unfold Ya in X;cbn[eval lookup_kvar]in E1;rewrite X in E1;injection E1 as<-.
set(en:=set_locals ls(dec_clock u))in*.
assert(T:Ya en(strlit "t")del/\Ya en(strlit "ordinal")index).
{ unfold Ya,en;rewrite Ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
destruct T as(T&Or).
destruct Facts as(_&_&_&Rows);destruct(Rows Nz)as(count&stride&keys&ord& (C1&S1) & (C2&S2) & (C3&S3) & (C4&S4) &Dom&Row).
pose proof(proj1 C)as(P&Kc&_);pose proof(fun a=>YjBt u a Nz C)as Sy.
assert(Slot:forall off w,List.In off[8;24;32;48] ->Yj caller del off=Word w ->Steady(del+n2w off)%w ->Yan en del off w).
{ intros off w Io G Sc;split;[change(memaddrs u(del+n2w off)%w);rewrite(proj2 M),<-(proj2 YjBp);exact(Dom off Io)|].
unfold Yj in*;change(memory u(del+n2w off)%w=Word w);rewrite(Sy _ Sc);exact G. }
assert(Same:scan_inv(set_var(strlit "s")v(set_locals(locals u)z))).
{ refine(proj1(row_same[strlit "del"]u(set_var(strlit "s")v(set_locals(locals u)z))Data(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))eq_refl)_ _(or_introl eq_refl))(conj C X)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros k[<-|[]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall k,Key u k ->Key(set_var(strlit "s")v(set_locals(locals u)z))k).
{ intros k;refine(YSC bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))k(Yj7d bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))Data _ _)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))). }
split;[exact Same|].
assert(Here:forall w,FLOOKUP(locals(set_var(strlit "s")w(set_locals(locals u)z)))(strlit "s")=Some w)by(intro w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybkj en z del index count v T Or(Slot 24 count ltac:(cbn;auto)C1 S1)Run)as[E|(In0&Tail)].
- rewrite Here,E;exists(ValWord(n2w 0)),(n2w 0),(ValWord(n2w 0));split;[reflexivity|rewrite<-E;exact(Keep _(YjBr u P))].
- destruct(Row index In0)as(leaf&Leaf&Sl&Kl).
destruct(Ybkg en z del keys stride ord index leaf v T Or(Slot 32 keys ltac:(cbn;auto)C3 S3)(Slot 8 stride ltac:(cbn;auto)C2 S2)
(Slot 48 ord ltac:(cbn;auto)C4 S4)(eq_trans(Sy _ Sl)Leaf)Tail)as(w&E).
rewrite Here,E;exists(ValWord(n2w 1)),(keys+leaf*stride)%w,w;split;[reflexivity|rewrite<-E;exact(Keep _(Kc _ Kl))].
Qed.
Lemma YjBv p:scan_step p=true ->exists sh q,p=DecCall(strlit "s")sh(strlit "htab_item")YjBh q/\
keeps[strlit "del";strlit "s"]YCZ clear_effect q=true/\
walk[strlit "del";strlit "s"]YPj late YCZ YjBi clear_effect(fun _ _=>false)q=true.
Proof.
unfold scan_step;intro H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
repeat rewrite andb_true_iff in H;destruct H as((((A&B) &C) &D) &K&L);apply bool_decide_spec in A,B,C,D;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma row_invariant(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del";strlit "s"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->row_inv s ->row_inv t.
Proof. intros D Dm B L;exact(proj2(row_same _ s t D Dm B L(or_introl eq_refl))(or_intror(or_introl eq_refl))). Qed.
Lemma scan_invariant(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->scan_inv s ->scan_inv t.
Proof. intros D Dm B L;exact(proj1(row_same _ s t D Dm B L(or_introl eq_refl))). Qed.
Lemma no_leaf p(s t:S):YCZ p=true ->reached Yb4 caller p s ->row_inv s ->evaluate(p,s)=(None,t) ->row_inv t.
Proof. intro Bad;discriminate Bad. Qed.
Lemma step_keeps p s t:del<>n2w 0 ->scan_step p=true ->reached Yb4 caller p s ->scan_inv s ->evaluate(p,s)=(None,t) ->scan_inv t.
Proof.
intros Nz Step At Inv Run;destruct(YjBv p Step)as(sh&q& -> &Keep&_).
destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qqo.YIk _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")YjBh b ls rt)as Enter.
assert(Types:shape_of v=sh/\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
pose proof(item_row _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(Yj7S[strlit "del";strlit "s"]YCZ clear_effect Yb4 caller row_inv row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)q Keep _ u Next Row Tail)as Final.
refine(scan_invariant u(YcQ s u(strlit "s"))eq_refl eq_refl eq_refl _(proj1 Final)).
intros k[<-|[]];unfold YcQ;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[discriminate E|reflexivity].
Qed.
Lemma YjBw p s:del<>n2w 0 ->scan_step p=true ->reached Yb4 caller p s ->~stopped(fst(evaluate(p,s))) ->scan_inv s ->forall q u,reached p s q u ->YPj q=true ->Ok q u.
Proof.
intros Nz Step At Calm Inv q u In0 Mark;destruct(YjBv p Step)as(sh&r& -> &_&Walk).
pose proof(YjBq _ s At)as M;pose proof(proj1 before_checks)as Closed.
destruct(Ya2 _ _ _ _ In0)as[(<- &_)|(x&w&Edge&Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ At Edge)as Atw.
assert(Calmw:~stopped(fst(evaluate(x,w))))by(intro B;exact(Calm(Yj7L(DecCall(strlit "s")sh(strlit "htab_item")YjBh r)_ _ _ eq_refl Edge B))).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer YPj late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yh)Quiet Next);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(item_row _ s _ _ _ _ _ _ Nz At Inv E B)as Row end.
refine(Yj7V[strlit "del";strlit "s"]YPj late YCZ YjBi clear_effect(fun _ _=>false)Yb4 caller row_inv Ok(proj1 YjBp)Closed
row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)_ _ x Walk _ q u Atw Calmw Row Next Mark).
+intros;discriminate.
+intros p s0 Cut At0 _ Inv0 q0 t0 In1 Mark1.
assert(Shape:exists f args,p=panLang.Call(Some(None,None))f args/\clear_effect f args=true).
{ unfold YjBi in Cut;destruct p;try discriminate Cut;destruct o as[[[?|][?|]]|];try discriminate Cut;do 2 eexists;split;[reflexivity|exact Cut]. }
destruct Shape as(f&args& -> &Eff).
pose proof(YjBq _ s0 At0)as M1.
assert(Here:q0=panLang.Call(Some(None,None))f args/\t0=s0).
{ destruct(Ya2 _ _ _ _ In1)as[(E&F)|(y&w0&Edge1&Next1)];[auto|exfalso].
inversion Edge1;subst.
match goal with E:QJ.entry_call s0 _ _ _ _ _|- _=>pose proof(Yer YPj late Closed _ _ _ _ _ _(proj1 M1)E ltac:(unfold clear_effect in Eff;apply andb_true_iff in Eff as(Name&_);apply bool_decide_spec in Name;subst f;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1:code(set_locals _(dec_clock s0))=Yh)Quiet Next1);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1(proj1(proj1 Inv0))))|].
intros f0 args0 b0 ls1 rt1 _[-> ->]Enter.
exact(proj2(YjBu _ s0 f0 args0 b0 ls1 rt1 Eff At0 Inv0 Enter)).
Qed.
Theorem YjBx w u:reached Yb4 caller Yym w ->YjBs w ->FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") ->evaluate(Yym,w)=(None,u) ->
(exists c,scan_inv c/\Yy u=Yy c/\memaddrs u=memaddrs c/\be u=be c) /\
forall q t,reached Yym w q t ->YPj q=true ->Ok q t.
Proof.
intros At C Out Run;pose proof(YjBq _ w At)as M.
pose proof scan_checked as Safe;rewrite scan_shape in*;cbn[YjBk]in Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as(_&Keep&Walk).
pose proof(proj2(proj2(proj1 C)))as Sy;destruct Facts as(Oc&Od&Sd&_).
pose proof(proj1 before_checks)as Closed.
pose proof Run as Run0;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval w YjBg)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
assert(V:val=ValWord del).
{ refine(loaded_word w _ val(out+n2w 24)%w del Read _ _).
- unfold Ya in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst val;change(set_locals _ w)with(set_var(strlit "del")(ValWord del)w)in Run;set(c:=set_var(strlit "del")(ValWord del)w)in*.
destruct(evaluate(_,c))as[res e]eqn:Body;injection Run as -> <-.
assert(Invc:scan_inv c).
{ split;[exact(conj(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0)))|].
unfold Ya,c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run(strlit "del")One YjBg(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Atc.
destruct(Ya3 _ _ _ _ Body)as(mid&If0&Skip0).
rewrite evaluate_eqn in Skip0;cbn[evaluate_body]in Skip0;injection Skip0 as<-.
pose proof(reached_child _ _ _ _ _ _ Atc(seq_left_run _ _ _))as Ati.
assert(G:exists g,eval c scan_guard=Some(ValWord g) /\(g=n2w 0 \/del<>n2w 0)).
{ pose proof If0 as I1;rewrite evaluate_eqn in I1;cbn[evaluate_body]in I1.
destruct(eval c scan_guard)as[[[g]| |]|]eqn:Eg;try discriminate I1;exists g;split;[reflexivity|].
destruct(decide(del=n2w 0))as[E|E];[left|right;exact E].
unfold scan_guard in Eg;cbn[eval lookup_kvar]in Eg;rewrite(proj2 Invc),E in Eg.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Eg;injection Eg as<-;reflexivity. }
destruct G as(g&Eg&Case).
pose proof(branch_run scan_guard scan_body panLang.Skip c g Eg)as Edge.
assert(Calmc:~stopped(fst(evaluate(If scan_guard scan_body panLang.Skip,c))))by exact(Yj7N _ _ _ If0).
split.
- exists mid;split;[|split;[reflexivity|split;reflexivity]].
rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;rewrite Eg in If0;cbn[ValWord]in If0.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(Yj7S[strlit "del"]scan_step YjBj Yb4 caller scan_inv scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ scan_body Keep c mid(reached_child _ _ _ _ _ _ Ati Edge)Invc If0).
intros p u0 f args b ls rt v t Bad;discriminate Bad.
+rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;injection If0 as<-;exact Invc.
- intros q t In0 Mark.
destruct(Ya2 _ _ _ _ In0)as[(<- &_)|(x1&w1&E1&N1)];[discriminate Mark|].
inversion E1;subst;match goal with R:eval w YjBg=Some ?v0|- _=>assert(v0=ValWord del)by congruence;subst v0 end.
change(set_var(strlit "del")(ValWord del)w)with c in N1.
destruct(Ya2 _ _ _ _ N1)as[(<- &_)|(x2&w2&E2&N2)];[discriminate Mark|].
inversion E2;subst.
2:{ destruct(Ya2 _ _ _ _ N2)as[(<- &_)|(x3&w3&E3&_)];[discriminate Mark|inversion E3]. }
destruct(Ya2 _ _ _ _ N2)as[(<- &_)|(x3&w3&E3&N3)];[discriminate Mark|].
pose proof(Yj7L(If scan_guard scan_body panLang.Skip)_ _ _ eq_refl E3)as Prop0.
inversion E3;subst.
match type of N3 with reached(if negb(bool_decide(?g0=_))then _ else _)_ _ _=>match goal with R:eval _ _=Some(ValWord g0) |- _=>pose proof(eq_trans(eq_sym R)Eg)as Eqg;injection Eqg as Eqg;rewrite Eqg in N3,Prop0 end end.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+rewrite ?On in Prop0;assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(Yj7V[strlit "del"]YPj late scan_step scan_step YjBj YjBj Yb4 caller scan_inv Ok(proj1 YjBp)Closed
scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ _ _ scan_body Walk _ q t(reached_child _ _ _ _ _ _ Ati Edge)_ Invc N3 Mark).
*intros;discriminate.
*intros;discriminate.
*intros p s Cut0 A0 Good0 I0 q0 t0 R0 Mk;exact(YjBw p s Nz Cut0 A0 Good0 I0 q0 t0 R0 Mk).
*intro B;exact(Calmc(Prop0 B)).
+destruct(Ya2 _ _ _ _ N3)as[(<- &_)|(x4&w4&E4&_)];[discriminate Mark|inversion E4].
Qed.
End Scan.
End Q8B.
Module QcqU.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
 
Lemma YjBy(z t:S):evaluate(receipt_rows,z)=(None,t) ->exists c,Ya z(strlit "nl")c.
Proof.
intro Run;destruct(Ya3 _ _ _ _ Run)as(u&Loop&_);unfold YsG in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop.
destruct(eval z(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl"))))as[g|]eqn:G;[|discriminate Loop].
clear Loop;cbn[eval lookup_kvar]in G.
destruct(FLOOKUP(locals z)(strlit "i"))as[[[a]| |]|];try discriminate G;destruct(FLOOKUP(locals z)(strlit "nl"))as[[[c]| |]|]eqn:N;try discriminate G.
exists c;exact N.
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
 
Definition YRl(caller:S):=Yb5 caller Yc9 Yc8 YG/\
YKP O item bs arr tx msg(Yhu bo rcs j raw rd stb sd rc sc) /\
Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j/\
YjBZ O bs bo log caller rcs j raw rd stb sd rn rc sn sc/\
YjBo O bs tx log msg fence first caller(Yhu bo rcs j raw rd stb sd rc sc)out del/\
 
YjBO O bs log bo rcs j caller out del.
Section Run.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
 
Definition YjBz:=forall p u f args b ls rt key v t,account_writer f args=true ->Qao.YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Writers:YjBz.
Hypothesis Storage:YRl caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Local Abbreviation W:=(Yhu bo rcs j raw rd stb sd rc sc).
Local Abbreviation Ok:=(Yj9D O ws item bs pl rows n bo arr tx log buf msg fence first).
Lemma YjC0:YKP O item bs arr tx msg(Yy3 bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma YjC1:YjBb caller del/\YjBc caller del.
Proof.
destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
assert(Both:del<>n2w 0 ->
(forall en rv t,reached Yb4 caller(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64)).
{ intro Nz;destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
assert(LowOut:w2n YG<=w2n out)by lia.
exact(credit_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query
be0 rcs skey fee j YjC0 Early0 Writers cut out logs hp P Run Out Slot Nonzero High H Fit(conj LowOut Scr)Data Front Above Room Cells). }
split;intro Nz;[exact(proj1(Both Nz))|exact(proj2(Both Nz))].
Qed.
Lemma early_exit:exists z t,caller_path YsV receipt_rows z Yb4 caller/\
YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z/\(del<>n2w 0 ->held caller z) /\
evaluate(receipt_rows,z)=(None,t) /\Yy cut=Yy t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
destruct(decide(del=n2w 0))as[Zero|Nz].
- destruct(Yj9F O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
YjC0(proj1(proj2(proj2 Storage)))cut P Run)as(z&t&Path&Inv&Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun Nz=>False_ind _(Nz Zero))Rest))).
- pose proof(proj1 YjC1)as Enc;destruct Storage as(Scr&_&Early0&_).
destruct(YjBf O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query be0 rcs skey fee j
YjC0 Early0 Writers(Enc Nz)cut P Run)as(z&t&Path& (Inv&Hz) &Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun _=>Hz)Rest))).
Qed.
Lemma rows_state z t:YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->reached Yb4 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
(exists c,scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del c/\
Yy t=Yy c/\memaddrs t=memaddrs c/\be t=be c) /\
forall q u,reached receipt_rows z q u ->YPj q=true ->Ok q u.
Proof.
intros Inv Hz At Tail;pose proof(proj2 YjC1)as Small;destruct Storage as(_&Free&Early0&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(YjBa O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Free Rows z t Inv At Tail)as(w&u&Atw&C&Out&Last&D1&D2&D3&Sites&Keep).
assert(Cw:YjBs O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(Yj9K caller z w(Hz Nz)_)].
destruct(YjBy z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
destruct(YjBx O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan w u Atw Cw Out Last)as((c&Inv1&E1&E2&E3) &Good).
split;[exists c;split;[exact Inv1|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|exact(eq_trans D3 E3)]]]|].
intros q y Aty Mark;exact(Good q y(Sites q y Aty Mark)Mark).
Qed.
 
Theorem YjC2:carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut.
Proof.
destruct early_exit as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
destruct(rows_state z t Inv Hz(cut_path_reaches _ _ _ _ _ Path)Tail)as((c& ((C&_) &_) &E1&E2&E3) &_).
exact(Yj8s O ws item bs pl rows n bo arr tx log buf msg fence first W caller c cut(eq_trans D1 E1)(eq_trans D2 E2)(eq_trans D3 E3)C).
Qed.
Theorem prefix_writers:forall q u,reached Yb4 caller q u ->YPj q=true ->Ok q u.
Proof.
refine(Yj9G O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
YjC0(proj1(proj2(proj2 Storage)))cut P Run _).
intros z At Inv _.
destruct early_exit as(z1&t&Path&Inv1&Hz1&Tail&_).
enough(Eq:z=z1)by(rewrite Eq;exact(proj2(rows_state z1 t Inv1 Hz1(cut_path_reaches _ _ _ _ _ Path)Tail))).
destruct before_checks as(_&_&_& (Closed&Where&A&B) &_).
pose proof(proj1(path_mapped _ _ _ _ M0 Root))as Cc.
destruct(QWk.Y3a YsV YsV late Closed _ _ Where caller z receipt_rows Cc At eq_refl)as(v&Pv&Inside).
destruct(YjBW _ _ _ _ _ _ _ Path Pv)as(_& <-).
pose proof(YP _ _ Cc _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(Ya2 _ _ _ _ Inside)as[(_&E)|(p&w&Edge&Next)];[exact(eq_sym E)||exact E|exfalso].
pose proof(Yfi _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(YaU _ _ Closed _ _ _ _ Cw A Next)as X;discriminate X.
- pose proof(YaU _ _ Closed _ _ _ _ Cw B Next)as X;discriminate X.
Qed.
Theorem YjC3:Yj8W O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt Name Here At Enter.
assert(Mark:YPj p=true)by(destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];exact Name).
destruct(prefix_writers p u At Mark)as(Pu&Good);exact(conj Pu(Good f args b ls rt Name Here Enter)).
Qed.
End Run.
 
Section Closed.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YRl caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Lemma prefix_query s key ret t:reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
pose proof(YaO _ _ _ _ At)as Le;rewrite Run,Ev in Le;cbn[snd]in Le.
exact(Yj6w O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(N.le_trans _ _ _ Time Le)World Ps A K).
Qed.
Lemma prefix_held:YjBz caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in*.
assert(In0:reached Yb4 caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:Yzx start caller b en)by(split;[exact In0|exact(Yn _ _ _ _ _ _ Root(Y6Z _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(Yj7s bs tx log msg fence first u ls key K)as Ke.
pose proof(Yj9b input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,Yzx start caller(Yi guestFn_get_account)s ->Pk s ->Ya s(strlit "addr")key0 ->Key s key0 ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
pose proof(YaO _ _ _ _(proj1 Ats))as Le;rewrite Run,Es in Le;cbn[snd]in Le.
exact(Yj9a O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0(Yj9b input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(N.le_trans _ _ _ Time Le)). }
refine(Yj9L u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(Yj9Y O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(Y3b u _ _ b ls rt _ _ _(proj1 Me:code u=Yh)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(Yj9Z O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem YjC4:carry O ws item bs pl rows n bo arr tx log buf msg fence first(Yhu bo rcs j raw rd stb sd rc sc)caller cut.
Proof. exact(YjC2 Layout(proj1 World)start caller cut M0 Base Root prefix_query prefix_held Storage P Run). Qed.
End Closed.
End Exit.
End QcqU.
Module QcqV.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qn0 QAm Qb9 Qcj Qd6 QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qbw Qhv Qao.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qiw Qci Qax Qbj Qbe Qqq Qtx Q1O QagO Qbo Qad QzJ QbHu Q3X Qjn Qav QbS Qkj Qeb Qcpm Qcpn QcqU.
 
Local Abbreviation destroy_account:=(Yi guestFn_destroy_account).
Local Abbreviation set_account:=(Yi guestFn_set_account).
Local Abbreviation get_account:=(Yi guestFn_get_account).
Local Abbreviation create:=(Yi guestFn_create_ether).
Local Abbreviation clear_account:=(Yi guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yi guestFn_acct_copy).
Definition account_mark(p:prog 64):bool:=match p with|DecCall x _ f _ _=>bool_decide(x=strlit "a")&&bool_decide(f=strlit "get_account_optional")
|Seq(panLang.Call(Some(None,None))f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "set_account")&&bool_decide(g=strlit "acct_is_empty")
|_=>false end.
Definition storage_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "outer")|_=>false end.
Definition account_names:=Eval vm_compute in quiet_names account_mark 200 tail_names.
Definition YjC5:=Eval vm_compute in quiet_names storage_mark 200 tail_names.
Definition YjC6 f:=existsb(fun k=>bool_decide(k=f))account_names.
Definition storage_quiet f:=existsb(fun k=>bool_decide(k=f))YjC5.
Definition below(p:prog 64):bool*bool:=match p with|DecCall _ _ f _ b=>(YjC6 f&&excludes_site account_mark YjC6 b,false)
|Seq a b=>(excludes_site account_mark YjC6 a&&excludes_site account_mark YjC6 b,false)
|Dec _ _ _ b=>(false,excludes_site storage_mark storage_quiet b)|_=>(false,false)end.
Definition YjC7 mark allow(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f[Var Local _])as c)q=>bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(mark p)&&excludes_site mark allow c&&walk[strlit "addr";strlit "a"]mark allow Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q|_=>false end.
Definition YjC8(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account")&&Yj84 f args.
Definition clear_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&Yj7n args&&Nat.eqb(List.length args)1.
Definition YjC9(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&Yj7n args&&Nat.eqb(List.length args)1.
Definition storage_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage").
Example YXn:forallb(YaG account_mark YjC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_closed:forallb(YaG storage_mark storage_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_bodies:(account_mark get_account,account_mark commit,storage_mark clear_storage)=(true,true,true).
Proof. vm_compute;reflexivity. Qed.
Example account_entry_walks:forallb(walk[strlit "addr"]account_mark YjC6 YCZ(YjC7 account_mark YjC6)(YXB Yj8I Y1Q)YjC8)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_entry_walks:forallb(walk[strlit "addr"]storage_mark storage_quiet YCZ(YjC7 storage_mark storage_quiet)(YXB Yj8I Y1Q)storage_only)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_walk:walk[strlit "addr"]storage_mark storage_quiet YCZ YCZ(YXB Yj7o Y1Q)clear_call destroy_account=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_walk:walk[strlit "addr"]storage_mark storage_quiet YCZ YCZ(YXB Yj7p Y1Q)YjC9 commit=true.
Proof. vm_compute;reflexivity. Qed.
Example prefix_entry_walks:walk[]account_mark YjC6 store_leaf YCZ(fun _ _=>true)account_writer Yb4=true/\
walk[]storage_mark storage_quiet store_leaf YCZ(fun _ _=>true)account_writer Yb4=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Entries.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
 
Section Marked.
Variables(mark:prog 64->bool)(allow:funname->bool)(Site:prog 64->S->Prop).
Hypothesis Closed:forallb(YaG mark allow)(functions guestAst)=true.
Definition marked(p:prog 64)(s:S):Prop:=~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->mark q=true ->Site q t.
Theorem marked_walk(en:S)key body cut calls nested:mapped en ->Pk en ->Ya en(strlit "addr")key ->walk[strlit "addr"]mark allow YCZ cut(YXB calls Y1Q)nested body=true ->
(forall p u f args b ls rt,calls f args=true ->YN p f args ->reached body en p u ->Inv en key u ->QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u))) ->
(forall p u f args b ls rt,nested f args=true ->YN p f args ->reached body en p u ->Inv en key u ->QJ.entry_call u f args b ls rt ->marked b(set_locals ls(dec_clock u))) ->
(forall p s,cut p=true ->reached body en p s ->Inv en key s ->marked p s) ->marked body en.
Proof.
intros M P A Walk Rules Nested CutSite Calm.
assert(Same:forall s t:S,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s t D Dm B Loc(Ps&Ks&As).
split;[exact(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(Yj7e bs tx log msg fence first en s t Ks(Yj7d bs tx log msg fence first s t D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
assert(Init:Inv en key en)by exact(conj P(conj(Yj7d bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
intros q0 t0;refine(Yj7V[strlit "addr"]mark allow YCZ cut(YXB calls Y1Q)nested body en(Inv en key)Site(proj1 M)Closed
Same ltac:(intros;discriminate)_ _(fun p s C At Good I=>CutSite p s C At I Good)body Walk en q0 t0(reached_root _ _)Calm Init).
- intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold YXB in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N0|R]|F0];[| |discriminate F0].
+destruct(Rules p u f args b ls rt N0 Here At Iu Enter w t Ev)as(_&Pt&Kt);destruct Iu as(Pu&Ku&Au).
pose proof(Yj87 bs tx log msg fence first u t ls Kt)as Kt0.
split;[exact(Yj80 O ws item bs pl rows n bo arr tx log buf msg fence first t _ Pt)|split;[|exact Au]].
exact(Yj7e bs tx log msg fence first en u _ Ku(Yj81 bs tx log msg fence first u t _ Kt0)).
+pose proof Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as Cu.
pose proof(YbV 10 f R vs b ls rt ltac:(rewrite<-Cu;exact Look)_ _ _(Cu:code(set_locals ls(dec_clock u))=Yh)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt w y N0 Here At Iu Enter Ev.
exact(Nested p u f args b ls rt N0 Here At Iu Enter(Yj7M _ _ _ _ Ev)).
Qed.
Hypothesis Commit:forall(en:S)key,mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked commit en.
Hypothesis Plain:forall p,commits p=true ->mark p=false.
Hypothesis PlainCall:forall o f args,mark(panLang.Call o f args)=false.
Hypothesis PlainReturn:forall e,mark(panLang.Return e)=false.
Lemma YjCA(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->commits p=true ->marked p s.
Proof.
intros M P K A Shape;pose proof(Plain p Shape)as Un.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0&X) &Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->marked b(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(Yj7q s _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> &Ae&_).
exact(Commit _ key(Yj7t s ls M)(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(Yj7s bs tx log msg fence first s ls key K)Ae). }
intros Calm q t At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[congruence|].
pose proof(Yj7L(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[rewrite PlainCall in Mark;discriminate Mark|].
pose proof(Yj7L(panLang.Call(Some(None,None))_ _)_ _ _ eq_refl Inner)as Prop2.
inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt|- _=>exact(Enters y ls rt E(fun B=>Calm(Prop1(Prop2 B)))q t Rest Mark)end.
- destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&_)];[rewrite PlainReturn in Mark;discriminate Mark|inversion Inner].
Qed.
Lemma marked_tail(s u:S)hp top key q:mapped u ->Pk s ->Key s key ->ProofBatch0139.Qcpm.Yj8O s hp top key u ->w2n hp+56<=w2n Yz ->walk[strlit "addr";strlit "a"]mark allow Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q=true ->marked q u.
Proof.
intros M P K Init Room Walk Calm.
assert(Out:forall t,ProofBatch0139.Qcpm.Yj8O s hp top key t ->Pk t/\keep s t).
{ intros t(H&Names&_);exact(Yj82 O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,Yy t=Yy x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->ProofBatch0139.Qcpm.Yj8O s hp top key x ->ProofBatch0139.Qcpm.Yj8O s hp top key t).
{ intros x t D Dm B Loc(H&Names&A1&A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Mem,?Dm,?B;assumption. }
intros q0 t0;refine(Yj7V[strlit "addr";strlit "a"]mark allow Yj8J commits(YXB(fun _ _=>false)Y1Q)(fun _ _=>false)q u(ProofBatch0139.Qcpm.Yj8O s hp top key)Site(proj1 M)Closed
Same _ _ ltac:(intros;discriminate)_ q Walk u q0 t0(reached_root _ _)Calm Init).
- intros p x t Leaf At(H&Names&A1&A2)Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[Yj8J]in Leaf;apply andb_true_iff in Leaf as(N0&Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(Yfik x t _ _ Run(proj2 Mx))as(Lo&G&Dm&B&Mem).
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yo in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold Ya in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt Yz)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YXB in Eff;cbn[Y1Q]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs&_&Look&_).
pose proof(YbV 10 f Eff vs b ls rt ltac:(rewrite<-(proj1 Mx);exact Look)_ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yh)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Good Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px&Kx).
refine(YjCA x key p Mx Px(YSC bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C Good).
Qed.
Lemma marked_copy(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->YjC7 mark allow p=true ->marked p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[]dst]|][h|]]|];try discriminate Shape;destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[YjC7]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((((F0&X) &Un) &Off) &Walk);apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
intros Calm q0 t0 At0 Mark0.
destruct(Ya2 _ _ _ _ At0)as[(<- &_)|(x&u0&Edge&Tail)];[congruence|].
pose proof(Yj7L(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
enough(Next:forall u,evaluate(panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local m0],s)=(None,u) ->marked p2 u).
{ inversion Edge;subst.
- pose proof(YaU mark allow Closed _ _ _ _(proj1 M)Off Tail);congruence.
- match goal with E:evaluate(_,s)=(None,u0) |- _=>exact(Next u0 E(fun B=>Calm(Prop1 B))q0 t0 Tail Mark0)end. }
- intros u Run;destruct(proj2(Yj8E _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y3b s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(YdVq(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(marked_tail s u hp(Yab hp(n2w 56))key _ _ P K _ _ Walk);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+constructor.
*exact Ptr.
*unfold Yo;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
*exact(Ylx hp(n2w 56)).
*lia.
*apply Other;discriminate.
*apply Other;discriminate.
*subst u;exact Dm.
*subst u;exact B.
*intros y Low;subst u;exact(Mem y(or_introl Low)).
+intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
End Marked.
 
Lemma YjCB mark allow Site p(en:S):forallb(YaG mark allow)(functions guestAst)=true ->mapped en ->
(forall x u,child_run p en x u ->excludes_site mark allow x=true) ->(mark p=true ->Site p en) ->marked mark Site p en.
Proof.
intros Closed M Off Self _ q t At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(x&u&Edge&Tail)];[exact(Self Mark)|].
pose proof(YaU mark allow Closed _ _ _ _(Yfi _ _ _ _(proj1 M)Edge)(Off x u Edge)Tail);congruence.
Qed.
Definition account_site(q:prog 64)(t:S):Prop:=q=get_account \/q=commit ->Pk t/\exists key,Ya t(strlit "addr")key/\Key t key.
Definition YjCC(q:prog 64)(t:S):Prop:=q=clear_storage ->Pk t.
Lemma get_below(en:S)x u:mapped en ->child_run get_account en x u ->excludes_site account_mark YjC6 x=true.
Proof.
intros M Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exact(Yer account_mark YjC6 YXn _ _ _ _ _ _(proj1 M)E eq_refl)end.
- exact(eq_refl:excludes_site account_mark YjC6(match get_account with DecCall _ _ _ _ b=>b|_=>panLang.Skip end)=true).
Qed.
Lemma YjCD(en:S)x u:child_run commit en x u ->excludes_site account_mark YjC6 x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma YjCE(en:S)x u:child_run clear_storage en x u ->excludes_site storage_mark storage_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma get_entry(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked account_mark account_site get_account en.
Proof.
intros M P K A;refine(YjCB account_mark YjC6 account_site get_account en YXn M(fun x u E=>get_below en x u M E)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma YjCF(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked account_mark account_site commit en.
Proof.
intros M P K A;refine(YjCB account_mark YjC6 account_site commit en YXn M(YjCD en)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma storage_entry(en:S):mapped en ->Pk en ->marked storage_mark YjCC clear_storage en.
Proof. intros M P;exact(YjCB storage_mark storage_quiet YjCC clear_storage en storage_closed M(YjCE en)(fun _ _=>P)). Qed.
Lemma YjCG(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked storage_mark YjCC destroy_account en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet YjCC storage_closed en key destroy_account YCZ Yj7o clear_call M P A destroy_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj7o in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(Yj7y O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7u O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold clear_call in Name;rewrite !andb_true_iff in Name;destruct Name as((F0&First) &Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(storage_entry _ Me Pe).
Qed.
Lemma YjCH(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked storage_mark YjCC commit en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet YjCC storage_closed en key commit YCZ Yj7p YjC9 M P A commit_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold Yj7p in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7z O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(Yj7u O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjC9 in Name;rewrite !andb_true_iff in Name;destruct Name as((F0&First) &Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCG _ key Me Pe Ke Ae).
Qed.
Lemma YjCI p:commits p=true ->account_mark p=false/\storage_mark p=false.
Proof. intro H;destruct p;try discriminate H;destruct p1;try discriminate H;destruct o as[[[?|][?|]]|];try discriminate H;destruct p2;try(cbn in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end);split;reflexivity. Qed.
Section Writers.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Section Body.
Variables(en:S)(key:word 64)(p:prog 64).
Hypothesis In0:List.In p[create;clear_account].
Hypothesis Here0:Yzx start caller p en.
Hypothesis P:Pk en.
Hypothesis K:Key en key.
Hypothesis A:Ya en(strlit "addr")key.
Lemma YjCJ:mapped en.
Proof. exact(Yj8L start caller M0 _ _ Here0). Qed.
Lemma YjCK q u f args b ls rt:YjC8 f args=true ->YN q f args ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->Yzx start caller b(set_locals ls(dec_clock u)) /\b=get_account/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\
Key(set_locals ls(dec_clock u))key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Iu Enter;split.
- refine(Yj8K start caller _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- unfold YjC8 in Name;apply andb_true_iff in Name as(F0&Name);apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First&Len).
exact(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)(path_mapped _ _ _ _ YjCJ At)K Iu Enter).
Qed.
Lemma YjCL q u f args b ls rt:storage_only f args=true ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->b=clear_storage/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)).
Proof.
intros Name At Iu Enter;pose proof(path_mapped _ _ _ _ YjCJ At)as Mu;apply bool_decide_spec in Name;subst f.
destruct(Y3b u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
exact(conj eq_refl(conj(Yj7t u ls Mu)(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu)))).
Qed.
Lemma YjCM q u f args b ls rt:Yj8I f args=true ->YN q f args ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Iu Enter;unfold Yj8I in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
- assert(N1:YjC8 f args=true)by(unfold YjC8;rewrite F0;exact Name).
destruct(YjCK q u f args b ls rt N1 Here At Iu Enter)as(Edge& -> &Me&Pe&Ke&Ae).
exact(Yj8N O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Edge Pe Ke Ae).
- destruct(YjCL q u f args b ls rt Name At Iu Enter)as(-> &Me&Pe);exact(Yj7y O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
Qed.
Theorem YjCN:marked account_mark account_site p en.
Proof.
pose proof account_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk account_mark YjC6 account_site YXn en key p _ Yj8I YjC8 YjCJ P A W YjCM _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(YjCK q u f args b ls rt Name Here At Iu Enter)as(_& -> &Me&Pe&Ke&Ae);exact(get_entry _ key Me Pe Ke Ae).
- intros q s C At Is.
exact(marked_copy account_mark YjC6 account_site YXn YjCF(fun q H=>proj1(YjCI q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q(path_mapped _ _ _ _ YjCJ At)(proj1 Is)(Yj7r O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
Theorem YjCO:marked storage_mark YjCC p en.
Proof.
pose proof storage_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk storage_mark storage_quiet YjCC storage_closed en key p _ Yj8I storage_only YjCJ P A W YjCM _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(YjCL q u f args b ls rt Name At Iu Enter)as(-> &Me&Pe);exact(storage_entry _ Me Pe).
- intros q s C At Is.
exact(marked_copy storage_mark storage_quiet YjCC storage_closed YjCH(fun q H=>proj2(YjCI q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q(path_mapped _ _ _ _ YjCJ At)(proj1 Is)(Yj7r O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
End Body.
Variable cut:S.
Hypothesis Entries:Yj8W O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Lemma YjCP q u f args b ls rt:account_writer f args=true ->YN q f args ->reached Yb4 caller q u ->QJ.entry_call u f args b ls rt ->exists key,List.In b[create;clear_account] /\Yzx start caller b(set_locals ls(dec_clock u)) /\
Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Enter;destruct(Entries q u f args b ls rt Name Here At Enter)as(Pu&key&Ku&Au);exists key.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as Mu.
split;[|split;[split|split;[exact(Y9P O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)|split;[exact(Yj7s bs tx log msg fence first u ls key Ku)|exact Au]]]].
- unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
+destruct(Y3b u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 credit_decls)))as(-> &_);left;reflexivity.
+destruct(Y3b u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 credit_decls)))as(-> &_);right;left;reflexivity.
- eapply reached_child;[exact At|].
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(Yn _ _ _ _ _ _ Root(Y6Z _ _ _ _ _ _ _ _ _ _ At Here Enter)).
Qed.
Theorem prefix_accounts q t:reached Yb4 caller q t ->account_mark q=true ->account_site q t.
Proof.
refine(Yj7V[]account_mark YjC6 store_leaf YCZ(fun _ _=>true)account_writer Yb4 caller(fun _=>True)account_site(proj1(path_mapped _ _ _ _ M0 Root))YXn
_ _ _ _ _ Yb4(proj1 prefix_entry_walks)caller q t(reached_root _ _)(Yj7N _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(YjCP q0 u f args b ls rt Name Here At Enter)as(key&I&Edge&Pe&Ke&Ae).
exact(YjCN _ key b I Edge Pe Ke Ae(Yj7M _ _ _ _ Ev)).
Qed.
Theorem YjCQ q t:reached Yb4 caller q t ->storage_mark q=true ->YjCC q t.
Proof.
refine(Yj7V[]storage_mark storage_quiet store_leaf YCZ(fun _ _=>true)account_writer Yb4 caller(fun _=>True)YjCC(proj1(path_mapped _ _ _ _ M0 Root))storage_closed
_ _ _ _ _ Yb4(proj2 prefix_entry_walks)caller q t(reached_root _ _)(Yj7N _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(YjCP q0 u f args b ls rt Name Here At Enter)as(key&I&Edge&Pe&Ke&Ae).
exact(YjCO _ key b I Edge Pe Ke Ae(Yj7M _ _ _ _ Ev)).
Qed.
 
Theorem YjCR:
(forall x,reached Yb4 caller get_account x ->Pk x/\exists key,Ya x(strlit "addr")key/\Key x key) /\
(forall x,reached Yb4 caller commit x ->Pk x/\exists key,Ya x(strlit "addr")key/\Key x key) /\
(forall x,reached Yb4 caller clear_storage x ->Pk x).
Proof.
pose proof(f_equal(fun p=>fst(fst p))mark_bodies:account_mark get_account=true)as M1.
pose proof(f_equal(fun p=>snd(fst p))mark_bodies:account_mark commit=true)as M2.
pose proof(f_equal snd mark_bodies:storage_mark clear_storage=true)as M3.
split;[|split];intros x At.
- exact(prefix_accounts _ x At M1(or_introl eq_refl)).
- exact(prefix_accounts _ x At M2(or_intror eq_refl)).
- exact(YjCQ _ x At M3 eq_refl).
Qed.
End Writers.
Section Closed.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Definition YjCS(x:S):=exists key,Ya x(strlit "addr")key/\
(Qm5.YcL bs key \/YiO x bs tx msg fence first key).
Theorem YjCT:
(forall x,reached Yb4 caller get_account x ->Pk x/\YjCS x) /\
(forall x,reached Yb4 caller commit x ->Pk x/\YjCS x) /\
(forall x,reached Yb4 caller clear_storage x ->Pk x).
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
pose proof(YjC3 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Held Storage P Run)as Entries.
destruct(YjCR start caller M0 Base Root Query cut Entries Run)as(A&B&C).
assert(Form:forall x,(exists key,Ya x(strlit "addr")key/\Key x key) ->YjCS x).
{ intros x(key&E& [K|K]);exists key;split;[exact E|left;exact K|exact E|right;exact K]. }
split;[|split;[|exact C]];intros x At;[destruct(A x At)as(Px&Ex)|destruct(B x At)as(Px&Ex)];exact(conj Px(Form x Ex)).
Qed.
End Closed.
End Entries.
End QcqV.
Module QcqW.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qbj Qax.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qagj Qa7 Qb7 Qbi Qc9 Qaf QEy QeH Qts Qag Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE Qa4 Qkj.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example tail_marks:forallb(YaG Yd4 YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example continuation_after_start:Yfc Yd4 ProofBatch0087.Qts.Y1D ProofBatch0087.Qts.Yfjn Yeu=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_names:forallb(fun k=>forallb(entry_ok k YTe)(functions guestAst)&&keeps_key k YTe Yeo)
[strlit "keccak_st";strlit "keccak_pad"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjCU {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site Yd4 YJx a=true ->Yd4(Seq a b)=false ->Yd4 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Off Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaU _ _ tail_marks _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YjCV {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yeo u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Path;assert(Mark:Yd4 Yeo=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x Yeo u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YjCU Yf3 _ entry u _ C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YjCU Ymr _ a u _ Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YjCU YmX _ b u _ Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
 
Theorem YjCW input ctxt s0 k(caller:S0)bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeu caller ->FLOOKUP(globals caller)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->Yb5 caller Yc9 Yc8 YG/\
FLOOKUP(globals caller)sk_key=Some(ValWord(YE bs)) /\
exists log,FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals caller)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx.
Proof.
intros D start M Base Root Bs Ts Pos;pose proof(proj1 M)as C.
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good continuation_after_start Root)as(q&st&Q&At&Path).
pose proof(Yc4 Yd4 _ _ _ _ C At Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
pose proof(YjCV start st M Base At)as Scr.
destruct(YCy input ctxt s0 k st _ caller bs tx D At Path Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
pose proof scratch_names as N0;cbn[forallb]in N0;rewrite !andb_true_iff in N0;destruct N0 as((N1&N2) & (N3&N4) &_).
split;[|split].
- unfold Yb5 in*;rewrite(proj2(Yal _ _ N1 _ _ _ _ Cs N2 Path)),(proj2(Yal _ _ N3 _ _ _ _ Cs N4 Path));exact Scr.
- destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable Path));exact Key.
- destruct journal_globals_fixed as((JStable&JK) &CStable&CK).
destruct(YAU start st M Base At)as(key&log&stop& (_&_&Cap&_) &_).
exists j;split;[rewrite(proj2(Yal _ _ JK _ _ _ _ Cs JStable Path));exact J|split;[|exact(conj Lo Hi)]].
rewrite(proj2(Yal _ _ CK _ _ _ _ Cs CStable Path));exact Cap.
Qed.
End QcqW.
Module QcqX.
Import QcqR Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qam.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpZ Qcpm Qcpn Qcpo Qcpp Qcpq Qcps Q9T Q8B QcqU QcqV QcqW QeT QpE QiB QaZK Qa7 QeH Qag Qon Qcq QgK Qcd QcmS QcI QcF Qb8 QdC QaR.
Import QcqT.
Section Caller.
Variables bs pl rows n bo arr:word 64.
 
Definition YjCX(ws:word 64)(item:table_instance)(caller:S):=exists O tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Ybv caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Y7 caller bs tx msg fence first O/\
FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\
(forall b len,Ymu ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len) /\
YKP O item bs arr tx msg(Yhu bo rcs j raw rd stb sd rc sc) /\
Yj95 O bs bo tx log msg fence first caller be0 rcs skey fee j/\
YjBZ O bs bo log caller rcs j raw rd stb sd rn rc sn sc/\
YjBo O bs tx log msg fence first caller(Yhu bo rcs j raw rd stb sd rc sc)out del/\
YjBO O bs log bo rcs j caller out del.
Variables(input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis Front:w2n YG<=w2n bs.
Hypothesis En:reached QG.entry_call start Yai en.
Hypothesis Guard:Yga b bo arr pl rows n bs cells en.
Hypothesis Path:reached Yai en Yeu caller.
 
Hypothesis Cache:YdW start caller bs arr.
Hypothesis Return:forall ws item,Yba start ws ->
(exists hp,Yo caller hp/\YbX caller hp ws item) ->Ycf caller ws bs ->YjCX ws item caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
 
 
End Caller.
End QcqX.
Module QcqY.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qn0 QAm Qb9 Qcj Qd6 QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA.
Import QpE Qam QbJ Qbc QcX QbB QbE Qa9 QiN QcqU QcP Qc1 QaeN QSt Qgo Qbw Qao Qsq QaP Qbj Qde Qqo QaH QfE Qco QbL.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Qdx QaG Qac QaL Qax QAt QYb QNI QPt QRb QcGx QYJ QWk QX9 Qeq Qcd Qak Q0n QaN Qkg Qc4 QZH QLv QQS QsU Qf7 QaC Qa0 QcmX QcG Q0y QYt Qbg Q1A Qds Q9T Qfl QQ8 QSm QVg QCm QL6 QagL QagK QfY Qcl Q0d Q0b QbX Qu4 QA0 Q2S.
Import alist.
 
Definition directory_word(tx:word 64)outer(a:word 64):=a=(tx+n2w 32)%w \/exists b len,YZ outer b len/\YB b len a.
Definition directory_store_clear(caller:S)tx outer:=forall a e s,List.In(panLang.Store a e)(invariant_sites YKs Yb4) ->reached Yb4 caller(panLang.Store a e)s ->forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->forall c,directory_word tx outer c ->misses_words c dst(flatten v).
Definition directory_push_header(caller:S)(tx:word 64):=forall s,reached Yb4 caller(Yi guestFn_lst_push)s ->exists l data n cap,FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word n/\Yj s l 16=panSem.Word cap/\
w2n l+24<=w2n tx/\w2n n<=w2n cap/\w2n cap<=w2n Yz.
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy3 bo rcs j).
Local Abbreviation Inv0:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhu:=(Yhu bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKP O item bs arr tx msg Yhu.
Hypothesis Facts:YjBZ O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhu a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhu a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yan s bo 40 l ->YB4 s l P ->reached YsG s q u ->YP3 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yan u bo 40 l/\YB4 u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya2 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YsG in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya2 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YP3 outside_transaction q1=true).
{ unfold YvK in E1;inversion E1;subst;[eapply Yer;[exact Closed|exact(proj1 M:code(dec_clock s)=Yh)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 M:code(dec_clock s)=Yh)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(YvK,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfFI(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YQ _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(Yar _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yny YvK=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(YvK,_)=(Some panSem.Continue,_) |- _=>exact(YfT YvK eq_refl _ _ _ H)end.
Qed.
Lemma YjCY z hp:Inv0 z ->reached Yb4 caller receipt_rows z ->Yo z hp ->
(forall q u,reached YsG z q u ->YP3 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yan u bo 40 raw/\YB4 u raw(loop_words hp)) /\
forall u1 x,evaluate(YsG,z)=(None,u1) ->caller_path YqB stable_push x YAm u1 ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) /\Yan x bo 72 stb/\YB4 x stb(push_words hp).
Proof.
intros Inv At H;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(Yj94 Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
 
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yq;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhu b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yc3 z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhu raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhu rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhu stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhu sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YX8 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YV in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YNc O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
split.
{ intros q u Vis Mark;exact(raw_push_vector z u q raw(loop_words hp)Mz Bz Slot40 Slot1 Live1 Vis Mark). }
intros u1 x Loop Path1.
pose proof(YQ _ _ _ _ Loop Mz)as M1.
assert(Atx:reached Yb4 caller stable_push x).
{ refine(Yn _ _ _ _ _ _ At _);refine(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Loop))_).
exact(cut_path_reaches _ _ _ _ _ Path1). }
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
destruct(YfFJ z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(Yj8q YsG z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfFb u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(Yhrm YqB stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YAm u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(Yj8o YAm u1(w2n hp)(proj1 M1)NoInit YqB rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
 
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(YX8 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi&Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(Yc3 z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yan x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yj in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(Yj8u O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YNc O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:YB4 x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfg,Yj in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
exact(conj Bx(conj Slot72x Live2)).
Qed.
End Vectors.
Definition YjCZ(p:prog 64):=match p with panLang.Store _ _=>true|_=>false end.
Definition YjCa p:=YsV p||before_leaf p.
Definition one_word s:=match s with One=>true|_=>false end.
Definition YjCb(p:prog 64):=match p with|Dec k One(panLang.Load One(Op asm.Add[Var Local l;panLang.Const w]))(Dec c One _ _)=>bool_decide(k=strlit "n") &&bool_decide(c=strlit "cap") &&bool_decide(l=strlit "l") &&bool_decide(w=n2w 8)
|_=>false end.
Definition YjCc b:=if b:bool then YqB else YP3.
Definition YjCd p:=YdVh p&&negb(YP3 p||YqB p).
Definition YjCe f:=bool_decide(f=strlit "lst_push").
Example early_store_checks:forallb(YaG before_leaf late)(functions guestAst)=true/\
walk YXv before_leaf late before_leaf YjCa YXu(fun _ _=>false)Yb4=true/\
excludes_site before_leaf late receipt_rows=true/\
forallb(YaG YsV QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Example direct_store_sites:filter(fun p=>YjCZ p&&negb(before_leaf p))(invariant_sites YKs Yb4)=
[YdVb false;YdL5;YdLJ;YdVb true].
Proof. vm_compute;reflexivity. Qed.
Example copied_length_checks:forallb(YaG YdL7 YxP)(functions guestAst)=true/\
checked_spine YdL7 YxP Yb4=true/\
shape_spine YdL7(strlit "nl")one_word false Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Example push_entry_checks:
(forallb(YqQ YjCb YjCe)(functions guestAst)=true/\
forallb(YaG(YhY YjCb YlH)(fun _=>true))(functions guestAst)=true) /\
excludes_site(YhY YjCb YlH)(fun _=>true)Yb4=true/\
YjCb Yb4=false/\YjCb(Yi guestFn_lst_push)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Definition YjCf:=Eval vm_compute in Qdu.call_closure 5000[](Qdu.callees Yb4).
Definition YjCg f:=existsb(fun g=>bool_decide(g=f))YjCf.
Example push_call_checks:forallb(YaG YjCd YjCg)(functions guestAst)=true/\excludes_site YjCd YjCg Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example push_call_sites:forall b,forallb(fun p=>match YdVf p with Some _=>true|_=>false end)(YeY(YjCc b)Yb4)=true/\
List.Forall(fun p=>YdVf p=YdVg b)(YeY(YjCc b)Yb4).
Proof. destruct b;vm_compute;repeat constructor. Qed.
Lemma YjCh sh:one_word sh=true ->sh=One.
Proof. destruct sh;try discriminate;reflexivity. Qed.
Lemma YjCi(s:S)l(P Q:footprint):(forall a,Q a ->P a) ->YB4 s l P ->YB4 s l Q.
Proof. intros Sub(hp&d&c&k&H&V&A&B&C&E&Sep);exists hp,d,c,k;repeat(split;[assumption|]);intros a I;exact(Sep a(Sub a I)). Qed.
Lemma YjCj c dst w:c<>dst ->misses_words c dst(flatten(ValWord w:panSem.v 64)).
Proof. intro N;split;[exact N|exact I]. Qed.
Section Directory.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Local Abbreviation W:=(Yhu bo rcs j raw rd stb sd rc sc).
Local Abbreviation Inv0:=(YHp O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Words:=(push_words bo rcs j raw rd stb sd rc sc).
Lemma YjCk:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma YjCl:YKP O item bs arr tx msg(Yy3 bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma YjCm:exists z,caller_path YsV receipt_rows z Yb4 caller/\Inv0 z.
Proof.
destruct(Yj9F O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
YjCl(proj1(proj2(proj2 Storage)))cut P Run)as(z&t&Path&Inv&_);exists z;exact(conj Path Inv).
Qed.
Lemma dir_heap hp:Yo caller hp ->w2n hp<=w2n Yz/\w2n first+88<=w2n hp/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first.
Proof.
intro H;destruct P as(_& (hq&old&fresh&warm&Hq&_&Lim&_&A&B&C&D&_) &_).
pose proof(Yc3 caller hp hq H Hq)as E;subst hq;auto.
Qed.
 
Lemma YjCn hp outer src:Yo caller hp ->Yia caller tx hp outer src ->forall c,directory_word tx outer c ->Words hp c.
Proof.
intros H(_& (_&Slot) &Row&_)c I;destruct(dir_heap hp H)as(Lim&Hi&A&B&C).
destruct Storage as(_&Free&_).
destruct I as[->|(b&len&Seg&Con)].
- assert(E:w2n(tx+n2w 32)%w=w2n tx+32)by(apply Yq;pose proof(w2n_lt fence);lia).
split;[lia|intros b len I;destruct(Free b len I)as(_&_&Off&_);lia].
- pose proof(YiS caller hp outer b len Row Seg)as Below;destruct Con as(C1&C2);split;[lia|].
intros b0 len0 I;destruct(Free b0 len0 I)as((B0&L0&Own&D1&D2) &_).
destruct P as(_& (hq&old&fresh&warm&Hq&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Group&_) &_) &_).
pose proof(Yc3 caller hp hq H Hq)as E;subst hq.
assert(Fourth:exists f,List.In f fresh/\YaR caller tx(Build_record_table 32 20 24 8)f).
{ unfold tx_rows in Fresh;inversion Fresh as[|? f1 ? r1 _ T1];subst;inversion T1 as[|? f2 ? r2 _ T2];subst;inversion T2 as[|? f3 ? r3 _ T3];subst;inversion T3 as[|? f4 ? r4 E4 _];subst;exists f4;split;[cbn;tauto|exact E4]. }
destruct Fourth as(f&Nf& (_&Cell) &_&_).
change(Yj caller tx 32=panSem.Word(Yx f))in Cell.
rewrite Slot in Cell;injection Cell as Same.
destruct(Group f)as(Ready&Apart);[apply List.in_or_app;left;apply List.in_or_app;right;exact Nf|].
pose proof(Ya8 caller hp hp outer f(proj1 Row)Ready Same)as Eq;subst f.
pose proof(Apart B0 L0 b len Own Seg)as Gap;unfold YV in Gap;lia.
Qed.
 
Theorem YjCo hp:Yo caller hp ->forall flag tail u l,reached Yb4 caller(DecCall(YIh flag)One(strlit "lst_push")(Y0h flag)tail)u ->eval u(Ya9(strlit "bo")(YQ8 flag))=Some(ValWord l) ->l=(if flag then stb else raw) /\YB4 u l(Words hp).
Proof.
intros H flag tail u l At Operand;pose proof YjCk as Mc;destruct YjCm as(z&Path&Inv).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Atz;pose proof(path_mapped _ _ _ _ Mc Atz)as Mz.
destruct(dir_heap hp H)as(Lim&_).
destruct(Yph YsV Yb4 caller z receipt_rows(w2n hp)(proj2(proj2(proj2 early_store_checks)))(proj1 Mc)receipt_heap_track(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Atz eq_refl)as(hz&Hz&Grow&_).
destruct Storage as(_&Free&Facts&Rows&_).
destruct(YjCY O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Facts)rcs j raw rd stb sd rn rc sn sc Free Rows z hz Inv Atz Hz)as(Vraw&Vstb).
set(q:=DecCall(YIh flag)One(strlit "lst_push")(Y0h flag)tail)in*.
destruct stable_loop_routes as(Owner&_&Marked&_&Safe&_).
assert(Origin:forall mark,forallb(YaG mark outside_transaction)(functions guestAst)=true ->enclosing_on_spine YsV mark outside_transaction Yb4=Some(Seq YsG YAm) ->mark q=true ->reached(Seq YsG YAm)z q u).
{ intros mark Closed Which Hit;destruct(Y3a YsV mark outside_transaction Closed _ _ Which caller u _(proj1 Mc)At Hit)as(s&Prefix&Within).
destruct(YjBW _ _ _ _ _ _ _ Path Prefix)as(_& <-);exact Within. }
assert(Got:forall x,FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) ->Yan u bo(YQ8 flag)x ->l=x).
{ intros x Bu(Dom&Cell).
pose proof(YLf u _ _ _(YdC u _ _ _ Bu)Dom Cell)as E.
change(eval u(Ya9(strlit "bo")(YQ8 flag))=Some(ValWord x))in E;rewrite E in Operand;injection Operand as<-;reflexivity. }
destruct flag.
- pose proof(proj1 ProofBatch0082.QX9.exclude_stable_push)as Closed.
pose proof(Origin YqB Closed Owner eq_refl)as Within.
destruct(Ya2 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 Mz)Edge)Safe Next)as Off;discriminate Off.
+match goal with X:evaluate(YsG,_)=(None,_)|-_=>rename X into Loop end.
pose proof(YQ _ _ _ _ Loop Mz)as Mv.
destruct(Y3a YqB YqB outside_transaction Closed _ _ Marked
_ _ _(proj1 Mv)Next eq_refl)as(entry&Keep&Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(Yhro _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
destruct(Vstb _ _ Loop Keep)as(Bu&Slot&Vec);pose proof(Got stb Bu Slot);subst l.
split;[reflexivity|refine(YjCi _ _ _ _ _ Vec)];intros a(Hi&Off);split;[lia|exact Off].
- destruct raw_loop_receipt_path as(RawOwner&No);pose proof(proj1 raw_push_closed)as Closed.
pose proof(Origin YP3 Closed RawOwner eq_refl)as Within.
destruct(Ya2 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+destruct(Vraw _ _ Next eq_refl)as(Bu&Slot&Vec);pose proof(Got raw Bu Slot);subst l.
split;[reflexivity|refine(YjCi _ _ _ _ _ Vec)];intros a(Hi&Off);split;[lia|left;exact Off].
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off.
Qed.
Definition YjCp(Q:footprint):heap_assertion:=Build_heap_assertion Q(fun _=>True)(fun _ _ _ _=>I).
Lemma push_slots hp:Yo caller hp ->YdVi caller(YjCp(Words hp)).
Proof.
intros H flag tail u l At Operand;destruct(YjCo hp H flag tail u l At Operand)as(_&Vec).
exact(Yhrt u l _(path_mapped _ _ _ _ YjCk At)Vec).
Qed.
 
Lemma YjCq a e s dst v:reached Yb4 caller(panLang.Store a e)s ->before_leaf(panLang.Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->(exists w,v=ValWord w) /\Yy3 bo rcs j dst 8.
Proof.
intros At Leaf Ea Ev;pose proof YjCk as Mc.
pose proof(proj1(proj2(proj2 Storage)))as Facts;pose proof Facts as(Bo&_&_&Ix& (Rc&Rs) &_).
set(Site:=fun(q:prog 64)(u:S)=>forall a e dst v,q=panLang.Store a e ->eval u a=Some(ValWord dst) ->eval u e=Some v ->
(exists w,v=ValWord w) /\Yy3 bo rcs j dst 8).
enough(Good:Site(panLang.Store a e)s)by exact(Good a e dst v eq_refl Ea Ev).
destruct early_store_checks as(Closed&Walk&Rows&_).
refine(Yj7V YXv before_leaf late before_leaf YjCa YXu(fun _ _=>false)Yb4 caller Inv0 Site(proj1 Mc)Closed(Yj98 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(Yj9A O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j YjCl Facts)
(Yj9C O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j YjCl Facts)_ _ Yb4 Walk caller(panLang.Store a e)s(reached_root _ _)(Yj7N _ _ _ Run)
(Yj9E O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)At Leaf).
{ intros p u0 f args b ls rt v0 z Bad;discriminate Bad. }
clear a e s dst v At Leaf Ea Ev;intros p s Cut At _ Inv q u In0 Mark;unfold YjCa in Cut;apply orb_true_iff in Cut as[Cut|Leaf].
{ pose proof(Yj92 caller s p(proj1 Mc)At Cut)as ->;exfalso.
pose proof(YaU _ _ Closed _ _ _ _(YP _ _(proj1 Mc)_ _ At)Rows In0);congruence. }
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
assert(Here:q=panLang.Store a e/\u=s).
{ destruct(Ya2 _ _ _ _ In0)as[(E&F)|(x&w&Edge&_)];[auto|inversion Edge]. }
destruct Here as(-> & ->);intros a0 e0 dst v[= <- <-]Ea Ev;clear Mark In0.
destruct Inv as(C&L).
pose proof(eq_trans(proj2(Yj97 start caller M0 Root _ s At)_ ltac:(left;reflexivity))Bo)as Bu.
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold Yj90 in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1&G2);apply bool_decide_spec in G1;subst.
unfold Yj8z in G2;apply existsb_exists in G2 as(c&Ic&G2);apply bool_decide_spec in G2;subst.
split;[exact(op_word s _ _ v Ev)|split;[reflexivity|left;exists c;split;[exact Ic|]]].
pose proof(eq_trans(eq_sym Ea)(YdC s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(YhrP caller s a e(proj1 Mc)At Leaf)as(h& -> & ->).
assert(Member:List.In(YP5 h,YVv h)YdVV)by(destruct h;unfold YVv;cbn[YdVV List.In];auto).
split;[exact(YdVX caller s _ _ v(proj1 Mc)At Member Ev)|split;[reflexivity|right;exists h]].
assert(Is:Ya s(strlit "index")(n2w j))by(unfold Ya;rewrite L by(cbn;tauto);exact Ix).
destruct(YhrO h s j dst Is Ea)as(bo' &rcs' &Bo' &Cell& ->).
rewrite Bu in Bo';injection Bo' as<-.
unfold Yj in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as<-;reflexivity.
Qed.
 
Lemma YjCr s v:reached Yb4 caller YdL5 s ->eval s(Var Local(strlit "nl"))=Some v ->exists w,v=ValWord w.
Proof.
intros At Ev;pose proof(proj1 YjCk)as C.
destruct(YdLA _ _ _ _ _(proj1 stable_store_origins)C At eq_refl)as(p&x&Parent&Edge&Seen).
destruct copied_length_checks as(Closed&Check&Shape).
pose proof(YUs _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdVI _ _ _ _ _ _ _ _ YjCh Way false Shape ltac:(discriminate))as(r&Var&Sh).
destruct p;try discriminate Seen;cbn[YdL7]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;[|discriminate R].
destruct(Yfh r Sh)as(w& ->);cbn[eval]in Ev;rewrite Var in Ev;injection Ev as<-;eauto.
Qed.
 
Lemma YjCs hp s dst:Yo caller hp ->reached Yb4 caller YdL5 s ->eval s(increment(strlit "stable_logs")(n2w 8))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim&Hi&A&B&C).
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
destruct(YdLC caller s(n2w(w2n hp-96))YjCk(ex_intro _ hp(conj H(conj Room Lim)))At)as(top&Top&Lo&Cap).
rewrite(Ybe _ _ _(n2w 8)Top)in Ea;injection Ea as<-.
rewrite Yq;[lia|change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma YjCt hp s dst:Yo caller hp ->reached Yb4 caller YdLJ s ->eval s(YdLI(strlit "stable_lp"))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim&Hi&A&B&C);pose proof YjCk as M.
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
pose proof(ex_intro _ hp(conj H(conj Room Lim)):YjJ(Yky(w2n(n2w(w2n hp-96):word 64)+96))caller)as Floor.
enough(Cur:exists data,YdLN s data/\w2n hp<=w2n data).
{ destruct Cur as(data& (i&Ptr&Ix&Bound) &Le);rewrite(YdLO s _ data i Ptr Ix)in Ea;injection Ea as<-.
rewrite Yq by exact Bound;lia. }
destruct stable_element_paths as(Closed&Rt&Bad&Shapes&Ex).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Rt Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdVL _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdVL p=YdVM)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdVN _ Eq)as(rest& -> &Off).
destruct(Ya2 _ _ _ _ Path)as[(E0&_)|(q&y&E0&Next)];[discriminate E0|];inversion E0;subst.
match goal with V:eval x YdLG=Some ?val|- _=>destruct(YdLH caller x _ _ val M Floor Seen V)as(data& -> &Older&Top)end.
destruct(Ya2 _ _ _ _ Next)as[(E1&_)|(q&z&E1&R0)];[discriminate E1|];inversion E1;subst.
{ pose proof(YaU _ _ Ex YdVK(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YP _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
lazymatch goal with Zero:evaluate(YdVK,_)=(None,?z) |- _=>destruct(YcY _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya2 _ _ _ _ R0)as[(E2&_)|(q&w&E2&R1)];[discriminate E2|];inversion E2;subst.
- exists data;split;[|lia].
lazymatch type of R1 with reached YdLM ?st _ _=>apply(YdLS st s data YdLJ)end;[exact(path_mapped _ _ _ _ M Seen)| |exact R1].
exists 0;split;[apply Yat;[discriminate|apply YaS]|split;[apply YaS|pose proof(w2n_lt data);lia]].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaU _ _ Ex tail st YdLJ s
ltac:(eapply Yfi;[|exact E2];exact(YP _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
 
Theorem YjCu hp outer src:Yo caller hp ->Yia caller tx hp outer src ->directory_store_clear caller tx outer.
Proof.
intros H Dir a e s Site At dst v Ea Ev c Word;pose proof YjCk as Mc.
destruct(YjCn hp outer src H Dir c Word)as(Hi&Off).
enough(Good:(exists w,v=ValWord w) /\c<>dst)by(destruct Good as((w& ->) &Ne);exact(YjCj c dst w Ne)).
assert(Above:w2n hp<=w2n dst ->c<>dst)by(intros Le ->;lia).
destruct(before_leaf(panLang.Store a e))eqn:Leaf.
{ destruct(YjCq a e s dst v At Leaf Ea Ev)as(Val&Reg);split;[exact Val|intros ->].
pose proof(Off dst 8(or_introl Reg));lia. }
assert(In0:List.In(panLang.Store a e)(filter(fun p=>YjCZ p&&negb(before_leaf p))(invariant_sites YKs Yb4)))by(apply filter_In;split;[exact Site|rewrite Leaf;reflexivity]).
rewrite direct_store_sites in In0.
assert(Push:forall b,YdVb b=panLang.Store a e ->(exists w,v=ValWord w) /\c<>dst).
{ intros b Eq;pose proof At as At0;rewrite<-Eq in At0;unfold YdVb in Eq;injection Eq as<- <-;split.
- refine(YdVX caller s _ _ v(proj1 Mc)At _ Ev);destruct b;cbn;tauto.
- exact(YdVm b caller s _ dst(proj1 Mc)(push_slots hp H)At0 Ea c(conj Hi Off)). }
destruct In0 as[E|[E|[E|[E|[]]]]];[exact(Push false E)| | |exact(Push true E)].
- unfold YdL5 in E;injection E as<- <-;split;[exact(YjCr s v At Ev)|apply Above;exact(YjCs hp s dst H At Ea)].
- unfold YdLJ in E;injection E as<- <-;split;[exact(Yg4 _ _ _ Ev)|apply Above;exact(YjCt hp s dst H At Ea)].
Qed.
 
Hypothesis RawLow:w2n raw+24<=w2n tx.
Hypothesis StableLow:w2n stb+24<=w2n tx.
Theorem YjCv hp:Yo caller hp ->directory_push_header caller tx.
Proof.
intros H s At;pose proof(proj1 YjCk)as C.
destruct push_entry_checks as((Dc&Oc) &Rt&Rm&Bm).
destruct(Yf2 YjCb YlH YjCe Dc Oc Yb4 caller s _ C Rt Rm At Bm)as(p&u&Seen&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YjCe in Name;apply bool_decide_spec in Name;subst f.
pose proof(YP _ _ C _ _ Seen)as Cu.
assert(Push:YdVh p=true)by(destruct p;cbn[Qao.YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct push_call_checks as(Closed&Safe).
pose proof(YaU _ _ Closed _ _ _ _ C Safe Seen)as Only;unfold YjCd in Only;rewrite Push in Only.
assert(Which:exists b,YjCc b p=true).
{ destruct(YP3 p)eqn:R;[exists false;exact R|destruct(YqB p)eqn:T;[exists true;exact T|discriminate Only]]. }
destruct Which as(b&Mark);destruct(push_call_sites b)as(_&Sites);rewrite List.Forall_forall in Sites.
destruct(YdVk b p(Sites p(Yc4 _ _ _ _ _ C Seen Mark)))as(tail& ->).
cbn[Qao.YN]in Here;destruct Here as(_& <-).
destruct(YdVj b u _ _ _ Cu Enter)as(l&Operand&_& ->).
destruct(YjCo hp H b tail u l Seen Operand)as(Which& (top&data&cnt&cap&Top& (V1&V2&V3) &Pos&Size&Hd& (End&Lim) &_)).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt top);lia).
exists l,data,(n2w cnt),(n2w cap);split;[reflexivity|split;[reflexivity|]].
split;[exact V1|split;[exact V2|split;[exact V3|split;[destruct b;subst l;assumption|]]]].
rewrite !w2n_n2w,!N.mod_small by lia;lia.
Qed.
End Directory.
 
Import QcqX.
Section Caller.
Variables bs pl rows n bo arr:word 64.
Variables(input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis Front:w2n YG<=w2n bs.
Hypothesis En:reached QG.entry_call start Yai en.
Hypothesis Guard:Yga b bo arr pl rows n bs cells en.
Hypothesis Path:reached Yai en Yeu caller.
Hypothesis Cache:YdW start caller bs arr.
Hypothesis Return:forall ws item,Yba start ws ->
(exists hp,Yo caller hp/\YbX caller hp ws item) ->Ycf caller ws bs ->YjCX bs pl rows n bo arr ws item caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
End Caller.
End QcqY.
Module Q1w.
Import Qxq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaA QlS QcI Qn7 Qb4L Qb6 Qqz Qbak Qar QY QdY Qag QQ Qfm Qpf Qid QN Qaq Qas Qne Qae Qca2 QbpM Qu4 QsT Qd6 QsD QmY QJ Qac Qcu Qdz QfM QaI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qkm QuM QaR QwU ReceiptHistoryRelocationStep QNT Qc4w Qcp Ql7 Qfh QaD Qaz.
Local Lemma count_row_grow {F}(s:state 64 F)hp hq r:Ybd s hp r ->w2n hp<=w2n hq ->Ybd s hq r.
Proof.
intros(Base&Width&Wide&Rep)Le.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YlA s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
 
Definition YjCw {F} low(s t:state 64 F)bs tx msg fence first:=forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\
forall b len,X b len ->low<=w2n b ->forall a,YB b len a ->memory t a=memory s a.
Definition YZI {F}(s t:state 64 F)tx:=forall h top outer src,Yo s h ->Yo t top ->Yia s tx h outer src ->Yia t tx top outer src.
 
Definition YjCx {F} low(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
forall h outer src,Yo s h ->Yia s tx h outer src ->YhN s h src(Ydp src) ->
(forall r,List.In r src ->Yau r=32 ->low<=w2n(Yx r)) ->Y7 s bs tx msg fence first(fun b len=>base b len \/Ydp src b len) ->Y7 t bs tx msg fence first(fun b len=>base b len \/Ydp src b len) /\
Yb9(Ydp src)s t.
Theorem YjCy {F}(s t:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:Ys9 low s s bs pl rows n bo arr tx log buf msg fence first ->YZI s t tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall h h',Yo s h ->Yo t h' ->w2n h<=w2n h') ->
(forall w q,YaC t w q ->YaC s w q) ->YjCx low s t bs pl rows n bo arr tx log buf msg fence first ->Ys9 low t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&Cache&Floor&Pair&Layout&Sep)Dirs D B Grow Live Move.
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(R:Y7 s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(YhVz s s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm src h0
_ base R Layout eq_refl eq_refl eq_refl(fun r I W=>proj2(Sep r I W))Rows Ptr)as Ext.
destruct(Move h0 outer src Ptr Dir Rows(fun r I W=>proj1(Sep r I W))Ext)as((top&os&fs&ws&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds) &Keep).
pose proof(Grow h0 top Ptr H)as Le.
assert(Next:YhN t h0 src(Ydp src)).
{ refine(YgJJ s t h0 src _ Rows D B _).
intros b len a(r&I&Width&Part)Word.
exact(Keep b len a(ex_intro _ r(conj I(conj Width Part)))Word). }
exists top,outer,src,top,os,fs,ws.
split;[exact H|split].
- exact(Dirs h0 top outer src Ptr H Dir).
- split.
+intros r I Width;destruct(Next r I Width)as(Rd&Reg);exact(conj(count_row_grow t h0 top r Rd Le)Reg).
+split;[intros w q Q;exact(Cache w q(Live w q Q))|split;[exact Floor|split;[exact Pair|split]]].
*do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(or_introl S)))].
intros r I;destruct(proj1 Gr r I)as(Rd&Away);split;[exact Rd|].
intros b len c k S Reg;exact(Away b len c k(or_introl S)Reg).
*intros r I Width;destruct(Sep r I Width)as(Lo&Apart);split;[exact Lo|].
intros b len c k[Owner|(m&J&Piece)]Part.
-- exact(Apart b len c k(or_introl Owner)Part).
-- pose proof(proj2(proj1 Gr m J)c k b len(or_intror(ex_intro _ r(conj I(conj Width Part))))Piece)as E.
unfold YV in*;lia.
Qed.
Lemma YjCz {F}(s t:state 64 F)tx:Ykd s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
(forall h h',Yo s h ->Yo t h' ->w2n h<=w2n h') ->YZI s t tx.
Proof.
intros Snap Ts Grow h top outer src H T D.
destruct(YMf s t tx h outer src D Snap Ts)as(Nm&Slot& (Ready&Shape) &Terms).
exact(conj Nm(conj Slot(conj(conj(count_row_grow t h top outer Ready(Grow h top H T))Shape)Terms))).
Qed.
Lemma YjD0 {F}(s t:state 64 F)low bs tx msg fence first log:w2n log+YJ<=low ->w2n(YE bs)+64<=low ->history_relocation_step log s t bs tx msg fence first ->YjCw low s t bs tx msg fence first.
Proof.
intros Log Key Move X R;destruct(Move X R)as(Post&Keep);split;[exact Post|].
intros b len Owner Lo;exact(Keep b len Owner ltac:(split;lia)).
Qed.
End Q1w.
Module QcqZ.
Import Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w.
Section Reserve.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variable Y:word 64->N->Prop.
Hypothesis Incl:forall b len,O b len ->Y b len.
Lemma YjD1 W a:steady O bs log W a ->steady Y bs log W a.
Proof.
intros((b&len&R&Rest) &Out);split;[exists b,len;exact(conj(Incl b len R)Rest)|exact Out].
Qed.
Lemma YjD2 W c a:YjBm O bs log c W a ->YjBm Y bs log c W a.
Proof. intros[A|A];[left;exact(YjD1 W a A)|right;exact A]. Qed.
Lemma YjD3 c off l data count cap:YjBY O bs bo log c rcs j raw rd stb sd rc sc off l data count cap ->YjBY Y bs bo log c rcs j raw rd stb sd rc sc off l data count cap.
Proof.
intros(H&A&V&L&B&E&F).
exact(conj H(conj(YjD1 _ _ A)(conj V(conj L(conj B(conj E(fun o I=>YjD1 _ _(F o I)))))))).
Qed.
Lemma YjD4 c:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c ->YRl Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c.
Proof.
intros(Scr&Free& (Bo&Be&Sender&Index& (R&Sr) &F&Sf&K) &
(R1&R2&Sep) & (Out&Read&So&Nonzero) &Last).
split;[exact Scr|split].
- intros b len A;destruct(Free b len A)as((B&L&I&Fit) &Apart).
split;[exists B,L;exact(conj(Incl B L I)Fit)|exact Apart].
- split.
+exact(conj Bo(conj Be(conj Sender(conj Index(conj(conj R(YjD1 _ _ Sr))(conj F(conj(YjD1 _ _ Sf)K))))))).
+split.
*exact(conj(YjD3 _ _ _ _ _ _ R1)(conj(YjD3 _ _ _ _ _ _ R2)Sep)).
*split;[|intro Nz;destruct(Last Nz)as(ls&hp&S0&A0&B0&H0&Fit&Data&Low&Gap&Room&Cells);exists ls,hp;exact(conj S0(conj A0(conj B0(conj H0(conj Fit(conj Data(conj Low(conj Gap(conj Room(fun a I=>YjD2(Yy3 bo rcs j)c a(Cells a I)))))))))))].
split;[exact Out|split;[exact Read|split;[exact(YjD1 _ _ So)|]]].
intro NZ;destruct(Nonzero NZ)as(count&stride&keys&ord& (C&A) & (D&B) & (E&G) & (H&I) &M&Each).
exists count,stride,keys,ord.
split;[exact(conj C(YjD2 _ _ _ A))|split;[exact(conj D(YjD2 _ _ _ B))|]].
split;[exact(conj E(YjD2 _ _ _ G))|split;[exact(conj H(YjD2 _ _ _ I))|split;[exact M|]]].
intros i Lt;destruct(Each i Lt)as(leaf&N&L&Key).
exists leaf;exact(conj N(conj(YjD2 _ _ _ L)Key)).
Qed.
End Reserve.
Import QNT Qac QlS.
Section Prefix.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhu bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis World:Yba start ws.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
 
Lemma count_extra(X:word 64->N->Prop):Y7 caller bs tx msg fence first X ->You X ws item bs pl rows n bo arr tx log buf msg fence first u/\
forall a,steady X bs log W a ->memory u a=memory caller a.
Proof.
intros R.
set(Y:=fun b len=>O b len \/X b len).
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:Y7 caller bs tx msg fence first Y).
{ refine(YdY caller bs tx msg fence first _ Y _(YM6 caller bs tx msg fence first O O X _ R)).
- intros b len[A|A];[now left|right;now right].
- exact(YdY caller bs tx msg fence first O _(fun b len A=>or_ind(fun H=>H)(fun H=>H)A)(proj1(proj2 P))). }
assert(L:Yrm Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(YjD4 O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
pose proof(YjC4 Y ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World L St(conj(proj1 P)(conj J(proj2(proj2 P))))Run Time)as C.
destruct(Yj8s Y ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u(f_equal(@Yy HostMemory.HostMemory) (eq_sym Frame))
(f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame))
(f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame))C)as((Ix&Ry&Rest) &_&Keep).
split.
- exact(conj Ix(conj(YdY u bs tx msg fence first Y X(fun b len H=>or_intror H)Ry)Rest)).
- intros a A;exact(Keep a(YjD1 X bs log Y(fun b len H=>or_intror H)W a A)).
Qed.
Lemma YjD5 w q:YaC u w q ->YaC caller w q.
Proof.
destruct(count_extra O(proj1(proj2 P)))as((_&_&_&C&_) &_).
intro Live;destruct(QfM.live_cache_unique u ws item w q C Live)as(-> & ->).
exact(proj1(proj2(proj2(proj2 P)))).
Qed.
 
Hypothesis Older:forall b len,W b len ->w2n b+len<=w2n tx.
Lemma YjD6(X:word 64->N->Prop):Y7 caller bs tx msg fence first X ->Y7 u bs tx msg fence first X/\
forall b len,X b len ->w2n tx<=w2n b ->forall a,YB b len a ->memory u a=memory caller a.
Proof.
intros R;destruct(count_extra X R)as((_&Next&_) &Keep).
split;[exact Next|].
intros b len Owner Lo a Word.
destruct Layout as((_&KeyEnd) &_&_&LogEnd&_).
apply Keep;split.
- exists b,len;exact(conj Owner(conj(N.le_trans _ _ _ LogEnd Lo)(conj(N.le_trans _ _ _ KeyEnd Lo)Word))).
- intros c width S;right;exact(N.le_trans _ _ _(Older c width S)(N.le_trans _ _ _ Lo(proj1 Word))).
Qed.
Theorem YjD7(packet:word 64):w2n msg+176<=w2n packet ->YjCx(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Fit h outer src Ptr Dir Rows Lo R.
destruct(YjD6 _ R)as(Next&Keep).
split;[exact Next|].
intros b len a Part Word.
refine(Keep b len(or_intror Part)_ a Word).
destruct Part as(r&InR&Width&Piece).
pose proof(Yt4 caller h r b len(proj1(Rows r InR Width))Piece).
pose proof(Lo r InR Width).
destruct R as(hp&old&fresh&warm&_&_&_&_&Tx&Fence&_).
lia.
Qed.
End Prefix.
End QcqZ.
Module Q82.
Import QcqY Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg.
Import QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w.
Import QcqZ Qfm QdC Qea QlS.
Definition payment_packet(start caller:S)bs pl rows n bo arr tx log buf msg fence first:=exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Yba start ws/\
Yrm O ws item bs pl rows n bo arr tx log buf fence first/\
YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller/\
You O ws item bs pl rows n bo arr tx log buf msg fence first caller/\
Yto bs tx msg item/\
forall b len,Yhu bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Section Receipt.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Theorem YjD8 bs pl rows n bo arr tx log buf msg fence first(packet:word 64):payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->QcqY.directory_push_header caller tx/\
(forall hp outer src,Yo caller hp ->Yia caller tx hp outer src ->QcqY.directory_store_clear caller tx outer) /\
Yb1 caller tx/\
Ykw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ybv u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC u w q ->YaC caller w q) /\
YjCx(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out&del&World&Layout&Storage&P&Gaps&Older)Fit.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame O(proj1(proj2 P)))as((Ix&Ry&_&Live&Placed) &_).
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof P as(_& (hp&_&_&_&H&_) &_).
split.
{ exact(YjCv O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Storage P Run(Older raw 24 ltac:(right;left;left;split;reflexivity))
(Older stb 24 ltac:(right;right;left;split;reflexivity))hp H). }
split.
{ exact(YjCu O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Storage P Run). }
split;[exact(proj1(proj2(proj2(proj1 P))))|split].
- exists ws,item;split;[exact Gaps|split;[exact Placed|split;[exact Live|]]].
destruct Layout as(_&_&_&_&_&_&_&Incl).
exact(YdY u bs tx msg fence first O _ Incl Ry).
- split;[exact Ix|split].
+exact(YjD5 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame).
+exact(YjD7 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame Older packet Fit).
Qed.
End Receipt.
End Q82.
Module Qcqa.
 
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
Import QEG Qsq Qxn Qac Qah QaR Qaq Qbo QbXV QaD Qaz QdX QuA.
Open Scope N_scope.
 
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\
forall b len,owns b len ->True ->forall p,(YB b len p/\w2n p+8<=w2n bs) ->memory y p=memory x p.
Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YSB x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yl y=Yl x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.
Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YMv s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.
Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YGa s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End Qcqa.
Module Qcqb.
 
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QCu Qb6 QY QT QFQ QU Qsq QaD QgU QQ QgH QQ2 QSw Qab Qbs QJ QeI Qb9 QiI Qb2y Qi5 Q0V QaI QJ1 QTW Qaq Qas QaQ Qae Qea QlH QaW Qcp Qad.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Import QdX QuA Qcqa.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YJ).
{ left;unfold base;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
split.
- apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YVB s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I _ p[W Below].
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Yc3 s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YB in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Import QdX QuA Qcqa.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf5f z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
+destruct(Yf5e false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
Qed.
End Qcqb.
Module Qcqc.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QZk QCu Qb6 QY QT QSL QaD QgU QQ QgH QQ2 Qab Qbs QJ QeI Qb9 QiI Qb89 Qb00 QaI QTW Qas QaQ Qae Qea QlH QaW Qcp.
Import ReceiptHistoryRelocationStep Q3a.
Import QdX QuA Qcqa Qcqb.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem history_relocation_jdel {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yecx clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yxo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf2G z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row(Yx row)value O(fun b len I=>or_introl I)Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yj z tx 32=Word(Yx r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya8 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I) (proj1 W)).
Qed.
End Qcqc.
Module Qcqd.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgJ Qbe QbXV QbXX Qty QY QT QbLe QbLh Qb09 QU Qax QdI Qair QQ Qa6 Qdu Qfb Qab QdT QHS Qaf Qao QacO QJ QbLf QeI Qah Qb9 QaI QTW QN Qaq Qas Qaz Qbv QaQ QuY Qae Qa3 Qea Qam QlH QaW QCI Qcp QCu Qb6 QiI QbHO QSw QgH.
Import ReceiptHistoryRelocationStep.
Import QdX QuA Qcqa.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->Yf9 s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YGa en s t tx msg Cov(YMv s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YMv en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzR s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhK s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBi s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yx row) ->Ybd z hp row ->YaP z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->YaP z hp row/\
YJX(Yx row)(array_order(table_arrays_at row))
(YcX(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yx row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdcW z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YGa en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5f z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I) (proj1 W)). }
exact(YgRL z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret
Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuV z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YGa en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X Tables RX)as Group.
pose proof(YfgT z t bs tx msg fence first O Group(or_introl Buffer)
(proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0(W&Below);apply Words;left;pose proof(proj1 Order);lia. }
apply(Y5e z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgRP z t bs pl rows n bo arr tx log builder msg fence first hp(YE bs)64
Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End Qcqd.
Module Qcqe.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbXY QbYd QbXV QY QT QbLh QaD QQ Qa6 QHS QeI Qac Qah QaI Qaz QbLm Qbv QaQ Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep QccF QccG.
Import QdX QuA Qcqa Qcqc Qcqd.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Theorem history_covered_destroy_storage {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfur en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YTK en caller(YIr)(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yy F)Entry)
(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgUS en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End Qcqe.
Module Qcqf.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Import QdX QuA Qcqa Qcqb Qcqe.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem history_covered_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgUa en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End Qcqf.
Module Qcqg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QaR Qhe QZk Qb6 Qbeb QXe QY QT QFQ QFt QU QaD QaH QQ QgH QQ2 Qab Qbs QJ QeI Qgl Qac Qah Qb9 QiI Qi5 Q0V QaI QTW QbLd Qaq Qas QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import QmR QbkB QbkD QbkE QbkC.
Theorem YjD9 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->YiO s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first/\
Qcqa.history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgUT s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YguF z bs tx msg fence first ca account_row stop row(Yqv s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(SetFrame:forall X,Y7 z bs tx msg fence first X ->Y7 last bs tx msg fence first X/\
forall b len a,X b len ->YB b len a ->memory last a=memory z a).
{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros b len a I W;exact(Keep b len a(or_intror I)W). }
split.
- refine(ReceiptHistoryRelocationStep.history_relocation_trans log s z t bs tx msg fence first _(ReceiptHistoryRelocationStep.history_relocation_trans log z last t bs tx msg fence first _(ReceiptHistoryRelocationStep.history_relocation_frame log last t _ _ _ _ _ End))).
+refine(Q3a.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*intros addr Low Away;exact(Write addr(or_introl Low)Away).
+intros X RX;destruct(SetFrame X RX)as(Post&Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I W).
- refine(Qcqa.history_relocation_trans log s z t bs tx msg fence first _(Qcqa.history_relocation_trans log z last t bs tx msg fence first _(Qcqa.history_relocation_frame log last t _ _ _ _ _ End))).
+refine(Qcqb.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*intros addr Low Away;exact(Write addr(or_introl Low)Away).
+intros X RX;destruct(SetFrame X RX)as(Post&Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I(proj1 W)).
Qed.
End Qcqg.
Module Qcqh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Import QmR QbkF Qcqg.
Definition YjDA {F} log(s t:state 64 F)bs tx msg fence first:=history_relocation_step log s t bs tx msg fence first/\
Qcqa.history_relocation_step log s t bs tx msg fence first.
Lemma YjDB {F} log(s u t:state 64 F)bs tx msg fence first:YjDA log s u bs tx msg fence first ->YjDA log u t bs tx msg fence first ->YjDA log s t bs tx msg fence first.
Proof.
intros(H&L)(H' &L');split.
- exact(history_relocation_trans log s u t bs tx msg fence first H H').
- exact(Qcqa.history_relocation_trans log s u t bs tx msg fence first L L').
Qed.
Lemma YjDC {F} log(s t:state 64 F)bs tx msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YjDA log s t bs tx msg fence first.
Proof.
intros D M B;split.
- exact(history_relocation_data log s t bs tx msg fence first D M B).
- exact(Qcqa.history_relocation_data log s t bs tx msg fence first D M B).
Qed.
Theorem YjDD {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->forall ca,Ya en(strlit "addr")ca ->YiO en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YjDA log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
YjDA log en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YjDB log en u v bs tx msg fence first Cov(YjDC log u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(AtKey:YiO u bs tx msg fence first ca).
{ refine(Yqv en u _ _ _ _ _ _ _ Res).
intros X RX;exact(proj1(proj1 Cov X RX)). }
destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YjDB log en u v bs tx msg fence first Cov _))))).
exact(YjD9 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YjDB log en u v bs tx msg fence first Cov _))))).
split.
exact(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)).
exact(proj2(Qcqe.history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YjDC log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End Qcqh.
Module Qcqi.
 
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
Import Qjh QaA QHV QeI QbYb Qb6 QZl QT QU Qan QgB QbS Qxn Qai QJ Qgl QcOi QnS Qaa Qbh QaI QaR QN QG Qbo QxJ QdX QuA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->
(Yao s bs pl rows n bo arr tx log builder msg fence first/\YbZ s bs tx) ->forall X,Y7 s bs tx msg fence first X ->frozen X(YdN start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O(YdN start)s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbYb.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(YdN start)input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O(YdN start)s t).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O(YdN start)s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O(YdN start)s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Ytw u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u(YdN start)bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcqi.
Module Qcqj.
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
Import Qjh QwN QaA Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Qaa QaI QaR QN QG Qaz Qam QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Import QcpQ QccH QdC QiI Qaq QaV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yi guestFn_get_account).
Import Qcqh QFt QmR QcI2 QcOi Qm5.
Definition count_address(s:S)bs tx msg fence first addr:=YcL bs addr \/YiO s bs tx msg fence first addr.
Definition YjDE(en:S)tx:=
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) .
Definition YjDF(en:S)body bs pl rows n bo arr:=exists tx log buf msg fence first,Ybv en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yak bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
w2n log+YJ<=w2n bo/\w2n(YE bs)+64<=w2n bo/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\
(body=commit ->exists key,Ya en(strlit "addr")key/\count_address en bs tx msg fence first key) /\
(body=lookup ->exists key,Ya en(strlit "addr")key/\count_address en bs tx msg fence first key).
Lemma YjDG(start s t:S)bs pl rows n bo arr tx log buf msg fence first:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->w2n log+YJ<=w2n bo ->w2n(YE bs)+64<=w2n bo ->ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first ->Qcqa.history_relocation_step log s t bs tx msg fence first ->Yj66 start s t bs pl rows n bo arr.
Proof.
intros R Log Key Hi Lo.
exists tx,log,buf,msg,fence,first;split;[exact R|split;[exact Log|split;[exact Key|]]].
intros X RX;split;[exact(proj1(Hi X RX))|].
intros b len p Own A[Above|(Below&_)].
- exact(proj2(Hi X RX)b len Own Above p A).
- exact(proj2(Lo X RX)b len Own Logic.I p(conj A Below)).
Qed.
Theorem YjDH input ctxt s0 k lower(s t:S)body ret bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->List.In body[clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YjDF s body bs pl rows n bo arr ->Yj66 start s t bs pl rows n bo arr.
Proof.
intros D start U P Ms Origin Kind Run Time(tx&log&buf&msg&fence&first& (RM&Reads&Fields&Links) &Order&Key&Front&Before&After&LogBo&KeyBo&Log&Cap&Supported&Query).
destruct Kind as[<-|[<-|[<-|[]]]].
- refine(YjDG start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
+exact(proj2(ReceiptHistoryCoveredDestroy.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
+exact(proj2(Qcqe.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
- pose proof(Origin eq_refl)as Site.
destruct(Query eq_refl)as(addr&Addr&Lookup).
set(builder:=BuilderKeyBuffer buf).
assert(Ix:Ybv s bs pl rows n bo arr tx log builder msg fence first)by exact(conj RM(conj Reads(conj Fields Links))).
assert(Q:YiDt s bs tx addr).
{ destruct Lookup as[L|R];[now left|right;exact(YguE s bs tx msg fence first addr R Reads)]. }
exists tx,log,buf,msg,fence,first;split;[exact RM|split;[exact LogBo|split;[exact KeyBo|]]].
intros X RX;split.
{ destruct Lookup as[L|R].
- exact(proj1(YgUY input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D Site U P Run Time Front Addr L Ix X RX)).
- destruct(YhtQ input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Addr R Front Run Time)as(_&Rel&_).
exact(proj1(Rel X RX)). }
intros b len a I W[(High&_)|(_&Low)].
+refine(QccK.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr(conj RM Reads)X RX a _).
split;[unfold YB in W;lia|exists b,len;exact(conj I W)].
+refine(Qcqi.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr(conj RM Reads)X RX a _).
split;[exact Low|exists b,len;exact(conj I W)].
- destruct(Supported eq_refl)as(ca&Addr& [Sep|ResKey]).
+assert(Keys:YjDE s tx).
{ intros u z hp row key Visit Arg _ _ _ _ _ Width Lower.
pose proof(Yx8 s u ca(proj1 Ms)Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo&Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
refine(YjDG start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
*exact(proj2(QccH.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
*exact(proj2(Qcqf.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
+destruct(YjDD s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap ca Addr ResKey Run)as(Hi&Lo).
exact(YjDG start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo Hi Lo).
Qed.
End Qcqj.
Module Qcqk.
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
Import Qjh QbXi QHV QbhJ QT QU Qan Qaj Qm5 QgB QQ QbS Qab Qai QJ QnS Qaa Qbh QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qjh QaA QbXY QbXV QbYa Qbd QT QU Qax Qan Qco QbL Qm5 QgB QaH Qa9 Qfl Qai QfE Qbs Qaf QJ QeI Qb9 Qcn Qain QaI QN QdC Qas QG QaQ Qae Qbq QaW Qcp QbYb QcOi Q1w QbVB Qb8q QbMg Qbbk Qbng QwU QY Qaq.
Local Abbreviation account:=(Yi guestFn_get_account).
Local Example account_heap_checked:YjY[]account=true/\Yhm account=true/\
excludes_site Yl1 Ymb account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjDI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->
(Yao s bs pl rows n bo arr tx log builder msg fence first/\ YbZ s bs tx) ->Yfxa bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbYb.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key(proj1 Ix) (proj2 Ix)Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(YgLs input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(Yfxa bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(Yfxc bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yfxb bs pl rows n bo arr tx log builder msg fence first s u v A(Yfxc bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yfxb bs pl rows n bo arr tx log builder msg fence first s u v A(Yfxe bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Yfxb bs pl rows n bo arr tx log builder msg fence first s en last A(YgaX input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
Theorem YjDJ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->
(Yao s bs pl rows n bo arr tx log builder msg fence first/\ YbZ s bs tx) ->YZI s t tx.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct(YjDI input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Query Ka Ix)as(Rt&Dom&Byte&Fields&Keep).
destruct Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as C.
intros hp top outer src H T Dir.
pose proof Dir as(_& (_&Field) &Row&_).
destruct(proj1 Ix)as(h&_&_&_&P0&_&Hi&_).
unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
destruct(Yhw account s t(w2n hp)ret C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(last&Pt&Le&_).
refine(YjCz s t tx(conj Dom(conj Byte _))Ts _ hp top outer src H T Dir).
- split;[apply Fields;right;left;reflexivity|].
intros h1 r Ready F0 b len a Part W.
rewrite Field in F0;injection F0 as E.
pose proof(Ya8 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
exact(Keep hp H 32 outer ltac:(right;left;reflexivity)Field Row b len a Part W).
- intros p q A B;unfold Yo in A,B,Pt;rewrite H in A;rewrite Pt in B;injection A as<-;injection B as<-;exact Le.
Qed.
End Qcqk.
Module Qcql.
Import QwU Qbng Qas QZ Qbh Qawq Qb34 Qoy QbLg Qbf Qbg Qa3 QeQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA QgJ Qbe QbXV QbXX Qty QY QT QbLe QbLh Qb09 QU Qax QdI Qair QQ Qa6 Qdu Qfb Qab QdT QHS Qaf Qao QacO QJ QbLf QeI Qah Qb9 QaI QTW QN Qaq Qas Qaz Qbv QaQ QuY Qae Qa3 Qea Qam QlH QaW QCI Qcp QCu Qb6 QiI QbHO QSw QgH.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YjDK {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->YPf en caller tx.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>YPf en s tx).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cell&Keep).
assert(E:memory t=memory s)by exact(f_equal fst Data).
split;[unfold Yj in*;now rewrite E|].
intros h src R0 F0 b len a Part W;rewrite E;exact(Keep h src R0 F0 b len a Part W). }
assert(Seed:P en)by exact(proj2(proj2(YUv en tx))).
set(peer:=Build_record_table 32 20 24 8).
assert(OuterMember:List.In peer tx_rows)by(right;right;right;left;reflexivity).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzR s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhK s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBi s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yx row) ->Ybd z hp row ->YaP z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->YaP z hp row/\
YJX(Yx row)(array_order(table_arrays_at row))
(YcX(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yx row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdcW z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
refine(Yh1K en z t tx(Same s z eq_refl eq_refl eq_refl Live)
(Qbf.YbD _ _ _ _ Entered)
(Qbg.reached_byte_order _ _ _ _ Entered)_).
destruct(Links peer OuterMember)as(h0&other&Heap&Other&Row).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
change(Yj z tx 32=Word(Yx other))in Other.
destruct(Yfug z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&Cells&_).
split;[apply Cells;lia|].
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(Ya8 z hp h1 other src(proj1 Row)R0 Eq)as Id;subst src.
pose proof(Yeob z bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row peer row other Tables Ptr MemberMark OuterMember ltac:(discriminate)Field(proj1 Selected)Other(proj1 Row))as Apart.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(Ycw z hp _ _ _ _ Contents Base Wide c len Seg)as(Low&Len&Top).
exact(Ykr z t hp row key(n2w 1)ret(proj1 Selected)Ptr Hi(path_mapped _ _ _ _ Map Entered)T K V Run c len a Low Len Top((proj1(Yfk _ _))Apart c len Seg)W).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YTK en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuV z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
refine(Yh1K en z t tx(Same s z eq_refl eq_refl eq_refl Live)
(Qbf.YbD _ _ _ _ Entered)
(Qbg.reached_byte_order _ _ _ _ Entered)_).
destruct(Links peer OuterMember)as(h0&other&Heap&Other&Row).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
change(Yj z tx 32=Word(Yx other))in Other.
pose proof(Ordered peer _ OuterMember Other)as Low.
pose proof(proj2 Order)as End.
split.
{ unfold Yj;apply Words;right;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(Ya8 z hp h1 other src(proj1 Row)R0 Eq)as Id;subst src.
pose proof(YeKq z hp other(YE bs)64 Row ltac:(lia)
(YE bs)64 c len(conj eq_refl eq_refl)Seg)as Apart.
apply Words;unfold YB in W;unfold YV in Apart;lia.
Qed.
End Qcql.
Module Qcqm.
Import Q1w Qu4 Qb01.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme Qawk QiN QeQ QI9 Qip QaS Qab Qb00 Ql5 Qah Qb01 QzO Qkt Qawq Qb02 Qxm QvJ QeH Qag.
Theorem YjDL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall tab,Yan s tx 32 tab ->w2n tx+72<=w2n tab/\Ya s(strlit "t")tab) ->mapped s ->Ya s(strlit "key")addr ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YZI s t tx.
Proof.
intros Tables Lo Hi J Cap Field M K Run hp top outer prior H Pt(Ts& (Valid&Slot) &R&Owned).
destruct(Field _(conj Valid Slot))as(Order&T).
assert(JL:w2n log+YJ<=w2n(Yx outer))by lia.
destruct(Yecz s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap(YIQ s hp log outer R JL)M T K ltac:(intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)as(next0&P0&Al&Fit&Row&Own&Index).
unfold Yo in Pt,P0;rewrite Pt in P0;injection P0 as<-.
pose proof(YiS s hp outer(Yx outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yq by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(Yecw _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yy in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaP en next outer).
{ apply(YqT en hp next outer);[|lia];apply(Yeq s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(YiS s hp outer b len R Seg).
pose proof(YIQ s hp log outer R JL log YJ b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YB in Cell;unfold YV in*;[left;lia|lia]. }
pose proof(YvN en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yl t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeKq s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YV in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yan t tx 32(Yx outer)).
{ split;[rewrite Dom;exact Valid|unfold Yj in*;change(memory t x=panSem.Word(Yx outer));rewrite Word;exact Slot]. }
refine(conj _(conj SlotT(conj Row Own))).
rewrite(Yar _ _(proj1 message_transaction_pointer)(Yi guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
Qed.
End Qcqm.
Module Qcqn.
Import Qcql Q1w Qcqm QwU Qu4 Qbng QSL Qbf Qbg Qab QJ QaV Qah Qae QU QaH Qa3 QZ QY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbXY QbYd QbXV QY QT QbLh QaD QQ Qa6 QHS QeI Qac Qah QaI Qaz QbLm Qbv QaQ Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep QccF QccG.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Lemma YjDM {F}(s t:state 64 F)tx:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YZI s t tx.
Proof.
intros Data D B h top outer src H T Dir.
assert(E:globals t=globals s)by exact(f_equal snd Data).
unfold Yo in T,H;rewrite E,H in T;injection T as<-.
refine(YMf s t tx h outer src Dir _ _).
- split;[exact D|split;[exact B|]].
assert(Same:memory t=memory s)by exact(f_equal fst Data).
split;[unfold Yj;now rewrite Same|intros p x Ready Field b len a Part W;now rewrite Same].
- rewrite E;exact(proj1 Dir).
Qed.
Theorem YjDN {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YZI en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfur en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YjDM en t tx Early Domain Byte).
- destruct(YTK en caller(YIr)(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YXD en z tx(proj1 Map)Seen Ts)as(tab&addr&_&Field&Target&K).
assert(Del:YZI z last tx).
{ refine(YjDL z last bs pl rows n bo arr tx log builder msg fence first addr value
TablesZ Before After J C _(path_mapped _ _ _ _ Map Seen)K Eval).
intros x(_&Val);split.
- exact(OrderedZ(Build_record_table 32 20 24 8)x ltac:(right;right;right;left;reflexivity)Val).
- rewrite Outer,Field in Val;injection Val as<-;exact Target. }
destruct(proj1(history_clear_prefix_effects en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))hp Ptr)as(h&H&Grow&_).
assert(Hz:Yo z h)by(change(Yo(Yl z)h);rewrite Entry;exact H).
intros h0 top outer src Hp Top Dir.
assert(Hl:Yo last top).
{ change(Yo(Yl t)top)in Top;rewrite Exit in Top;exact Top. }
refine(YjDM last t tx(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)top top outer src Hl Top(Del h top outer src Hz Hl _)).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
destruct TablesZ as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tz&_).
refine(YjCz en z tx _ Tz _ hp h outer src Ptr Hz Dir).
+exact(YDG en caller z tx Entry(conj(Qbf.YbD _ _ _ _ At)
(conj(Qbg.reached_byte_order _ _ _ _ At)(YjDK en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))))).
+intros p q P0 Q0;unfold Yo in P0,Q0,Hz;rewrite Ptr in P0;rewrite Hz in Q0;injection P0 as<-;injection Q0 as<-;exact Grow.
Qed.
End Qcqn.
Module Qcqo.
Import Q1w Qcqn Qbng QwU Qb34 Qoy QnQ QZ Qbh QiN QzO QeQ QaH Qu4 Qaq.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QbXY QbXV QbXX QY QT QFQ QU QaD QQ QgH QQ2 Qab Qbs QJ QeI Qah Qb9 Qi5 Q0V QaI QJ1 QTW Qas QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Local Definition outer_row:=Build_record_table 32 20 24 8.
Lemma YjDO {F}(s u t:state 64 F)tx hp:Yo u hp ->YZI s u tx ->YZI u t tx ->YZI s t tx.
Proof. intros H A B h top outer src P Q D;exact(B hp top outer src H Q(A h hp outer src P H D)). Qed.
Lemma YjDP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->spec<>outer_row ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZI s t tx.
Proof.
intros R Member Diff Slot M T K V Run.
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Slot)as(hp&row&Hp&Hi&Address&_&Ready&Apart);subst tab.
pose proof R as(h&old&fresh&warm&Ptr&Al&_&_&Tx&Fence&Msg&First&_&Ts&_&_&_&_&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YoX s t hp ret M Hp Al Hi Run)as(Keys&stop&Stop&_&Grow&_).
assert(TxR:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bounds tx 72 TxR)as(Low&Len&Top).
pose proof(Ykr s t hp row key value ret Ready Hp Hi M T K V Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YjCz s t tx(conj D(conj B _))_ _).
- split.
+unfold Yj;apply(W tx 72 _ Low Len Top((proj1(Yfk _ _))Apart tx 72 TxR)).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros h1 src R0 F0 b len a Part WordAt.
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
outer_row(Yx src)R O F0)as(h2&other&H&_&E&_&A&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof(Ya8 s hp h1 other src A R0 E)as Id;subst other.
pose proof(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec outer_row row src R Hp Member O Diff Slot Ready F0 A)as Sep.
destruct A as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Part)as(L&Size&Bound).
exact(W b len a L Size Bound((proj1(Yfk _ _))Sep b len Part)WordAt).
- rewrite Keys;[exact Ts|right;left;reflexivity].
- intros p q P Q;unfold Yo in P,Q,Stop;rewrite Hp in P;rewrite Stop in Q;injection P as<-;injection Q as<-;exact Grow.
Qed.
Theorem YjDQ {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YZI s t tx.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Prefix:YZI s z tx).
{ intros h top outer src H Q Dir.
unfold Yo in H,Q;rewrite Ptr in H;rewrite Stop in Q;injection H as<-;injection Q as<-.
pose proof Dir as(_& (_&Field0) &Row&_).
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
assert(L:w2n log+YJ<=w2n(Yx outer))by(pose proof(Floor outer_row _ O Field0);lia).
refine(YjCz s z tx(conj Domain(conj Byte _))_ _ hp stop outer src Ptr Stop Dir).
- split;[apply Cells;lia|].
intros h1 r Ready F0 b len a Part W.
rewrite Field0 in F0;injection F0 as E.
pose proof(Ya8 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
pose proof(YiS s hp outer b len Row Part).
pose proof(YIQ s hp log outer Row L log YJ b len(conj eq_refl eq_refl)Part).
apply Write;unfold YB in W;unfold YV in*;[left;lia|lia].
- rewrite Names,!FLOOKUP_UPDATE;exact Ts.
- intros p q P0 Q0;unfold Yo in P0,Q0;rewrite Ptr in P0;rewrite Stop in Q0;injection P0 as<-;injection Q0 as<-;exact(proj1 Span). }
refine(YjDO s z t tx stop Stop Prefix _).
destruct(YoX z last stop rv MapZ Stop Align(proj2 Span)Eval)as(_&hi&H&_).
refine(YjDO z last t tx hi H _(YjDM last t tx(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End))).
exact(YjDP z last bs pl rows n bo arr tx log builder msg fence first account_row tab key value rv(proj1 Layout)ltac:(right;left;reflexivity)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
Qed.
End Qcqo.
Module Qcqp.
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
Import Q1w Qcqo Qcqn Qcqj Qb6 QmR QbkF QFt QcOi Qcqg Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Import QmR QbkF Qcqg.
Theorem YjDR(en t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->forall ca,Ya en(strlit "addr")ca ->count_address en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YZI en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
count_address st bs tx msg fence first ca/\YZI en st tx).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Live&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(conj _ _))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)).
- destruct Live as[L|Q];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(history_relocation_data log u v bs tx msg fence first Data Dom Byte X RX)).
- destruct Tables as(hp&_&_&_&H&_).
exact(YjDO en u v tx hp H Cov(YjDM u v tx Data Dom Byte)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Live&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof Tables as(hp&_&_&_&Ptr&_).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
assert(Dir:YZI en v tx).
{ exact(YjDO en u v tx hp Ptr Cov(YjDQ en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Eval)). }
destruct Live as[Sep|AtKey].
+assert(Keys:YjDE en tx).
{ intros u0 z hp0 row key Visit0 Arg _ _ _ _ _ Width Lower.
pose proof(Yx8 en u0 ca(proj1 Map)Addr Visit0)as Exact.
change(FLOOKUP(locals u0)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo&Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z h row key=>Keys u z h row key Visit)Eval)as(A&B&L&N&_).
exact(conj A(conj B(conj L(conj N(conj(or_introl Sep)Dir))))).
+destruct(YguS en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)as(A&B&L&N&Keep&_).
exact(conj A(conj B(conj L(conj N(conj(or_intror(Yqv u v _ _ _ _ _ _ Keep AtKey))Dir))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj _ _))))).
+destruct Live as[L|Q];[now left|right].
refine(Yqv u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X RX)).
+exact(YjDO en u v tx hp Ptr Cov(YjDN u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj Res(YjDM en en tx eq_refl eq_refl eq_refl)))))))as(_&_&_&_&_&Cov);exact Cov.
Qed.
End Qcqp.
Module Qcqq.
Import Qad QY Qae Qcqj Qcqk Qcqp Q1w Qcqn Qu4 Qcqo.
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
Import Qjh QwN QaA Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Qaa QaI QaR QN QG Qaz Qam QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qbe QbYg QbYh QbXV QY QT QbLi QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas Qaz Qbv QaQ Qae Qea QlH QaW QCI QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3a.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Import QcpQ QccH QdC QiI Qaq QaV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yi guestFn_get_account).
Import Qcqh QFt QmR QcI2 QcOi Qm5.
Definition Y1a {F} tx outer src(s:state 64 F):=exists hp,Yo s hp/\w2n hp<=w2n Yz/\w2n tx+72<=w2n hp/\
Yia s tx hp outer src.
Lemma YjDS {F}(s t:state 64 F)tx outer src:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Y1a tx outer src s ->Y1a tx outer src t.
Proof.
intros D M B(hp&H&Hi&Fit&Dir).
assert(T:Yo t hp)by(unfold Yo;rewrite(f_equal snd D:globals t=globals s);exact H).
exists hp;exact(conj T(conj Hi(conj Fit(YjDM s t tx D M B hp hp outer src H T Dir)))).
Qed.
Lemma Y67 {F}(s t:state 64 F)tx outer src:Yl t=Yl s ->Y1a tx outer src s ->Y1a tx outer src t.
Proof.
intro E;exact(YjDS s t tx outer src(f_equal(@Yy F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
Qed.
Theorem YjDT input ctxt s0 k lower(s t:S)body ret bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->List.In body[clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YjDF s body bs pl rows n bo arr ->forall tx outer src,Y1a tx outer src s ->Y1a tx outer src t.
Proof.
intros D start U P Ms Origin Kind Run Time Work tx0 outer src(hp&H&Hi&Fit&Dir).
destruct(YjDH input ctxt s0 k lower s t body ret bs pl rows n bo arr
D U P Ms Origin Kind Run Time Work)as(tx1&j&b&m&f&a&Tables&_&_&Step).
destruct(Step(YS bs pl rows n bo arr tx1 j(BuilderKeyBuffer b)f a)Tables)as((top&os&fs&ws&T&_&Max&_&Bound&Fence&Msg&First&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Name&_).
pose proof(proj1 Dir)as Ts;rewrite Ts in Name;injection Name as<-.
exists top;split;[exact T|split;[exact Max|split;[lia|]]].
destruct Work as(tx&log&buf&msg&fence&first& (RM&Reads&Fields&Links) &Order&Key&Front&Before&After&LogBo&KeyBo&Log&Cap&Supported&Query).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&_&Nm&_).
rewrite Ts in Nm;injection Nm as<-.
set(builder:=BuilderKeyBuffer buf).
enough(Advance:YZI s t tx0)by exact(Advance hp top outer src H T Dir).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(YjDN s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run).
- destruct(Query eq_refl)as(addr&Addr&Lookup).
refine(YjDJ input ctxt s0 k s t ret lower bs pl rows n bo arr tx0 log builder msg fence first
D(Origin eq_refl)U P Run Time Front addr _ Addr(conj RM Reads)).
destruct Lookup as[L|R];[now left|right;exact(YguE s bs tx0 msg fence first addr R Reads)].
- destruct(Supported eq_refl)as(addr&Addr&OK).
exact(YjDR s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap addr Addr OK Run).
Qed.
End Qcqq.
Module Qcqr.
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
Import QaB QT Qaai QU QagQ QagR QZ QaL QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qdd Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear_body:=(Yi guestFn_clear_account_preserving_balance).
Import Qas QagS Qcqq Q1w QiN Qb9 Qu4 QY Qaq Qbng QwU.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Lemma YjDU {F}(s t:state 64 F)tx outer src hp top:Y1a tx outer src s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Y1a tx outer src t.
Proof.
intros(h&P&Hi&Fit&Dir)H T(Le&Cap)G D B W.
unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof Dir as(Ts& (_&Field) &Row&_).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(YjCz s t tx(conj D(conj B _)) (eq_trans G Ts)_ hp top outer src H T Dir).
- split.
+unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(Ya8 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
pose proof(YiS s hp outer b len Row Part).
apply W;unfold YB in C;lia.
- intros p q A Z;unfold Yo in A,Z,T;rewrite H in A;rewrite T in Z;injection A as<-;injection Z as<-;exact Le.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y1a tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:YdVv root start lookup_body L L.
Hypothesis Commit:YdVv root start commit_body L L.
Lemma YjDV mid post rv:reached root start YwT mid ->L mid ->evaluate(YwT,mid)=(Some(panSem.Return rv),post) ->L post.
Proof.
intros At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Yc5 mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj mid _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun(Y67 mid(set_locals ps(dec_clock mid))_ _ _ eq_refl Ready))as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
exact(Y67 last(empty_locals u)_ _ _ Frame Kept).
Qed.
Theorem YjDW:YdVv root start credit_body L L.
Proof.
intros s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(Y67 s(set_locals ls(dec_clock s))_ _ _ eq_refl Input))as Live.
pose proof Live as(hp&H&Hi&_).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdVu _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte).
assert(Ready:L mid).
{ refine(YjDU b mid tx outer src hp(Yab hp(n2w 56)) (Y67 z b _ _ _ eq_refl Live)H _ ltac:(lia)_ Dom Byte W).
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity. }
exact(Y67 fin t _ _ _ End(Y67 post fin _ _ _ Finish(YjDV mid post rv At Ready After))).
Qed.
End Live.
End Qcqr.
Module Qcqs.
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
Import QaB QT Qaai QU QagQ QagR QZ QaL QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qdd Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear_body:=(Yi guestFn_clear_account_preserving_balance).
Import Qas QagS Qcqq Q1w QiN Qb9 Qu4 QY Qaq Qbng QwU.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcqr.
Lemma YjDX {F}(s t:state 64 F)hp off value:mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->globals t=globals s/\Ya t(strlit "a")hp/\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M A Room E;destruct(Ybl _ _ _ _ E)as(L&G).
split;[exact G|split;[unfold Ya;rewrite L;exact A|]].
intros x Cell;refine(Yr6 s t _ _ _(w2n hp)M(Ybe _ _ _ _ A)_ E x ltac:(lia)).
rewrite Yq by exact Room;lia.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y1a tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:YdVv root start lookup_body L L.
Hypothesis Commit:YdVv root start commit_body L L.
Hypothesis Destroy:YdVv root start(Yi guestFn_destroy_storage)L L.
Theorem YjDY:YdVv root start clear_body L L.
Proof.
intros s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "destroy_storage")args)YdVz s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Yc5 s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
pose proof(Destroy _ _ _ Child CallRun(Y67 s(set_locals ps(dec_clock s))_ _ _ eq_refl Live))as La.
pose proof(Y67 last u _ _ _ Frame La)as Lu.
assert(AtU:reached root start YdVz u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ AtU)Fn2 Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(Y67 u(set_locals ls(dec_clock u))_ _ _ eq_refl Lu))as Lz.
pose proof Lz as(hp&H&Hi&_).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YY1 YdW1 b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdVt b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(AtC:reached root start YdW1 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaD(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdW2 c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yab hp(n2w 56)))as Limit.
destruct(YjDX c d hp 0 _(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Zero)as(Gd&Ad&Wd).
assert(AtD:reached root start YdW2 d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaD(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))YwT d fin rv eq_refl More)as(mid&Hash&After).
destruct(YjDX d mid hp 48 _(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Hash)as(Gm&_&Wm).
assert(At:reached root start YwT mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
destruct(evaluate_invariants _ _ _ _ Copy)as(Dc&_&Bc&_).
destruct(evaluate_invariants _ _ _ _ Zero)as(Dd&_&Bd&_).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm&_&Bm&_).
assert(Ready:L mid).
{ refine(YjDU b mid tx outer src hp(Yab hp(n2w 56))
(Y67 z b _ _ _ eq_refl Lz)H _ ltac:(lia)_(eq_trans Dm(eq_trans Dd Dc)) (eq_trans Bm(eq_trans Bd Bc))_).
- unfold Yo;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- intros x B;exact(eq_trans(Wm x B)(eq_trans(Wd x B)(W x B))). }
exact(Y67 fin t _ _ _ End(YjDV root start tx outer src M Commit mid fin rv At Ready After)).
Qed.
End Live.
End Qcqs.
Module Qcqt.
Import Qao.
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
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import HostMemory.
Import QagR Q3b QeT QtJ QagP Qon QdQ Qcq Qca QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qchp QcmE Qb1k Qkj Qbu Qbn QA0.
Import QagS QZS QcpO QaV QuA Qan QaR QaA QaI Qar QbP Qaz QaD Qaq QZ.
Import Parameters.
Import Qcqq Qcqs Qcqr Q3J Q1w Qew Qfw Qaw Qbe Qah QfI Qu4.
Local Abbreviation clear_body:=(Yi guestFn_clear_account_preserving_balance).
Definition YjDZ(leaf:prog 64->bool)root(p:prog 64):=leaf p&&bool_decide(List.In p(invariant_sites leaf root)).
Lemma YjDa leaf root allow p:checked_frame_control leaf allow p=true ->
(forall q,List.In q(invariant_sites leaf p) ->List.In q(invariant_sites leaf root)) ->checked_frame_control(YjDZ leaf root)allow p=true.
Proof.
induction p;cbn[checked_frame_control invariant_sites];intros Check Sub;lazymatch type of Check with context[if leaf ?q then _ else _] =>unfold YjDZ at 1;destruct(leaf q)eqn:L;
[assert(H:bool_decide(List.In q(invariant_sites leaf root))=true)by(apply bool_decide_spec;apply Sub;left;reflexivity);rewrite H;reflexivity|]end;cbn[andb];try exact Check;try discriminate Check.
all:try solve[apply IHp;assumption].
all:apply Bool.andb_true_iff in Check as[A B];apply Bool.andb_true_iff;split.
all:try assumption.
all:try solve[apply IHp;[assumption|intros;apply Sub;right;assumption]].
all:first[apply IHp1;[exact A|intros;apply Sub;apply in_or_app;left;assumption]
|apply IHp2;[exact B|intros;apply Sub;apply in_or_app;right;assumption]].
Qed.
Definition YjDb:=YjDZ YKs Yb4.
Local Example receipt_normal_checked:checked_frame_control YjDb receipt_callee Yb4=true.
Proof. apply YjDa;[vm_compute;reflexivity|auto]. Qed.
Lemma YjDc(s t:S)ret:code s=Yh ->evaluate(Yi guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros C E;pose proof E as Run.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals s)(strlit "x"))as[x|]eqn:X;[|discriminate].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_udiv,One)))by(vm_compute;reflexivity).
rewrite C in L.
unfold lookup_code in L.
rewrite Fn in L.
destruct(_&&_)%bool eqn:A in L;[clear L|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|a b xs ys Eq Tail];subst a b xs ys.
destruct x as[[w]|fs|name fs];[exact(Yikr s t w ret C X Run)|discriminate Eq|discriminate Eq].
Qed.
Definition YjDd(caller:S)tx outer src:=forall body,List.In body[Yi guestFn_destroy_storage;lookup_body;commit_body] ->YdVv Yb4 caller body(Y1a tx outer src)(Y1a tx outer src).
Definition YjDe(caller:S)tx outer src:=let L:=Y1a tx outer src in(forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->YFD Yb4 caller L p) /\
Yxj Yb4 caller L(fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"encode_receipt";"lst_push"])).
Theorem YjDf(caller cut:S)tx outer src:mapped caller ->evaluate(Yb4,caller)=(None,cut) ->YjDd caller tx outer src ->YjDe caller tx outer src ->Y1a tx outer src caller ->Y1a tx outer src cut.
Proof.
intros M Run Steps(Stores&Others)Init.
set(P:=Y1a tx outer src(F:=HostMemory.HostMemory)).
assert(Calls:Yxj Yb4 caller P receipt_callee).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu.
pose proof(Y67(Yl u)u _ _ _ eq_refl Inv)as I.
apply(Y67 v(Yl v)_ _ _ eq_refl).
unfold receipt_callee in Check;repeat rewrite Bool.orb_true_iff in Check;destruct Check as[R|[D|W]].
- destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(YjDS u v _ _ _(YdKv f R vs body ls rt Lookup u v _ Cu Eval)Dom Byte I).
- unfold YSL in D;apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yh(strlit "udiv_small5")=Some([(strlit "x",One)],(Yi guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(YjDS u v _ _ _(YjDc u v value Cu Eval)Dom Byte I).
- destruct(decide(f=strlit "create_ether"))as[->|N].
+assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YjDW _ _ tx outer src M(Steps _(or_intror(or_introl eq_refl)))
(Steps _(or_intror(or_intror(or_introl eq_refl))))u v value Visit Eval I).
+destruct(decide(f=strlit "clear_account_preserving_balance"))as[->|K].
*assert(Fn:FLOOKUP Yh(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YjDY _ _ tx outer src M(Steps _(or_intror(or_introl eq_refl)))
(Steps _(or_intror(or_intror(or_introl eq_refl))))(Steps _(or_introl eq_refl))u v value Visit Eval I).
*apply(Y67(Yl v)v _ _ _ eq_refl).
refine(Others f vs body ls rt _ Lookup u v value Visit Eval Inv).
unfold YdKy,receipt_writers in W.
apply existsb_exists in W as(k&Mem&Eq);apply bool_decide_spec in Eq;subst k.
apply existsb_exists;exists f;split;[cbn[List.map List.In]in*;intuition congruence|apply bool_decide_spec;reflexivity]. }
assert(Leaf:forall p,YjDb p=true ->YFD Yb4 caller P p).
{ intros p Q;unfold YjDb,YjDZ in Q;apply Bool.andb_true_iff in Q as(Q&Found).
apply bool_decide_spec in Found;unfold YKs in Q;destruct(YdKx p)eqn:St in Q;[exact(Stores p Found St)|].
intros x y r Visit E _ I;change(arithmetic_read_only YYy p=true)in Q.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YjDS(Yl x)(Yl y)_ _ _(Ydq _ YdKv p Q x y r(YP _ _(proj1 M)_ _ Visit)E)D B I). }
apply(Y67(Yl cut)cut _ _ _ eq_refl).
exact(YLL Yb4 caller P(proj1 M)YjDb receipt_callee Calls Leaf
Yb4 receipt_normal_checked caller cut None(reached_root _ _)Run Logic.I(Y67 caller(Yl caller)_ _ _ eq_refl Init)).
Qed.
End Qcqt.
Module Qcqu.
Import Qao.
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
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import HostMemory.
Import QagR Q3b QeT QtJ QagP Qon QdQ Qcq Qca QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qchp QcmE Qb1k Qkj Qbu Qbn QA0.
Import QagS QZS QcpO QaV QuA Qan QaR QaA QaI Qar QbP Qaz QaD Qaq QZ.
Import Parameters.
Import Qcqq Qcqs Qcqr Q3J Q1w Qew Qfw Qaw Qbe Qah QfI Qu4.
Local Abbreviation clear_body:=(Yi guestFn_clear_account_preserving_balance).
Import QfE QVC Qcqt QbX QsH Qas Qb9 QiN QY Qawq QwU Qag QvJ Qan Qcn Qco Qfl Qax QbL QAt QUI Qcd Qwa QsU.
Definition directory_word(tx:word 64)outer(a:word 64):=a=(tx+n2w 32)%w \/exists b len,YZ outer b len/\YB b len a.
Lemma YjDg(s:S)tx outer src hp:Yo s hp ->Y1a tx outer src s ->w2n YG<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->forall a,directory_word tx outer a ->w2n tx<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros H(h&P&_&Fit&_&_&Row&_)Low First a[->|(b&len&Seg&C)].
- unfold Yo in H,P;rewrite H in P;injection P as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof(YiS s hp outer b len Row Seg).
pose proof(YeKq s hp outer(n2w 0) (w2n tx)Row ltac:(change(w2n(n2w 0:word 64))with 0;lia)
(n2w 0) (w2n tx)b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YB in C;unfold YV in Apart;change(w2n(n2w 0:word 64))with 0 in Apart;lia.
Qed.
Lemma YjDh(s t:S)tx outer src hp top:Y1a tx outer src s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,directory_word tx outer a ->memory t a=memory s a) ->Y1a tx outer src t.
Proof.
intros(h&P&_&Fit&Dir)H T(Le&Cap)G D B W.
unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof Dir as(Ts& (_&Field) &Row&_).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(YjCz s t tx(conj D(conj B _)) (eq_trans G Ts)_ hp top outer src H T Dir).
- split;[apply W;left;reflexivity|].
intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(Ya8 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
apply W;right;exists b,len;auto.
- intros p q A Z;unfold Yo in A,Z,T;rewrite H in A;rewrite T in Z;injection A as<-;injection Z as<-;exact Le.
Qed.
Definition directory_store_clear(caller:S)tx outer:=forall a e s,List.In(panLang.Store a e)(invariant_sites YKs Yb4) ->reached Yb4 caller(panLang.Store a e)s ->forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->forall c,directory_word tx outer c ->misses_words c dst(flatten v).
Lemma YjDi(caller:S)tx outer src:directory_store_clear caller tx outer ->forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->YFD Yb4 caller(Y1a tx outer src)p.
Proof.
intros Clear p Site Store s t r At E N I.
destruct p;try discriminate Store.
pose proof(Y67(Yl s)s _ _ _ eq_refl I)as Live.
pose proof Live as(h&H&Hi&_).
assert(Word:forall c,directory_word tx outer c ->memory t c=memory s c/\globals t=globals s).
{ intros c C;refine(QsH.store_keeps s t _ _ _ c E _);intros dst v A V;exact(Clear _ _ s Site At dst v A V c C). }
pose proof(proj2(Word _(or_introl eq_refl)))as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(Y67 t(Yl t)_ _ _ eq_refl).
refine(YjDh s t tx outer src h h Live H _ ltac:(lia)_ D B(fun c C=>proj1(Word c C))).
- unfold Yo;now rewrite G.
- now rewrite G.
Qed.
Local Example directory_allocators:forallb(fun p=>YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p&&keeps_key(strlit "ts")YAa p)
[Yi guestFn_lst_new;Yi guestFn_encode_receipt;Yi guestFn_lst_push]=true.
Proof. vm_compute;reflexivity. Qed.
Definition directory_push_header(caller:S)(tx:word 64):=forall s,reached Yb4 caller(Yi guestFn_lst_push)s ->exists l data n cap,FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word n/\Yj s l 16=panSem.Word cap/\
w2n l+24<=w2n tx/\w2n n<=w2n cap/\w2n cap<=w2n Yz.
Theorem YjDj(caller:S)tx outer src:mapped caller ->Yb5 caller Yc9 Yc8 YG ->w2n YG<=w2n tx ->w2n tx+72<=w2n(Yx outer) ->directory_store_clear caller tx outer ->directory_push_header caller tx ->YjDe caller tx outer src.
Proof.
intros M Scratch Low First Stores Header;split;[exact(YjDi caller tx outer src Stores)|].
intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
pose proof(Y67(Yl u)u _ _ _ eq_refl Inv)as I.
pose proof I as(hp&H&Hi&_).
assert(Kind:List.In body[Yi guestFn_lst_new;Yi guestFn_encode_receipt;Yi guestFn_lst_push]).
{ apply existsb_exists in Check as(k&Mem&Eq);apply bool_decide_spec in Eq;subst k.
cbn[List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];left;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];right;left;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];right;right;left;reflexivity. }
pose proof directory_allocators as Safe;apply forallb_forall with(x:=body)in Safe;[|exact Kind].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as(((Marks&Pure) &No) &Pres).
destruct(Yhw body u v(w2n hp)value(proj1 Mu)Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Eval)as(top&Pt&Le&Limit).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
apply(Y67 v(Yl v)_ _ _ eq_refl).
refine(YjDh u v tx outer src hp top I H Pt(conj Le Limit)
(Yar _ _(proj1 message_transaction_pointer) (body,u)(proj1 Mu)Pres _ _ Eval)D B _).
intros a W;destruct(YjDg u tx outer src hp H I Low First a W)as(Lo&End).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(YdL2 u v hp _ a Mu H Hi End Eval).
- exact(YdWt u v hp _ _ _ _ Mu H Hi(YdXC caller M u Visit Scratch)Eval a ltac:(lia)End).
- destruct(Header u Visit)as(l&data&n&cap&L&Size&A&N&C&Bound&Count&Fit).
refine(YfDR u v l(n2w 8)data n cap hp a value(proj1 Mu)L Size A N C _ Count _ H Hi End ltac:(right;lia)Eval).
+pose proof(w2n_lt tx);lia.
+change(w2n Yz)with 2952790016 in Fit;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qcqu.
Module QRS.
Import QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij Qag Qaf QWz Qaa QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QaR QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD.
Open Scope N_scope.
 
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR.
Import QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c.
 
Theorem YjDk(sys caller u:S)bs arr buf v prev Inner hp0 registry oldRegions private
tx msg fence first owns:Yix8 sys bs arr buf v prev Inner hp0 registry oldRegions private ->Yo sys tx ->w2n bs+80<=w2n arr+128 ->w2n(YE bs)<=w2n arr+128 ->Ywy sys sys caller bs tx arr ->Yb9 private caller u ->Yb9(YI5 Inner)caller u ->Y7 u bs tx msg fence first(YBV sys bs tx arr owns) ->Yb9 private sys u/\Yb9(YI5 Inner)sys u/\
forall c l,YI5 Inner c l ->Y7 u bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l)).
Proof.
intros(_&_& (last&dir&origin&packet&records&zones&X&Saved& -> &Clear) &_&_&Installed&_)Ptr Floor Key Kept PV QV Group.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
split.
- pose proof(Yiqf sys sys caller bs tx arr _ Floor Key(Clear tx Ptr)Kept)as Old.
intros b len a Part W;exact(eq_trans(PV b len a Part W)(Old b len a(or_introl Part)W)).
- split.
+intros c l a(q&I&Seg)W.
destruct(Installed q I)as((Bounds&_) &T).
exact(eq_trans(QV c l a(ex_intro _ q(conj I Seg))W)(Kept q(T tx Limit)c l Seg(proj1(Bounds c l Seg))a W)).
+intros c l(q&I&Seg).
refine(YdY u bs tx msg fence first _ _ _ Group).
intros b len[B|(-> & ->)];[now left|right].
exists q;exact(conj(proj2(Installed q I)tx Limit)Seg).
Qed.
Import QdC QgT QeI QcpL Qac QJM.
Definition YjDl(start sys caller b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,Yj5o sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first initialX,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n arr+128<=floor/\
Yby b msg/\
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\
Yb9(YixC sys dir)sys b/\
96<=w2n stop-w2n packet/\
Ys9(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first/\
Ywy sys sys caller bs tx arr/\
Yb9 private caller b/\Yb9(YI5 Inner)caller b/\
Yj5a sys caller packet/\
(forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRH sys b p) /\
named_storage_index_covered b initialX/\
Ydn b bs tx buf arr msg owns initialX/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC(YBE private)initialX hp0 hp packet/\
Yk7 registry oldRegions records zones/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) /\
w2n msg+176<=w2n packet/\
Y7 b bs tx msg fence first(YBV sys bs tx arr owns) /\
account_snapshot sys b bs tx/\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Theorem YjDm(start sys caller u:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->count_state start sys bo arr pl rows n bs cell ->reached Yai sys Ybm u ->w2n bs+80<=w2n bo ->w2n(YE bs)+52<=w2n bo ->reached Yeu caller Ybm u ->w2n YG<=w2n bs ->Yb5 caller Yc9 Yc8 YG ->mapped caller ->forall cut,evaluate(Yb4,caller)=(None,cut) ->Yl cut=Yl u ->
(forall tx outer src,YjDd caller tx outer src) ->
(forall tx log buf msg fence first(packet:word 64),payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->directory_push_header caller tx/\
(forall hp outer src,Yo caller hp ->Yia caller tx hp outer src ->directory_store_clear caller tx outer) /\
Yb1 caller tx/\
Ykw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ybv u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC u w q ->YaC caller w q) /\
YjCx(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first) ->YQc sys bo bs arr ->YjDl start sys caller u bs pl rows n bo arr ->Yj5r sys u u bs pl rows n bo arr/\YcG u bs.
Proof.
intros M Base Root State Route Low Key Reach Front Scratch MC cut Run Frame Leaves Packets Sel Work.
pose proof(Qbf.YbD _ _ _ _ Reach)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ Reach)as Byte.
split.
- intros buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&ArrFloor&Warm&Data&DirKeep&Size&Iter&Kept&PV&QV&OldMotion&Header&Index&Workspace&Input&FitPacket&Protected&Snap&WSName&LogName).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(Push&Clear&Ordered&Owner& (RM&Reads&Name&Fields) &Live&Move).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yj5q start sys u tx M Base Root Route Ts)as Ptr.
pose proof State as((((_& (idx&hh&key&j&b&tab&_&_&_&_&_&_&_&Gap&_) &_) &_) &_) &_).
destruct(YjDk sys caller u bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first _(proj1 Archive)Ptr ltac:(lia)ltac:(lia)Kept PV QV Protected)as(Private&Keep&Watch).
assert(SourcePub:Yl9 u u bs pl rows n bo arr tx log buf msg fence first packet stop).
{ split;[exact(proj1 Input)|split;[reflexivity|split;[reflexivity|split;intros;reflexivity]]]. }
assert(Dirs:YZI caller u tx).
{ intros hp top outer src H T Dir.
pose proof Iter as(_&_&_&h&_&_&_&_&_&_&_&_&_&
(P&_&Max&BsLow&Tx&Fence&Msg&First&_) &_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
assert(Initial:Y1a tx outer src caller)by(exists hp;exact(conj H(conj Max(conj(ltac:(lia):w2n tx+72<=w2n hp)Dir)))).
assert(Outer:w2n tx+72<=w2n(Yx outer)).
{ exact(Ordered(Build_record_table 32 20 24 8)_ ltac:(right;right;right;left;reflexivity) (proj2(proj1(proj2 Dir)))). }
pose proof(YjDj caller tx outer src MC Scratch ltac:(lia)Outer(Clear hp outer src H Dir)Push)as Writes.
destruct(Y67 cut u tx outer src(eq_sym Frame)
(YjDf caller cut tx outer src MC Run(Leaves tx outer src)Writes Initial))as(last&End&_&_&Final).
unfold Yo in End,T;rewrite T in End;injection End as<-;exact Final. }
assert(Grow:forall h top,Yo caller h ->Yo u top ->w2n h<=w2n top).
{ intros h top H T.
destruct Iter as(_&_&_&oldhp&_&_&_&_&_&_&_&_&_&
(P&_&Limit&_) &_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
exact(Yj6D caller cut u(proj1 MC)Run Frame h top H Limit T). }
pose proof(YjCy caller u(w2n packet+96)bs pl rows n bo arr tx log buf msg fence first Iter Dirs Dom Byte Grow Live Move)as Iterator.
assert(Motion:Yj5a sys u packet).
{ destruct OldMotion as(bound&Size0&Steps);exists bound;split;[exact Size0|].
intros w q A w' q' B;exact(Steps w q A w' q' (Live w' q' B)). }
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,u,initialX.
cbn zeta;do 19(split;[assumption|]);exact LogName.
- destruct(Yj5p start sys bo arr pl rows n bs cell M Base Root Sel State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private&Archive&_).
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&_&_&Data&_&_&_&_&_&_&_&_&_&_&_&FitPacket&_).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(_&_&_&_& (_& (_&Link) &_) &_).
exact Link.
Qed.
End QRS.
Module Qcqv.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import Qb2 QA6 QeE QT Qag QeS QbP Qff Qex Qai Qaf QJ Qac Qqt QN QG QTK Qlg.
Open Scope N_scope.
Import Qxt QoO Qam QOt Qhp QaX QaN Qdg QbW QQ Qfx Qau Qad Qae QZ Qaj Qa4 Qah Qab Qaa Qav Qdh Qib Qbz QaM.
Import Qr7 Qaw9 QaA QbF Qar Qcq QfJ Qd7 QaR Qbv Qa7 Q21 Qbf Qaf QJ Qm0 QY Qck QbN Qca Qys QU QaS Qaz QaD QgB QdC Qa6.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yi guestFn_get_account).
Import Qcqj Qkj Qbr Qu2 Qj6.
Local Definition inside_tx f:=Yhr f&&Ydm f.
Local Definition YjDn:=[sk_key;strlit "journal";strlit "journal_cap"].
Local Example helper_keys_ok:forallb(fun k=>forallb(Qag.entry_ok k inside_tx)(functions guestAst) &&keeps_key k inside_tx Yai&&keeps_key k inside_tx Yb4)YjDn=true.
Proof. vm_compute;reflexivity. Qed.
Definition YjDo(x:S)body bs pl rows n bo arr:=exists tx log buf msg fence first,Ybv x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
w2n log+YJ<=w2n tx/\
(body=commit ->exists key,Ya x(strlit "addr")key/\count_address x bs tx msg fence first key) /\
(body=lookup ->exists key,Ya x(strlit "addr")key/\count_address x bs tx msg fence first key).
Theorem YjDp(start en caller x:S)body bo arr pl rows n bs cell:code en=Yh ->YlL start bo pl bs cell ->count_state start en bo arr pl rows n bs cell ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->reached Yai en Yeu caller ->reached Yb4 caller body x ->YjDo x body bs pl rows n bo arr ->YjDF x body bs pl rows n bo arr.
Proof.
intros C(b&_&_&_&_&Sw&Wb&_&Klo&_)State Sk Visit R(tx&log&buf&msg&fence&first&Tables&Log&End&Keys).
assert(Names:forall k,List.In k YjDn ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k I;pose proof helper_keys_ok as OK;apply forallb_forall with(x:=k)in OK;[|exact I].
apply andb_true_iff in OK as(Pair&Pre);apply andb_true_iff in Pair as(Closed&Body).
rewrite(proj2(Yal _ _ Closed _ _ _ _(YP _ _ C _ _ Visit)Pre R)).
exact(proj2(Yal _ _ Closed _ _ _ _ C Body Visit)). }
pose proof State as((((_& (idx&hp&key&j&hdr&tab&_&Key&J&Cap&_&Gap&Fit&_) &_) &_) &_) &_).
rewrite Sk in Key;injection Key as<-.
rewrite(Names(strlit "journal")ltac:(right;left;reflexivity)),J in Log;injection Log as<-.
exists tx,j,buf,msg,fence,first.
split;[exact Tables|split;[unfold Yak;split;lia|]].
rewrite(Names sk_key ltac:(left;reflexivity)), (Names(strlit "journal")ltac:(right;left;reflexivity)),
(Names(strlit "journal_cap")ltac:(right;right;left;reflexivity)).
split;[exact Sk|];do 5(split;[lia|]);exact(conj J(conj Cap Keys)).
Qed.
End Qcqv.
Module Qcqw.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf Qaa Qcl QiA Qkj QaP Qax.
Local Abbreviation query:=(Yi guestFn_get_account).
Definition YjDq(p:prog 64):=match p with|DecCall a _ f[Var Local addr] (Seq(If _(Call _ g[])panLang.Skip) (panLang.Return(Var Local b))) =>bool_decide(a=strlit "a") &&bool_decide(f=strlit "get_account_optional") &&bool_decide(addr=strlit "addr") &&bool_decide(g=strlit "acct_empty") &&bool_decide(b=strlit "a")
|_=>false end.
Definition YjDr f:=bool_decide(f=strlit "get_account").
Example count_query_origin:forallb(YqQ YjDq YjDr)(functions guestAst)=true/\
forallb(YaG(YhY YjDq(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YjDq query=true/\excludes_site(YhY YjDq(fun _=>false))(fun _=>true)Yb4=true/\
YjDq Yb4=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjDs {F}(start caller en:state 64 F):code start=Yh ->reached QG.entry_call start Yeu caller ->reached Yb4 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct count_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YP _ _ C _ _ Root)as Cc.
destruct(Yf2 YjDq(fun _=>false)YjDr Decl Parents Yb4 caller en query Cc Good Off At Mark)as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(Yn _ _ _ _ _ _ Root(Y6Z YJd Yeu caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qcqw.
Module Qcqx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import QaB QeC Qgi QaX Q7Z QaXz Qgz Qg7 Qhp Qmr QaY8 Qab QaG QY Qhh QbT QaQ Qak Qad Qae Qbm Qbc QhV QmO QDX QJy Qb1d QagJ QaZH QhR Qd7 QZ Qai QaM Qb1e Qb2 QhX Qdw Qlg Qb1g Qb1c Qf7 Qfx Q3N.
Theorem YjDt input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sysbody sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists pub b bo rcs req count logs logdata stable data,reached QG.entry_call start YtQ pub/\Ya pub(strlit "ntx")count/\
reached QG.entry_call start YaV b/\reached YaV b sysbody sys/\
w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n logs/\
w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n req/\
w2n req+128<=w2n stable/\w2n stable+24<=w2n data/\
Yof b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
YTN b(w2n data+128) /\Yfg b logs logdata 0 16/\ Yfg b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(YcvG input ctxt s0 k sys lower D Sys Cut U P)as(s&hdr&bo&hp&fp&sp&At&Path&Bo&Low&Room&Ptr&Ord&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(F0:Yof s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YekA s sys bo(path_mapped _ _ _ _ M At)F0 Path)as(pub&b&rcs&req&count&logs&logdata&stable&data&Pub&Later&Count&T&Next&Rcs&Amount&Logs&Logdata&Req&Stable&Fb&Lw&Sw&CountSlot).
pose proof(Yn _ _ _ _ _ _ At Pub)as Root.
pose proof(YdVF input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(YaE _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YGQ count)=w2n count*16+16).
{ unfold YGQ,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(Yn _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(YcvD start b lower M(Yae _ _ _ D)U P Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as Arena.
assert(AllFields:Yof b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G&LowB&H&Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x[E|I];[injection E as<- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPo _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPo,_)=(None,_) |- _=>pose proof(Ycxb _ _ bo _ _ Mb Arena AllFields H)as AfterFields;destruct(Ycym _ _(w2n data+128)Mb Arena(proj1(proj2(proj2 Fb)))H)as(Installed&edge&Floor&_&_&Keep)end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&next&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfi _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of Keep with forall a,_ ->memory ?fin a=_=>assert(Frame:Yejz b fin(strlit "ntx")bo(w2n data+128))by(split;[intros j w Ne H;unfold Ya;rewrite(YhL _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia])end.
destruct(proj1(proj2(proj2 Fb)))as(h&_&Bound&_);pose proof(w2n_lt h).
eexists pub,_,bo,rcs,req,count,logs,logdata,stable,data;split;[exact Root|split;[exact Count|]];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply Yek9;[exact Frame|lia|lia|lia|exact Lw].
- eapply Yek9;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qcqx.
Module QQn.
Import Qaj QaM.
Import SourceSemantics.
Import Qav Qab Qad Qac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qca QQ Qai QJ QN QG Qam Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qdw QTZ Qb2 QpT QoO QcHL Qlg.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qur Qcqx QmO Q3N Qak QU QY Qd7 QZ Qbc.
Definition YjDu {F}(start b:state 64 F)bo:=forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->Yj b bo 80=panSem.Word count.
Theorem YQD input ctxt s0 k b bo arr pl rows n bs ws high en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->reached QG.entry_call start YaV b ->YbR b bo arr pl rows n bs ws ->reached QG.entry_call start Yai en ->high<=clock en ->YnC start b bo arr/\YhpA b bs pl rows n bo arr ws/\YjDu start b bo.
Proof.
intros D start U P Rb Cat At T.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YIm start en M At)as(init0&_&_&_&_&_&Init0&Through&_).
pose proof(YaE _ _ _ _ Through)as InitT.
destruct(Yhp8 input ctxt s0 k init0 high bo 24 D M B U P Init0 ltac:(lia)ltac:(lia))as(first&z0&h0&t0&First&_&RunB&_&_&Th0&RunH&Tt0&_).
pose proof(YfH start first b(proj1 M)First Rb)as ->.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(YZY b z0 YkW(proj1(path_mapped _ _ _ _ M Rb))RunB)as(ls0&rv0&fin0&Done0& -> &Reach0&_).
set(sys:=set_locals ls0(dec_clock b))in*.
assert(Rsys:reached YaV b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply Yn;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:high<=clock sys)by(change(clock h0<=clock fin0)in Th0;pose proof(evaluate_clock _ _ _ _ Done0);pose proof(evaluate_clock _ _ _ _ RunH);lia).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
split.
- exact(YekR input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat).
- split;[exact(YhpB input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)|].
destruct(YjDt input ctxt s0 k sys high D Root Tsys U P)as(pub&b' &out&rcs&req&cnt&logs&data&stable&data' &Pub&Count&At' &_&_&_&_&_&_&_& (Output&_&_&Fields) &_).
pose proof(YfH start b' b(proj1 M)At' Rb)as ->.
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
rewrite Output in Bo;injection Bo as<-.
intros q n0 Rq Nq.
pose proof(YejP start q pub(proj1 M)Rq Pub)as ->.
unfold Ya in Nq,Count;rewrite Count in Nq;injection Nq as<-.
exact(proj2(proj2(Fields 80 cnt(or_introl eq_refl)))).
Qed.
 
Theorem YjDv {F}(start b:state 64 F)bs pl rows n bo arr ws rcs:YhpA b bs pl rows n bo arr ws ->YjDu start b bo ->Yj b bo 32=panSem.Word rcs ->exists raw stable,Yj b bo 40=panSem.Word raw/\Yj b bo 72=panSem.Word stable/\
(forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) /\w2n arr<=w2n stable.
Proof.
intros(rc&cnt&raw&data&stable&data' & (_&_&_&Fields) &_&_&Size&_&_&Order&_)Counts Cell.
destruct(Fields 32 rc ltac:(cbn;tauto))as(_&_&Rc).
rewrite Rc in Cell;injection Cell as<-.
exists raw,stable;split;[exact(proj2(proj2(Fields 40 raw ltac:(cbn;tauto))))|].
split;[exact(proj2(proj2(Fields 72 stable ltac:(cbn;tauto))))|split;[|lia]].
intros pub count Pub Ntx.
pose proof(Counts pub count Pub Ntx)as E.
rewrite(proj2(proj2(Fields 80 cnt(or_introl eq_refl))))in E;injection E as<-;exact Size.
Qed.
End QQn.
Module QzA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs Qv1 Q3k Q2r.
 
Definition YjDw(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:=let V:=YiH raw rdata rcap stable sdata scap in
Yo s hp/\YbR s bo arr pl rows n bs c/\
Yan s bo 40 raw/\Yan s bo 72 stable/\
YHW s raw rdata rn rcap hp/\YHW s stable sdata sn scap hp/\
YV raw 24 stable 24/\YV rdata(8*rcap)stable 24/\
YKu s hp bs bo arr c V/\Y2S s hp arr V.
Lemma YjDx(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yj5h s bo arr pl rows n bs.
Proof. intros V;exists c,raw,rdata,rn,rcap,stable,sdata,sn,scap,hp;exact V. Qed.
Definition header_word(l a:word 64):=exists off,(off=0 \/off=8 \/off=16) /\a=(l+n2w off)%w.
 
Definition YjDy(s:S)hp bs pl rows n bo arr c raw stable a:=catalog_read_word s hp bs pl rows n bo arr c a \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/header_word raw a \/header_word stable a.
Lemma YjDz(s:S)hp bs pl rows n bo arr c a:cache_row_read s hp bs pl rows n bo arr a ->catalog_read_word s hp bs pl rows n bo arr c a.
Proof.
intros[w W|log buf items tab b len w G B I Sg W];[now apply read_block|].
eapply read_table;[exact(proj1(proj1 G tab I))|exact Sg|exact W|left;eauto 7].
Qed.
 
Definition YjE0(s t:S)(hp top arr:word 64):=forall world item,YbX t top world item ->forall b len,YZ item b len ->w2n arr+128<=w2n b ->w2n hp<=w2n b \/exists w old,YbX s hp w old/\YZ old b len.
Lemma YjE1(s t:S)l data count cap hp top:
(forall a,header_word l a ->memory t a=memory s a) ->w2n hp<=w2n top<=w2n Yz ->YHW s l data count cap hp ->YHW t l data count cap top.
Proof.
intros Keep Span((A&B&C) &Pos&Sz&Hd&End);split;[|repeat split;first[assumption|lia]].
unfold Yfg,Yj in*;split;[|split];rewrite Keep;try assumption;match goal with|-header_word l(l+n2w ?o)%w=>exists o;auto end.
Qed.
Lemma YjE2(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len:YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->YiH raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n hp.
Proof.
intros(_&_&_&_& (_&_&_&R1&R2) & (_&_&_&S1&S2) &_) [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YjE3(s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:mapped s ->w2n bs+80<=w2n bo ->YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,YjDy s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a) ->YjE0 s t hp top arr ->YjDw t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap.
Proof.
intros M Order At Top Span D B Keys Keep Origin.
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
destruct At as(H&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (Low&Rows&Index&W) &Cache).
destruct W as(dir&parts&records&zones&buf&floor&W&Protect).
set(V:=YiH raw rdata rcap stable sdata scap)in*.
assert(BsHp:w2n bs+80<=w2n hp).
{ assert(R:V raw 24)by(left;auto);pose proof(Low raw 24 R);pose proof(Fit raw 24 R);lia. }
pose proof Cat as(_&_&Idx&_).
pose proof W as(Dir&Views&Addr&Range&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
assert(PeerKeep:forall log buf0 items,YdQ s hp(YDn bs pl rows n log bo arr buf0)items ->List.Forall2(YaR s bs)(block_rows++[YaF])items ->forall q,List.In q items ->YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros;apply Keep;left;apply YjDz;eapply cache_segment;eassumption. }
assert(HeadKeep:forall a,YB bs 80 a ->memory t a=memory s a)by(intros;apply Keep;left;apply read_block;assumption).
assert(IndexKeep:forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx q)) ->YaB s hp q ->forall b len,YZ q b len ->forall a,YB b len a ->memory t a=memory s a)by(intros;apply Keep;left;eapply read_table;[eassumption|eassumption|eassumption|right;left;assumption]).
assert(DirKeep:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a)by(intros;apply Keep;left;eapply read_directory;eassumption).
assert(Name:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Name;unfold YhC;cbn[List.In]in I|-*;tauto. }
assert(Next:YbR t bo arr pl rows n bs c).
{ refine(Yj5d s t bo arr pl rows n bs c hp top dir parts records zones buf floor M H Top Span D B
_ _ HeadKeep PeerKeep IndexKeep _ W DirKeep Keys Cat).
- intros off O;apply Keep;left;apply read_payload,O.
- intros off O;apply Keep;left;apply read_output,O.
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1&log1&buf0&items&r&Old1&_&_&_&_&_&R&Group&_).
unfold Yo in Old1;rewrite H in Old1;injection Old1 as<-.
destruct(Ybn s bs _ items YaF R ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& (Cl&Width&Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:YaB s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:Yx peer=tab0).
{ destruct Cl as(_&X);change(Yj s bs 72=Word(Yx peer))in X;congruence. }
assert(E:Ymt tab0 arrays=peer)by(apply(Ya8 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;exact(PeerKeep log1 buf0 items Group R peer In PE b len Sg a I). }
assert(NewDir:YcM t top dir parts records zones).
{ refine(Yps s t hp top dir parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ DirKeep).
apply Kin;cbn;tauto. }
split;[exact Top|split;[exact Next|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yj;rewrite Keep by(right;now left);exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yj;rewrite Keep by(right;right;now left);exact(proj2 SlotS)]|].
split;[apply(YjE1 s t _ _ _ _ hp top);[intros;apply Keep;right;right;right;now left|exact Span|exact FitR]|].
split;[apply(YjE1 s t _ _ _ _ hp top);[intros;apply Keep;do 4 right;assumption|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact Low|split;[|split]].
+exact(Yivh s t bs pl rows n bo arr c hp _ Cat H D B(fun a R=>Keep a(or_introl(YjDz _ _ _ _ _ _ _ _ c a R)))Rows).
+intros r Nm Ready.
destruct Idx as(h1&log1&buf0&items&r0&Old1&_&_&_&_&_&_&_&_&_&Nm0&_&_&Ready0&_).
unfold Yo in Old1;rewrite H in Old1;injection Old1 as<-.
assert(ReadyT:YaB t top r0).
{ destruct Ready0 as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(YfL s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Seg Word;exact(IndexKeep r0 Nm0(conj Base(conj Wd(conj Wide Content)))b len Seg a Word). }
assert(E:r=r0).
{ apply(Ya8 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[exact NewDir|split;[|split;[exact Addr|split;[lia|]]]].
*refine(proj2(Yefr s t bs pl rows n bo arr hp top H Top(proj1 Span)_ D B HeadKeep PeerKeep IndexKeep(Kin _ _)(Kin _ _)(Kin _ _)Idx)parts records zones Views);first[exact BsHp|cbn;tauto].
*split;[rewrite Kin by(cbn;tauto);exact Buf|auto].
- intros world item Live b len Seg High p k In.
destruct(Origin world item Live b len Seg High)as[New|(w&old&Was&Segment)].
+pose proof(Fit p k In);unfold YV;lia.
+exact(Cache w old Was b len Segment High p k In).
Qed.
End QzA.
Module Q5o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs Qv1 QzA Q5b QcI Qn7 QgF QnF Qbs Qcq Qf0.
 
Lemma YjE4(s:S)hp bs pl rows n bo arr c lo:Yo s hp ->YbR s bo arr pl rows n bs c ->lo<=w2n pl ->lo<=w2n bo ->w2n bs+80<=w2n bo ->forall a,catalog_read_word s hp bs pl rows n bo arr c a ->lo<=w2n a.
Proof.
intros H Cat Pl Bo Order a R.
pose proof Cat as((_&PlLow&PlEnd&_) & (idx&h0&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoEnd&_) &
(h&log&buf&items&r&Ptr&_&_&_&BufLo&BufHi&Bind&Group&_&Bounds&Name&_&RLow&RReady&_) &_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Row:forall q,List.In q items ->w2n bs+80<=w2n(Yx q)).
{ intros q In;pose proof(proj1 Group q In)as(Ready&Sep).
assert(Seg:YZ q(Yx q)88)by(left;split;reflexivity).
assert(Own:YDn bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))by(unfold YDn,Ybq;right;right;right;right;right;auto).
pose proof(Sep _ _ _ _ Own Seg)as Apart.
unfold YV in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Min;unfold sourceBase in Min;lia. }
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- destruct O as[->| ->];rewrite Yq by lia;lia.
- destruct O as[->| ->];rewrite Yq by lia;lia.
- unfold YB in I;lia.
- pose proof(YtY s hp tab Ready b len Seg)as Head.
enough(w2n bs+80<=w2n(Yx tab))by(unfold YB in I;lia).
destruct Which as[(log1&buf1&xs&G1&B1&In)|[Nm|(d&arrays&Slot& ->)]].
+assert(xs=items)by(exact(YuK s hp hp bs _ xs items B1 Bind(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Row tab In).
+rewrite Name in Nm;injection Nm as E;rewrite<-E;lia.
+destruct(Ybn s bs _ items YaF Bind ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& ((_&X) &_)).
change(Yj s bs 72=Word(Yx peer))in X;rewrite X in Slot;injection Slot as E.
change(Yx(Ymt d arrays))with d;rewrite<-E.
apply Row;rewrite Formula;apply in_or_app;right;now left.
- pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece).
unfold YB in I;lia.
Qed.
 
Lemma YjE5(start s t:S)hp top bs arr:YdW start s bs arr ->Yo s hp ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bs \/w2n arr+128<=w2n a ->memory t a=memory s a) ->YjE0 s t hp top arr.
Proof.
intros(h&world&item&Ptr&Work&Cache&Place&Gap)H Grow D B Name Keep w q Live b len Seg High.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yk3 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Next:YbX t top world item).
{ refine(Yiz s t hp top world item Cache Grow Name D B _).
intros p k a Reg[L R];specialize(Fit p k Reg);apply Keep;[|lia|].
- destruct Reg as[(-> & ->)|Sg];[lia|].
pose proof(YtY s hp item Ready p k Sg);lia.
- destruct Reg as[(-> & ->)|Sg];[left;lia|destruct(Gap p k Sg)as[E|(E&_)];lia]. }
destruct Next as(W1& (_&S1) &_&_&R1).
destruct Live as(W2& (_&S2) &_&_&R2).
rewrite W1 in W2;injection W2 as<-;rewrite S1 in S2;injection S2 as E.
assert(q=item)by exact(Ya8 t top top q item(YaQ t top q R2)
(YaQ t top item R1)(eq_sym E)).
subst q;right;exists world,item;exact(conj Cache Seg).
Qed.
Theorem YjE6(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(hit:word 64->Prop):mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->YdW start s bs arr ->YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~hit a ->memory t a=memory s a) ->
(forall a,hit a ->w2n bo<=w2n a/\w2n a+8<=w2n arr) ->
(forall a,hit a ->~YjDy s hp bs pl rows n bo arr c raw stable a) ->YjDw t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\
forall P,Yuq s bs P ->Yuq t bs P.
Proof.
intros M Order Front Live At Top Span D B Keys Ws Keep Where Miss.
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
assert(PlBs:w2n pl+64<=w2n bs)by(pose proof Cat as((_&_&E&_) &_);exact E).
assert(Raw:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
assert(Hd:forall l a,w2n bo+88<=w2n l ->w2n l+24<=w2n hp ->header_word l a ->w2n YG<=w2n a/\w2n a+8<=w2n hp).
{ intros l a Lo Hi(off&O& ->);destruct O as[->|[->| ->]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Reads:forall a,YjDy s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a).
{ intros a R;enough(w2n YG<=w2n a/\w2n a+8<=w2n hp)by(apply Keep;[tauto|tauto|exact(fun X=>Miss a X R)]).
destruct R as[R|[->|[->|[R|R]]]].
+split;[exact(YjE4 s hp bs pl rows n bo arr c _ H Cat Front ltac:(lia)Order a R)|exact(Yefw s hp bs pl rows n bo arr c H Cat a R)].
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(Hd raw a ltac:(lia)ltac:(lia)R).
+exact(Hd stable a ltac:(lia)ltac:(lia)R). }
split.
2:{ intros P;exact(Yivh s t bs pl rows n bo arr c hp P Cat H D B(fun a R=>Reads a(or_introl(YjDz _ _ _ _ _ _ _ _ c a R)))). }
refine(YjE3 s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order At Top Span D B Keys Reads _).
- refine(YjE5 start s t hp top bs arr Live H(proj1 Span)D B Ws _).
intros a Lo Hi Off;apply Keep;[exact Lo|exact Hi|intro X;pose proof(Where a X);lia].
Qed.
 
Corollary YjE7(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->YdW start s bs arr ->YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YjDw t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\
forall P,Yuq s bs P ->Yuq t bs P.
Proof.
intros M O P L A T Sp D B K W Keep.
refine(YjE6 start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun _=>False)M O P L A T Sp D B K W(fun a X Y _=>Keep a X Y)_ _);intros a[].
Qed.
End Q5o.
Module Q5y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs Qv1 QzA Q5o QgF QnF Qbs Qcq Qf0 Qlo QL6 Q0U Qkj Q3b.
Lemma store_misses(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(dst:word 64):YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bs+80<=w2n bo ->w2n bo<=w2n dst ->w2n dst+8<=w2n arr ->
(forall off,List.In off[40;56;64;72] ->dst<>(bo+n2w off)%w) ->
~header_word raw dst ->~header_word stable dst ->Yuq s bs(fun items=>forall r,List.In r items ->forall b len,YZ r b len ->~YB b len dst) ->
~YjDy s hp bs pl rows n bo arr c raw stable dst.
Proof.
intros(H&Cat&_)Order Lo Hi Slots Raw Stb Rows R.
pose proof Cat as((_&PlLow&PlEnd&_) &_&
(h&log&buf&items&r&Ptr&_&_&_&BufLo&BufHi&Bind&Group&_&Bounds&Name&_&RLow&RReady&_) &_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Peer:forall q,List.In q items ->forall b len,YZ q b len ->~YB b len dst)by(exact(Rows hp items Bind(fun q Q=>proj1(proj1 Group q Q)))).
destruct R as[R|[E|[E|[E|E]]]];[|exact(Slots 40 ltac:(cbn;tauto)E)|exact(Slots 72 ltac:(cbn;tauto)E)|exact(Raw E)|exact(Stb E)].
remember dst as a eqn:Ea.
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- assert(w2n(pl+n2w off)%w=w2n pl+off)by(apply Yq;pose proof(w2n_lt bs);lia);lia.
- refine(Slots off _ eq_refl);destruct O as[->| ->];cbn;tauto.
- unfold YB in I;lia.
- destruct Which as[(log1&buf1&xs&G1&B1&In)|[Nm|(d&arrays&Slot& ->)]].
+assert(xs=items)by(exact(YuK s hp hp bs _ xs items B1 Bind(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Peer tab In b len Seg I).
+rewrite Name in Nm;injection Nm as E.
pose proof(YtY s hp tab Ready b len Seg)as Head.
rewrite<-E in Head;unfold YB in I;lia.
+destruct(Ybn s bs _ items YaF Bind ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& ((_&X) &_)).
change(Yj s bs 72=Word(Yx peer))in X;rewrite X in Slot;injection Slot as E.
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(Q:Ymt d arrays=peer)by(apply(Ya8 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer(proj1(proj1 Group peer In))));exact(eq_sym E)).
rewrite Q in Seg;exact(Peer peer In b len Seg I).
- pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece).
unfold YB in I;lia.
Qed.
Lemma YjE8(l a:word 64):w2n l+24<=dimword 64 ->header_word l a ->w2n l<=w2n a/\w2n a+8<=w2n l+24.
Proof. intros B(off&O& ->);destruct O as[->|[->| ->]];rewrite Yq by lia;lia. Qed.
 
Theorem YjE9(start s t:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r:mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->w2n Yz>=w2n hp ->List.In p(invariant_sites YKs Yb4) ->YdLU p=true ->YdW start s bs arr ->YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->evaluate(p,s)=(r,t) ->Yj t bo 32=Yj s bo 32/\YjDw t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\
forall P,Yuq s bs P ->Yuq t bs P.
Proof.
intros M Order Front Limit In Site Live At Run.
assert(Member:List.In p(filter YdLU(invariant_sites YKs Yb4)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- &Choice).
assert(Small:List.In off[0;8;16;48])by(cbn[YdLT List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as<- <-;cbn;tauto).
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
pose proof Cat as(_& (idx&h&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoArr& (Bo&_) &_) &Ix&_).
destruct(Yefn s t bo off name r Bo Run)as(G&Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fits:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Dst:w2n(bo+n2w off)%w=w2n bo+off)by(cbn in Small;apply Yq;lia).
assert(Raw:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
pose proof(w2n_lt hp)as HpB.
assert(Bound:off<=48)by(cbn in Small;lia).
split.
{ unfold Yj;apply Word;intro E;apply(f_equal w2n)in E;rewrite Dst,Yq in E by lia;cbn in Small;lia. }
refine(YjE6 start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun a=>a=(bo+n2w off)%w)M Order Front Live At ltac:(unfold Yo;rewrite G;exact H)ltac:(lia)D B(fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g(strlit "ws"))G) (fun a _ _ Ne=>Word a Ne)_ _).
- intros a ->;rewrite Dst;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[rewrite Dst;lia|rewrite Dst;lia| | | |].
+intros o O E;apply(f_equal w2n)in E;rewrite Dst,Yq in E by(cbn in O;lia).
cbn in Small,O;lia.
+intro X;pose proof(YjE8 raw _ ltac:(lia)X);lia.
+intro X;pose proof(YjE8 stable _ ltac:(lia)X);lia.
+destruct Ix as(h1&log&buf&items&q&Ptr&_&_&_&_&_&Bind&Group&_).
intros h2 xs Bx Rx x Ix b len Seg I.
assert(xs=items)by(exact(YuK s h2 h1 bs _ xs items Bx Bind Rx(fun q Q=>proj1(proj1 Group q Q)))).
subst xs.
assert(Own:YDn bs pl rows n log bo arr buf bo 72)by(unfold YDn,Ybq,journal_output_regions,YKw;auto 12).
pose proof(proj2(proj1 Group x Ix)_ _ _ _ Own Seg)as Apart.
unfold YV in Apart;unfold YB in I;lia.
Qed.
 
Theorem YjEA(start s t:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(dst:word 64):mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->w2n Yz>=w2n hp ->YdW start s bs arr ->Yo0 s bs bo arr ->YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->YV raw 24 dst 8 ->YV stable 24 dst 8 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall a,a<>dst ->memory t a=memory s a) ->YjDw t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\
forall P,Yuq s bs P ->Yuq t bs P.
Proof.
intros M Order Front Limit Live Sep At Lo Hi Ra Sa G D B Word.
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&_).
assert(Raw:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb);pose proof(w2n_lt hp);pose proof(w2n_lt arr).
refine(YjE6 start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun a=>a=dst)M Order Front Live At ltac:(unfold Yo;rewrite G;exact H)ltac:(lia)D B(fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g(strlit "ws"))G) (fun a _ _ Ne=>Word a Ne)_ _).
- intros a ->;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[lia|lia| | | |].
+intros o O E;apply(f_equal w2n)in E;rewrite Yq in E by(cbn in O;lia);cbn in O;lia.
+intro X;pose proof(YjE8 raw _ ltac:(lia)X);unfold YV in Ra;lia.
+intro X;pose proof(YjE8 stable _ ltac:(lia)X);unfold YV in Sa;lia.
+intros h xs Bx Rx x Ix b len Seg I;pose proof(Sep h xs Bx Rx x Ix b len Seg)as Apart.
unfold YV,Yc6 in Apart;unfold YB in I;lia.
Qed.
End Q5y.
Module Qu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs Qv1 QzA Q5o Q5y QgF Qlo QL6 Q0U Q5m Q5a Qkj Q3b QCE Q4U QNI QYb QCm QSt Q0n Q5n Q1s Q4R QUI QAt Qwa Q5b Q2s QdN Qbu Qbn QaU Q0y Qah Qbe Qco QYt QQS Qan QpD Qbt Qag Qax ProtectedGlobal.
 
Fixpoint YjEB(p:prog 64):list(prog 64):=if YsV p then[]else match p with|Seq a b=>invariant_sites before_leaf a++YjEB b|Dec _ _ _ b=>YjEB b|DecCall _ _ _ _ b=>p::YjEB b|_=>[]end.
Definition YjEC high:prog 64:=panLang.Store(YP5 high)(YVv high).
Definition YjED name(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>negb(bool_decide(f=name))|_=>true end.
Example loop_sites_checked:filter YdKx(YjEB Yb4)=filter YdLU(invariant_sites YKs Yb4)++[YjEC false;YjEC true] /\
forallb(YjED(strlit "clear_account_preserving_balance"))(YjEB Yb4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjEE(root:prog 64)(s:S)(P:S->Prop)p:mapped s ->(forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->before_loop_check p=true ->
(forall q,List.In q(YjEB p) ->YKs q=true ->Yd0 root s P q) ->
(forall q f args,List.In q(YjEB p) ->Yivk f=true ->YN q f args ->YcF root s P q f args) ->spine_ok root s P YsV p.
Proof.
intros M Transfer;induction p;cbn[before_loop_check spine_ok YjEB];lazymatch goal with|-context[if YsV ?q then _ else _]=>destruct(YsV q)eqn:Mark;[intros;exact Logic.I|]end;rewrite Bool.andb_true_iff;intros(Off&Check)Leaf Call;try discriminate Check.
- exact(IHp Check Leaf Call).
- apply Bool.andb_true_iff in Check as(A&B);apply Bool.andb_true_iff in A as(Run&Plain);split.
+refine(YekE root s P Transfer before_leaf p1 _ Yivk _ M Run).
*intros q In L;apply Leaf;[apply in_or_app;now left|].
rewrite forallb_forall in Plain;specialize(Plain q In);unfold Yivl in Plain;now rewrite L in Plain.
*intros;eapply Call;try eassumption;apply in_or_app;now left.
+apply IHp2;[exact B|intros;apply Leaf;auto;apply in_or_app;now right|intros;eapply Call;try eassumption;apply in_or_app;now right].
- apply Bool.andb_true_iff in Check as(A&B);split.
+eapply Call;[now left|exact A|split;reflexivity].
+apply IHp;[exact B|intros;apply Leaf;auto;now right|intros;eapply Call;try eassumption;now right].
Qed.
Lemma YjEF(root:prog 64)(s:S)(P:S->Prop):mapped s ->forall mark p,spine_ok root s P mark p ->spine_ok root s(fun v=>mapped v/\P v)mark p.
Proof.
intros M mark.
assert(Ev:forall p(x:S)r y,mapped x ->evaluate(p,x)=(r,y) ->mapped y).
{ intros p x r y(C&D)E;destruct(evaluate_invariants _ _ _ _ E)as(Da&_&_&_&_&_&Co&_).
split;[rewrite Co;exact C|rewrite Da;exact D]. }
induction p;cbn[spine_ok];lazymatch goal with|-context[if mark ?q then _ else _]=>destruct(mark q);[tauto|]|_=>idtac end;try tauto;try(intros(A&B);split;[|auto]);try auto.
- intros x r y At(Mx&I)E Flow;split;[exact(Ev _ _ _ _ Mx E)|exact(A x r y At I E Flow)].
- intros x b ls rt r y At(Mx&I)Enter E Flow;split;[exact(Ev b(set_locals ls(dec_clock x))r y Mx E)|exact(A x b ls rt r y At I Enter E Flow)].
Qed.
Section Prefix.
Context(start caller:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64).
Definition YJE(u:S):=YdW start u bs arr/\exists hp,w2n hp<=w2n Yz/\
YjDw u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\
Yo0 u bs bo arr/\Yj u bo 32=Word rcs.
Hypothesis Mapped:mapped caller.
Hypothesis Order:w2n bs+80<=w2n bo.
Hypothesis Front:w2n YG<=w2n pl.
Lemma ready_heap(s t:S)hp top:mapped s ->YJE s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YJE t.
Proof.
intros M(Live&h&Lim&At&Rows&Slot)H T Span D B K W Keep.
pose proof At as(Ptr&Cat&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Cat as((_&_&PlBs&_) &_).
destruct(YjE7 start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order Front Live At T Span D B K W Keep)as(Next&Row).
split;[exact(Yivc start s t bs pl rows n bo arr c hp top Cat ltac:(lia)H T(proj1 Span)D B W Keep Live)|].
exists top;split;[exact(proj2 Span)|split;[exact Next|split;[exact(Row _ Rows)|]]].
pose proof(YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At(or_introl(conj eq_refl eq_refl))).
pose proof At as(_&_&_&_&_&_&_&_& (Low&_) &_).
pose proof(Low raw 24(or_introl(conj eq_refl eq_refl))).
unfold Yj in*;rewrite Keep;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YjEG(s t:S):mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YJE s ->YJE t.
Proof.
intros M E D B R;pose proof R as(_&hp&Lim& (H&_) &_).
pose proof(f_equal snd E:globals t=globals s)as G;pose proof(f_equal fst E:memory t=memory s)as W.
refine(ready_heap s t hp hp M R H _(conj(N.le_refl _)Lim)D B _ _ _);unfold Yo;intros;rewrite ?G,?W;auto.
Qed.
Lemma YjEH p args:YN p(strlit "lst_new")args ->YcF Yb4 caller YJE p(strlit "lst_new")args.
Proof.
intros _ u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs&A&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YjEG u en Mu eq_refl eq_refl eq_refl Live)as Re.
pose proof Re as(_&hp&Lim& (H&_) &_).
destruct list_catalog_checks as(Marks&Heap&No&Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
assert(Resume:Y7z r)by(destruct r as[[| | | | | |]|];cbn in Done|-*;tauto).
destruct(YVC _ en v(w2n hp)r(proj1 Mu)Marks Heap No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))E Resume)as(top&Next&Span).
refine(ready_heap en v hp top Mu Re H Next Span D Byte _ _(fun a _ End=>YdL2 en v hp r a Mu H Lim End E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C&B).
exact(Yar _ _ C(_,en)(proj1 Mu)B r v E).
- assert(K:forallb(Qag.entry_ok(strlit "ws")YekG)(functions guestAst) &&keeps_key(strlit "ws")YekG(Yi guestFn_lst_new)=true)by(vm_compute;reflexivity).
apply Bool.andb_true_iff in K as(C&B);exact(Yar _ _ C(_,en)(proj1 Mu)B r v E).
Qed.
Lemma YjEI(s t:S)args b ls sh r:mapped s ->QJ.entry_call s(strlit "udiv_small5")args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->YJE s ->YJE t.
Proof.
intros M Enter Run Ready;pose proof Ready as(_&hp&Lim& (H&_) &_).
pose proof(Yer YdKw YXK division_has_no_guest_stores s _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in*.
assert(Mem:forall a,memory t a=memory s a).
{ intros a;refine(Yg3 b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee s _ _ _ _ _(proj1 M)Enter)r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex X)as Bad;discriminate Bad end. }
assert(Closed:forallb(fun k=>forallb(Qag.entry_ok k YXK)(functions guestAst))
(strlit "heap_ptr"::strlit "ws"::YhC)=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in Closed.
assert(Keys:forall k,List.In k(strlit "heap_ptr"::strlit "ws"::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(Closed k In)as Q.
exact(Yar k YXK Q(b,en)(proj1 M)(YAn k YXK Q s _ _ _ _ _(proj1 M)Enter eq_refl)r t Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(ready_heap s t hp hp M Ready H _(conj(N.le_refl _)Lim)Dom Byte(fun k In=>Keys k(or_intror(or_intror In)))
(Keys _(or_intror(or_introl eq_refl))) (fun a _ _=>Mem a)).
unfold Yo;rewrite Keys by(now left);exact H.
Qed.
Hypothesis Scratch:Yb5 caller Yc9 Yc8 YG.
Lemma YjEJ p args:YN p(strlit "encode_receipt")args ->YcF Yb4 caller YJE p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs&A&L&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb4 caller(Yi guestFn_encode_receipt)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Done;subst tag;exfalso;exact(YdX5 u args ls rt err v(proj1 Mu)Enter E). }
pose proof(YjEG u en Mu eq_refl eq_refl eq_refl Live)as Ready.
pose proof Ready as(_&hp&Lim& (H&_) &_).
destruct encoder_catalog_checks as(Marks&Heap&No&Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct(YVC _ en v(w2n hp)_(proj1 Mu)Marks Heap No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))E Logic.I)as(top&Next&Span).
refine(ready_heap en v hp top Mu Ready H Next Span D Byte _ _(YdWt en v hp _ _ _ rv Mu H Lim(YdXC caller Mapped en Re Scratch)E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C&B).
exact(Yar _ _ C(_,en)(proj1 Mu)B _ v E).
- pose proof encoder_cache_key as K;apply Bool.andb_true_iff in K as(C&B).
exact(Yar _ _ C(_,en)(proj1 Mu)B _ v E).
Qed.
 
Definition YjEK:=forall high u,reached Yb4 caller(YjEC high)u ->exists j,Ya u(strlit "index")(n2w j) /\w2n rcs+16*j+16<=w2n arr/\
w2n rcs+16*j+16<=w2n raw/\w2n rcs+16*j+16<=w2n stable.
Hypothesis Array:w2n bo+88<=w2n rcs.
Hypothesis Sites:YjEK.
Lemma YjEL high:Yd0 Yb4 caller YJE(YjEC high).
Proof.
intros u r t At Live Run Flow.
destruct(Sites high u At)as(j&Id&Ja&Jr&Js).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
assert(Member:List.In(YP5 high,YVv high)YdVV)by(destruct high;unfold YVv;cbn[YdVV List.In];auto).
unfold YjEC in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(YP5 high))as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;exact Live].
destruct(eval u(YVv high))as[v|]eqn:E;[|injection Run as _<-;exact Live].
destruct(YdVX caller u _ _ v(proj1 Mapped)At Member E)as[q ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|exact Live].
destruct Live as(Cache&hp&Lim&V&Rows&Slot).
pose proof V as(H&Cat&_).
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&BoArr& (Bo&_) &_) &_).
destruct(YhrO high u j dst Id A)as(owner&ptr&Bu&Field&Addr).
rewrite Bo in Bu;injection Bu as<-;rewrite Slot in Field;injection Field as<-.
pose proof(w2n_lt arr).
assert(Dst:w2n dst=w2n rcs+(16*j+(if high then 8 else 0)))by(rewrite Addr;apply Yq;destruct high;lia).
match goal with|-YJE ?fin=>set(t:=fin)in*end.
assert(Word:forall a,a<>dst ->memory t a=memory u a).
{ intros a Ne;unfold t;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(Range:w2n bo+88<=w2n dst/\w2n dst+8<=w2n arr)by(destruct high;lia).
destruct(YjEA start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap dst
Mu Order Front ltac:(lia)Cache Rows V ltac:(lia)ltac:(lia)ltac:(unfold YV;destruct high;lia)ltac:(unfold YV;destruct high;lia)eq_refl eq_refl eq_refl Word)as(Next&Row).
split.
- refine(YivV start u t bs pl rows n bo arr c hp hp Cat H H(N.le_refl _)Rows Order ltac:(lia)eq_refl eq_refl eq_refl _ Cache).
intros a _ Out;apply Word;intros ->;lia.
- exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|]]].
unfold Yj in*;rewrite Word;[exact Slot|].
intro X;apply(f_equal w2n)in X;rewrite Yq in X by lia;lia.
Qed.
Lemma YjEM p:List.In p(invariant_sites YKs Yb4) ->YdLU p=true ->Yd0 Yb4 caller YJE p.
Proof.
intros In Store u r t At Live Run Flow;pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
destruct Live as(Cache&hp&Lim&V&Rows&Slot).
pose proof V as(H&Cat&_).
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&BoArr&_) &_).
destruct(YjE9 start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r
Mu Order Front ltac:(lia)In Store Cache V Run)as(Cell&Next&Row).
split;[exact(Yivf start u t bo arr pl rows n bs c p r In Store Cat Order BoArr Run Cache)|].
exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|now rewrite Cell]]].
Qed.
 
End Prefix.
 
End Qu3.
Module Q4q.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qar QY QT QFQ QU QZ QaD QTX QQ QQ2 Qab Qbs QJ Qb9 Q3q Q30 QWp Qi5 QEY QaI QTW QN Qas QmR QaQ Qae Qea QlH QcpT QeI Qac Qah Qaq Q0V Qcp QaW Qbh Qwq QME Q8P QtF QMM QKZ QFt QCI QbLn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation js:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Definition YjEN {F}(t:state 64 F)tx key:=exists hp r,Yo t hp/\Yj t tx 16=Word(Yx r) /\
YaP t hp r/\YIZ hp r key.
Theorem YjEO {F}(s t:state 64 F)bo saved ret key bs tx:mapped s ->Yikz s bo ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yj6R s bs tx key ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Y5N bo saved s ->YjEN t tx key ->Y5N bo saved t/\Yj6T t bs tx key.
Proof.
intros M Pack Bg Tg(Ix&Floor&Links&_)Run Live Query.
pose proof Pack as(base&pl&rows&n&arr&other&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
split.
- refine(Yil5 s t bo saved ret M Pack _ Run Live).
intros b x B X;rewrite Bg in B;injection B as<-;rewrite Tg in X;injection X as<-.
exact(conj Ix(conj Floor Links)).
- destruct(Yfus s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret
M Tables Ix Floor Links Order Key Before After J Cap Run)as(Final&Reads&New&Linked&_).
destruct Final as(_&_&_&_&_&_&_&_&_&_&_&_&NewB&NewT&_).
exact(conj NewB(conj NewT(conj Reads(conj New(conj Linked Query))))).
Qed.
Definition YjEP {F}(entry:state 64 F)bo saved:=exists bs tx key,Yj6Y entry bs tx key/\
forall u v value,reached commit entry clear_storage u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->Y5N bo saved u ->Yikz u bo ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->Yj6R u bs tx key ->YjEN v tx key.
End Q4q.
Module Qcqy.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import QaA QY QjS QZ Qah Qb9 Q4q QWp Qbh QaI QTW Qb34 QN Qaq Qas QaQ Qae QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition account_row:=Build_record_table 16 20 24 32.
Lemma YjEQ {F}(s t:state 64 F)tx key:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YjEN s tx key ->YjEN t tx key.
Proof.
intros D M B(hp&r&H&Slot&Row&Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
exists hp,r;split;[unfold Yo;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[unfold Yj;now rewrite Mem|exact(conj(YhF s t hp r Mem M B Row)Q)].
Qed.
 
Lemma YjER {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key(region:word 64->N->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r,Yj s tx 16=Word(Yx r) ->Ybd s hp r ->Yaw owns r ->(forall b n c k,YZ r b n ->region c k ->YV b n c k)) ->Yj t tx 16=Yj s tx 16 ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,region c k ->YV b len c k) ->YB b len a ->memory t a=memory s a) ->YjEN s tx key ->YjEN t tx key.
Proof.
intros owns Tables Ptr Stop Grow Domain Byte Apart Field Write(h&r&H&Slot&Row&Q).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop,r;split;[exact Stop|split;[now rewrite Field|split;[|exact(Yf2l hp stop r key Q Grow)]]].
apply(YqF t hp stop r Grow).
refine(Yeq s t hp r Row Domain Byte _).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
account_row _ Tables ltac:(right;left;reflexivity)Slot)as(top&actual&Top&_&Id&_&Ready&Sep).
assert(Eq:actual=r)by exact(Ya8 s top hp actual r Ready(proj1 Row)Id).
subst actual.
intros b len a Seg Cell.
pose proof Row as((Base&Width&Wide&Contents) &_).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&End).
refine(Write b len a Low Len End _ Cell).
intros d l D;exact(Apart r Slot(proj1 Row)Sep _ _ _ _ Seg D).
Qed.
Lemma YjES {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key base size:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first base size ->w2n base+size<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+size<=w2n a) ->memory t a=memory s a) ->YjEN s tx key ->YjEN t tx key.
Proof.
intros R H N Grow D B Own Low W.
refine(YjER s t bs pl rows n bo arr tx log builder msg fence first hp stop key(fun c l=>c=base/\l=size)R H N Grow D B _ _ _).
- intros r _ _ Apart b len c k Seg[-> ->].
pose proof(Apart _ _ _ _ Own Seg)as Sep;unfold YV in*;tauto.
- pose proof R as(top&_&_&_&P&_&_&_&Tx&Fence&Msg&First&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a _ _ Top Sep Cell.
specialize(Sep base size(conj eq_refl eq_refl)).
unfold YB in Cell;unfold YV in Sep;apply W;lia.
Qed.
Lemma YjET {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key spec row:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->List.In spec tx_rows ->spec<>account_row ->Yj s tx(record_offset spec)=Word(Yx row) ->Ybd s hp row ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->Yaw(fun c k=>c=b/\k=len)row ->YB b len a ->memory t a=memory s a) ->YjEN s tx key ->YjEN t tx key.
Proof.
intros R H N Grow D B I Ne Slot Ready W.
refine(YjER s t bs pl rows n bo arr tx log builder msg fence first hp stop key(YZ row)R H N Grow D B _ _ _).
- intros r Field Live _;exact(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec account_row row r R H I ltac:(right;left;reflexivity)Ne Slot Ready Field Live).
- destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec _ R I Slot)as(top&actual&_&_&Id&_&A&Apart).
assert(Eq:actual=row)by exact(Ya8 s top hp actual row A Ready Id);subst actual.
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lo&_&Hi).
unfold Yj;refine(W tx 72 _ Lo ltac:(lia)Hi _ _).
+intros b l c k[-> ->]Seg;exact(Apart _ _ _ _ Own Seg).
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b l a Lo Len Top Sep Cell;refine(W b l a Lo Len Top _ Cell).
intros x n0 c k[-> ->]Seg;exact(Sep c k Seg).
Qed.
End Qcqy.
Module Qcqz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QT QSL QaD QQ Qab QJ Qah Qcqy Q4q Qkt Qb00 Ql5 QaI QCw QTW QN QaQ Qae QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation table_set:=(Yi guestFn_htab_set).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YjEU {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YjEN s tx addr ->YjEN t tx addr.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Seed.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_&_&_&_&_&_&_&Bounds).
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yecw clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&_&_&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YjEQ s t tx addr Early D B Seed).
- unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YyY inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Inside:YjEN inside tx addr).
{ refine(YjES s inside bs pl rows n bo arr tx log builder msg fence first h stop addr log YJ
Layout Ptr Stop(proj1 Span)Domain Byte _ After _ Seed).
- left;left;right;right;right;left;right;split;reflexivity.
- intros a Low Away;exact(Writes a(or_introl Low)ltac:(lia)). }
apply(YjEQ last t tx addr(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)).
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as C.
assert(Hlast:Yo last next).
{ unfold Yo;rewrite(delete_global_read inside last(strlit "heap_ptr")v
ltac:(right;right;left;reflexivity)C Eval);exact Next. }
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(YjET inside last bs pl rows n bo arr tx log builder msg fence first next next addr storage_outer_row row
Live Next Hlast(N.le_refl _)D B ltac:(right;right;right;left;reflexivity)ltac:(discriminate)AtField Ready _ Inside).
intros b len a Low Len Top ApartCell WordCell.
exact(YvN inside last row next v Ready C Table Eval a(Yd4z row b len a ApartCell WordCell)).
Qed.
End Qcqz.
Module Qcr0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qb09 QQ Qab QJ Qcqy Q4q Qcn Qoy QaI QTW QN Qas QaQ Qae QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation table_set:=(Yi guestFn_htab_set).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YjEV {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YjEN s tx addr ->YjEN t tx addr.
Proof.
intros Map Layout Visit Run Seed.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y07 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Yhw table_set s t(w2n h)ret(proj1(path_mapped _ _ _ _ Map Visit))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Ptr(conj(N.le_refl _)Hi)))Run)as(stop&Next&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YjET s t bs pl rows n bo arr tx log builder msg fence first h stop addr storage_mark_row row
Layout Ptr Next Grow D B ltac:(right;right;left;reflexivity)ltac:(discriminate)Field Ready _ Seed).
intros b len a Low Len Top Sep Cell.
exact(Ykr s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run b len a Low Len Top((proj1(Yfk _ _))Sep _ _(conj eq_refl eq_refl))Cell).
Qed.
End Qcr0.
Module Q4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgJ Qbe Qar QY QT Qag QSL QbLh Qcdp Qax QdI Qair QaD QQ Qa6 Qdu Qfb Qab QdT QHS Qaf Qao QacO QJ QeI Qac Qah Qcqy Qcqz Q4q QMM Qcr0 QaI QN Qaz QbLm Qbv Qae Qea Qam QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Abbreviation sk_make:= (Yi guestFn_sk_make).
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaG Y9I in_clear)(functions guestAst)=true/\
reached_prefix_check Y9I in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Theorem YjEW {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->w2n(YE bs)+64<=w2n bo ->w2n log+YJ<=w2n bo ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YjEN en tx addr ->YjEN t tx addr.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 Seed.
set(buf:=YE bs)in*.
destruct(Yfur en t ret(proj1 Map)Run0)as[Early|(caller&z0&last&value&At&Seen0&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run0)as(D&_&B&_);exact(YjEQ en t tx addr Early D B Seed).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_&_&ClosedSk&RootSk).
exact(eq_trans(proj2(Yal _ _ ClosedSk _ _ _ _(proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>YjEN z tx addr).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v)by(intros u v;exact(YjEQ u v tx addr)).
destruct clear_prefix_checked as(Closed&Check).
assert(Prefix:P caller).
{ refine(Ydci clear_storage en P Same Map Y9I in_clear clear_prefix_leaf clear_prefix_call
clear_storage en YIr caller _ _ Closed Check(reached_root _ _)Seed At eq_refl).
- intros p Good u out v Seen Live Run _;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);refine(Same u v _ D B Live).
exact(Ydq _(@YbV F 10)p Good u v out(YP _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YP _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ D B Live).
exact(@YbV F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcD u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv& ->).
pose proof(Yaj u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(Yfuh en u p(strlit "htab_set")args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(YzR u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
exact(YjEV en z v bs pl rows n bo arr tx log builder msg fence first rv addr Map Rz AtBody Run(Same u z eq_refl eq_refl eq_refl Live)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcD u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv& ->).
pose proof(Yaj u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjw z v buf rv Code(Key z AtBody)ltac:(pose proof(w2n_lt bo);lia)Run)as(Names&Words).
pose proof(proj1(Yfuh en u p(strlit "sk_make")args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
pose proof Tables as(hp&old&fresh&warm&Ptr&_).
assert(Next:Yo v hp)by(unfold Yo;rewrite Names;exact Ptr).
refine(YjES u v bs pl rows n bo arr tx log builder msg fence first hp hp addr buf 64
Tables Ptr Next(N.le_refl _)D B _(proj2 Order)_ Live).
*left;apply active_key_region.
*intros a _ Bounds;apply Words;lia. }
destruct(Yfuh en caller YIr(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity)eq_refl)as(Tables&_&_&_&Whole&_).
assert(TablesZ:R z0)by exact(YzR caller z0 bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Tables).
assert(Outer:Yj z0 tx 32=Yj en tx 32).
{ change(Yj(Yl z0)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z0 clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
apply(Same last t(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
exact(YjEU en z0 last bs pl rows n bo arr tx log builder msg fence first value addr
Map TablesZ Ts Outer Before After J C Seen0 Eval(Same caller z0(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Prefix)).
Qed.
Lemma YjEX {F}(entry:state 64 F)bo saved:mapped entry ->(exists bs tx key,Yj6Y entry bs tx key) ->YjEP entry bo saved.
Proof.
intros M(bs&tx&key&Inputs).
exists bs,tx,key;split;[exact Inputs|].
intros u v value Visit Eval Live(base&pl&rows&n&arr&other&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer)Bg Tg(Ix&Floor&Links&Resident).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
exact(YjEW u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value key(path_mapped _ _ _ _ M Visit)Tables Ix Floor Links Order Key Before After J Cap Buffer Gap Eval Resident).
Qed.
End Q4V.
Module Q5c.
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
Import alignment.
Import QagP QagQ Qbe QaB Qaai QU Qpj QQ Qab QJ Qac Qfc QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YjEY {F} root(start b fin:state 64 F)hp rv key:Ya b(strlit "addr")key ->mapped start ->reached root start Yd4b b ->Yo b hp ->w2n hp<=w2n Yz ->evaluate(Yd4b,b)=(Some(panSem.Return rv),fin) ->exists mid post,reached root start YwT mid/\
evaluate(YwT,mid)=(Some(panSem.Return rv),post) /\Yl fin=Yl post/\clock fin=clock post/\
YdVr b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\
memaddrs mid=memaddrs b/\be mid=be b/\Ya mid(strlit "addr")key.
Proof.
intros Addr M Next H Hi Rest.
destruct(YaD YY1 YV6 b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdVt b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached root start YV6 u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YSR _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwT st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached root start YwT mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd4d st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdVr b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|].
split;[rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu|].
assert(AddrU:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(YlD(strlit "addr")YY1 eq_refl _ _ _ Copy I);exact Addr. }
unfold Ya;rewrite(YlD(strlit "addr")(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))eq_refl _ _ _ StoreRun I).
unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact AddrU.
Qed.
End Q5c.
Module Q5d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbI Q1O QSa Qb6 QZl QT QU Qav Qan Qaj Qmj Qd6 QQ QbS Qc5 Qab Qai QOQ QJ Qgl Qfc QnS Qaa QaI QaR QN Qqq QG QK9 QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YjEZ input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Y7 en bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Y7 z bs tx msg fence first owns/\ frozen owns bs en z.
Proof.
intros D start Root U P Time Sponge Seed BsR TxR MsgR P88 RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yi guestFn_get_account)en)as Visit.
destruct(Yd9T input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite Yv1 in Visit,Run,Root.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_layout input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YnK en e _ _ _ _ eq_refl Tk)
(YnK en e _ _ _ _ eq_refl Bk)K(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)owns(YuU en e bs tx msg fence first owns eq_refl Seed)BsR TxR MsgR P88)as(Ry&Slot&Frozen).
pose proof Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygax start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qav.Yae _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
split.
2:{ intros a Tr;rewrite(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(proj1 Tr))
(tracked_below y bs tx msg fence first owns hp a Slot Ptr Tr)).
exact(Frozen a Tr). }
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YZM y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_ owns Slot).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YIi y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Q5d.
Module Qcr1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QaA QbI Q1O QSa Qbbb QY QT QU Qav Qan QZ Qaj QOL Qmj Qd6 QQ QbS Qc5 Qab Qai QOQ QJ Qgl Qfc QnS Qaa QaI QNe QN Qaq Qqq QG QaQ Qae QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjEa(s:S)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->w2n bs<=w2n bo ->YB bo 72(bo+n2w 32)%w/\ w2n bs<=w2n(bo+n2w 32)%w/\ w2n(bo+n2w 32)%w+8<=w2n hp.
Proof.
intros R H Gap.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)by(left;left;right;right;right;left;left;right;left;auto).
destruct R as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(proj2(proj2(Bounds bo 72 Own)))as Fit.
assert(Pos:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
unfold YB;lia.
Qed.
Theorem YjEb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs<=w2n bo ->Yao t bs pl rows n bo arr tx log builder msg fence first/\ Yj t bo 32=Yj s bo 32.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof RM as(h&_&_&_&Ptr&_).
pose proof(proj1(YjEa s _ _ _ _ _ _ _ _ _ _ _ _ h RM Ptr Gap))as Cell.
refine(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(fun st=>Yj st bo 32=Yj s bo 32)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run eq_refl).
- intros x y R E I;exact(eq_trans(f_equal(fun st:S=>Yj st bo 32)E)I).
- intros x y addr R T Mx _ A Mark I.
exact(eq_trans(Yfa8 x y bs tx msg fence first owns(Build_record_table 8 20 24 32) "addr" addr R(or_introl eq_refl)Mx A Mark bo 72 _ Own Cell)I).
- intros x y addr v R T Mx _ _ Mark I.
exact(eq_trans(Yfa9 x y bs tx msg fence first owns v R Mx Mark bo 72 _ Own Cell)I).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
pose proof(YjEa x _ _ _ _ _ _ _ _ _ _ _ _ hp Rm H Gap)as(_&Lo&HiWord).
exact(eq_trans(Keep(bo+n2w 32)%w ltac:(lia)ltac:(lia))I).
Qed.
Theorem YjEc input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yao z bs pl rows n bo arr tx log builder msg fence first/\ Yj z bo 32=Yj en bo 32.
Proof.
intros D start Root U P Time Sponge Gap RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yi guestFn_get_account)en)as Visit.
destruct(Yd9T input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite Yv1 in Visit,Run,Root.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(YjEb input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YnK en e _ _ _ _ eq_refl Tk)
(YnK en e _ _ _ _ eq_refl Bk)K(Ycm en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Gap)as(Ry&Slot).
pose proof Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygax start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret
M0(Qav.Yae _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
split.
2:{ pose proof(YjEa y _ _ _ _ _ _ _ _ _ _ _ _ hp Ry Ptr Gap)as(_&Lo&HiWord).
exact(eq_trans(fresh_low _ _ _ _ Out(bo+n2w 32)%w ltac:(lia)ltac:(lia))Slot). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YqZ y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YIi y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Qcr1.
Module Q4O.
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
Import alignment.
Import Qar QY QT QU Qan QSw Qai Qaf QJ QeI Qac Qah Q8P QM6 QM7 QMM Q3q QcpX Qwq Qcr1 QN QG Qea QlH.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Definition YjEd {F}(s:state 64 F)key:=Yj6O s key/\Yil4 s.
Lemma YjEe {F}(u s:state 64 F)key:Yl s=Yl u ->YjEd u key ->YjEd s key.
Proof.
intros Frame((bs&tx&B&T&Ix&Mode) &Fields).
assert(G:globals s=globals u)by exact(f_equal(@globals 64 F)Frame).
split.
- exists bs,tx;rewrite G;refine(conj B(conj T(conj(YdO u s bs tx Frame Ix)_))).
destruct Mode as[Low|(m&f&a&Al&owns&R&Own)];[now left|right].
exists m,f,a;split;[exact Al|exists owns;exact(conj(Yhg u s bs tx m f a owns Frame R)Own)].
- intros b x Bg Tg;rewrite G in Bg,Tg.
destruct(Fields b x Bg Tg)as(I&L&Rows).
split;[exact(YdO u s b x Frame I)|split].
+apply(YhK u s x L);intros;unfold Yj;rewrite(f_equal(@memory 64 F)Frame:memory s=memory u);reflexivity.
+intros spec InRow;exact(YBi u s x spec(f_equal(@Yy F)Frame)
(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)(Rows spec InRow)).
Qed.
Theorem YjEf input ctxt s0 k lower bo word s t rv addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start lookup_body s ->evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y5N bo word s ->Ya s(strlit "addr")addr ->YjEd s addr ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n bs/\w2n bs<=w2n bo) ->Y5N bo word t/\Yj6a t addr.
Proof.
intros D start U P Root Run Time(Group&Slot)Addr(Read&Fields)Bounds.
pose proof Group as(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Journal&Tables).
pose proof(Yikl s t lookup_body _ log(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)eq_refl Run Journal)as Kept.
pose proof Tables as(hp&old&fresh&warm&Ptr&A&Cap&Pos&X&Y&Z&Top&Bs&Ts&_).
destruct(Bounds bs Bs)as(Front&Gap).
destruct(Yj6P s bo addr bs tx Group Read Bs Ts)as(Tk&Bk).
assert(Seed:Yj6W s bs tx addr).
{ refine(conj Bs(conj Ts(conj Addr(conj Fields _)))).
destruct Read as(b&x&B&T&_&Mode).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct Mode as[Low|Reg];[left;lia|now right]. }
destruct(Yj6g input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr
D Root U P Time Front(Yj6X s bo bs tx addr Group Seed)Tables Tk Bk Addr Run)as(End&After).
split.
- split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Kept End)|].
exact(eq_trans(proj2(YjEc input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr
D Root U P Time Front Gap Tables Tk Bk Addr Run))Slot).
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx;exact(conj B(conj T After)).
Qed.
End Q4O.
Module Q3R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbE9 Qbp QaT Qeq QJ Qah QQP Q3J Qa4 QN SiteTracker QAm Qkj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import List.
Import ListNotations.
Definition sender_credit:=Yiko[sender_operand;YilA "gra"].
Definition YjEg:=Yiko[Yil9;YilA "tf"].
Fixpoint pair_after_bindings(p:prog 64):option(prog 64*prog 64):=match p with|Dec _ _ _ q=>pair_after_bindings q|DecCall _ _ f _ q=>if Yiks f then pair_after_bindings q else None|Seq a(Seq b rest)=>match collect_sites Yikp rest with nil=>Some(a,b)|_=>None end|_=>None end.
Local Example receipt_pair:pair_after_bindings Yeu=Some(sender_credit,YjEg).
Proof. vm_compute;reflexivity. Qed.
End Q3R.
Module Q5e.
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
Import alignment.
Import QiA QY QT QU QaP QA0 QbS QJ Qac Qah QQP Q8P QHh Q3R QcH0 Q4O Qwq QR0 Qbm Qa4 QN SiteTracker Qam Qkj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation lookup_body:=(Yi guestFn_get_account).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import SourceSemantics Parameters.
Import HostMemory.
Lemma YjEh {F}(s:state 64 F)bo key:Yikm s bo ->Yil4 s ->credit_address s key ->YjEd s key.
Proof.
intros(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&_&_&_&_&_&_&_&_&_&_&_&_&_&B&T&_)Fields Addr.
split;[|exact Fields].
exists bs,tx;exact(conj B(conj T(conj(proj1(Fields bs tx B T))(Addr bs tx B T)))).
Qed.
Import QXp.
End Q5e.
Module Qcr2.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qar QY QT QFt QU QQ Qab QJ Qah Q4V Q4q QMM QME Q3q Q30 QXp Qwq QKZ QiI QN QaQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation js:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
End Qcr2.
Module Qcr3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QZk Qb6 QXe Qar QY QT QFQ QFt QU QaD QQ QQ2 Qab Qbs QJ QeI Qac Qb9 QME Q3q Q30 QXp Qwq QgF QiI Qi5 Q0V QaI QTW QN Qaq Qas QmR Qaz QaQ Qae QaW Qcp.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Opaque evaluate Yh guestAst.
End Qcr3.
Module Q4W.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QY QT QU QQ Qab QJ QMM QME Q3q Q30 Qcr2 QXp Qcr3 Qaa QN QaQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation js:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
End Q4W.
Module Qcr4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QZk QCu Qb6 QY QT QSL Qb09 QaD QgU QQ QgH Qa9 QQ2 Qab Qbs QJ QeI Qac Qb9 QiI Qb89 Qoy Qb00 QaI QaR QTW Qaq Qas QaQ Qae Qea Qbq QlH QaW Qcp Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation table_set:=(Yi guestFn_htab_set).
Local Abbreviation journal_del:=(Yi guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
End Qcr4.
Module Qcr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QbXY QCu QY QT Qag QSL QbLh Qcdp Qax QdI QaD QQ Qa6 Qdu Qfb QdT QHS Qaf Qao QacO QJ QeI Qac Qah Qcr4 QaI QaR QN Qaq Qaz QbLm Qbv QK9 Qea Qam QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Abbreviation sk_make:= (Yi guestFn_sk_make).
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaG Y9I in_clear)(functions guestAst)=true/\
reached_prefix_check Y9I in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
End Qcr5.
Module Q5f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qar QT QQ Qab Q4W QXp Qcr5 Qwq QgF QiI QaI QN Qaq Qaz QaQ.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Opaque evaluate Yh guestAst.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
End Q5f.
Module Qcr6.
 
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
Import Qjh QaA QHV Qb6 QZl QT QU Qan QgB QbS Qxn Qai QJ Qgl QcOi QnS Qaa Qbh QaI QaR QN QG Qbo QxJ QdX QuA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDt s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X(YdN start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O(YdN start)s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yd6 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Yf5 s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(YdN start)input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O(YdN start)s t).
{ refine(YMa input ctxt initial k(Yi guestFn_get_account)s s t ret(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\frozen O(YdN start)s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O(YdN start)s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Ytw u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u(YdN start)bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcr6.
Module Q4H.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import QaA QZk Qb6 QXe Qar QY QT QFQ QFt QU QaD QQ QQ2 Qab Qbs QJ QeI Qac Qb9 QME Q3q Q30 QXp Qwq QgF QiI Qi5 Q0V QaI QTW QN Qaq Qas QmR Qaz QaQ Qae QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Qaf Q5c QM7 Qfc Qbm Qbo Qam QxJ Qad Q1O QSa QZl Qav Qan Qaj Qmj Qd6 Qc5 Qai QOQ Qgl QnS Qaa QaR Qqq QG QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 SiteTracker Qkj Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX.
Import QEG QWp Qjh Qbh Qxn QHS QZ.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation commit_body:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation credit_body:= (Yi guestFn_create_ether).
Local Abbreviation lookup_body:= (Yi guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.
 
Definition kept_word(start:S)(log bs b p:word 64):=
(w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b) \/
(w2n p+8<=w2n bs/\QuA.YdN start p).
Definition YjEi(start:S)(log:word 64)(s t:S)bs tx msg fence first:=forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\
forall b len p,X b len ->YB b len p ->kept_word start log bs b p ->memory t p=memory s p.
Lemma kept_trans start log(s x t:S)bs tx msg fence first:YjEi start log s x bs tx msg fence first ->YjEi start log x t bs tx msg fence first ->YjEi start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rx&Ka);destruct(B X Rx)as(Rt&Kb).
split;[exact Rt|intros b len p I W K;exact(eq_trans(Kb b len p I W K)(Ka b len p I W K))].
Qed.
Lemma kept_data start log(s t:S)bs tx msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YjEi start log s t bs tx msg fence first.
Proof.
intros D A B X R;split;[exact(YSB s t bs tx msg fence first X R D A B)|].
now rewrite(f_equal fst D:memory t=memory s).
Qed.
Lemma YjEj start log(s t:S)bs tx msg fence first:history_relocation_step log s t bs tx msg fence first ->Qcqa.history_relocation_step log s t bs tx msg fence first ->YjEi start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rt&Hi);destruct(B X R)as(_&Lo).
split;[exact Rt|intros b len p I W[K|(K&_)]].
- exact(Hi b len I K p W).
- exact(Lo b len I Logic.I p(conj W K)).
Qed.
 
Theorem YjEk(start en s t:S)bs pl rows n bo arr tx log builder msg fence first ret key:mapped en ->reached commit en jset s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yj6T s bs tx key ->Ya s(strlit "key")key ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
YjEi start log s t bs tx msg fence first.
Proof.
intros Map Visit Tables(Bg&Tg&Reads&Floor&Links&h0&r0&H0&Old&OldRow&Resident)K0 Before After Log Cap Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&arg&value&_&Field&T&K&V).
unfold Ya in K0,K;rewrite K0 in K;injection K as<-.
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K0 V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
set(R:=fun st:S=>Yao st bs pl rows n bo arr tx log builder msg fence first).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
account_row tab Tables Member Field)as(h&row&H&_&Address&_&Ready&Apart).
unfold Yo in H,Ptr,H0;rewrite Ptr in H,H0;injection H as<-;injection H0 as<-;subst tab.
rewrite Field in Old;injection Old as Same.
assert(Chosen:r0=row)by exact(Ya8 s hp hp r0 row(proj1 OldRow)Ready(eq_sym Same)).
subst r0.
assert(Carry:Ybd z stop row).
{ refine(YedT s z hp stop log row Ready _(proj1 Span)Domain Byte Write).
intros x len b n0[-> ->]Seg;exact(Apart _ _ _ _ Own Seg). }
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
unfold Yo in Stop,H;rewrite Stop in H;injection H as<-.
rewrite Slot in Current;injection Current as Adr.
assert(Eq:current=row)by exact(Ya8 z stop stop current row(proj1 Linked)Carry(eq_sym Adr)).
subst current;exact Linked. }
pose proof(Yf2l hp stop row key Resident(proj1 Span))as Query.
assert(Q:Yf2p z(Yx row)key)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
assert(Step:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\
forall b len p,X b len ->YB b len p ->kept_word start log bs b p ->memory t p=memory s p).
{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X Tables RX)as Group.
assert(GroupZ:Y7 z bs tx msg fence first O).
{ refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ O Group)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)key value rv
O BsR TxR MsgR MapZ GroupZ Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YuU last t bs tx msg fence first X End(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post))|].
intros b len p I W Zone.
rewrite(f_equal(fun u:S=>memory u p)End:memory t p=memory last p),(Keep b len p(or_intror I)W).
pose proof RX as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;destruct(Bounds b len I)as(_&_&Fit).
apply Write;[left;unfold YB in W;lia|].
unfold YB in W;destruct Zone as[(Hi&_)|(Lo&_)];lia. }
split;[exact(proj1(Step _ Tables))|exact Step].
Qed.
Lemma YjEl input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key(O:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start lookup_body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(lookup_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->QuA.frozen O(QuA.YdN start)s t.
Proof.
intros D start Visit U P Run Time Sponge TxKey BlockKey Ka RM Tables BsR TxR MsgR P88.
set(low:=QuA.YdN start).
set(Q:=fun u:S=>Yao u bs pl rows n bo arr tx log builder msg fence first/\
Y7 u bs tx msg fence first O/\QuA.frozen O low s u).
enough(Pair:Q t)by exact(proj2(proj2 Pair)).
refine(YMa input ctxt initial k lookup_body s s t ret Q
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(YuU u v bs tx msg fence first O E A)(QuA.frozen_frame O low s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&X&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Ytw u v _ _ _ _ _ _ hp next A Fr)|].
intros a W;rewrite(table_older_words _ _ _ _ Fr a(QuA.tracked_below u low bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)W));exact(Fz a W).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
destruct(QuA.resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia)Sponge key(YnK s en tx 8 20 key Fr TxKey)
(YnK s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))).
Qed.
Theorem kept_lookup input ctxt s0 k lower bo s t rv addr bs pl rows n arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start lookup_body s ->evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "addr")addr ->YjEd s addr ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YjEi start log s t bs tx msg fence first.
Proof.
intros D start U P Root Run Time Addr(Read&_)Sponge Before J RM.
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Group:Yikm s bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;auto).
destruct(Yj6P s bo addr bs tx Group Read Bs Ts)as(Tk&Bk).
assert(Step:YjEi start log s t bs tx msg fence first).
{ intros X RX;set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(YjEZ input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Time Sponge Tables BsR TxR MsgR P88 RM Tk Bk Addr Run)as(Final&Hi).
pose proof(YjEl input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Run Time Sponge Tk Bk Addr RM Tables BsR TxR MsgR P88)as Lo.
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Final)|].
intros b len p I W[(High&_)|(_&Low)].
- apply Hi;split;[unfold YB in W;lia|exists b,len;exact(conj(or_intror I)W)].
- apply Lo;split;[exact Low|exists b,len;exact(conj(or_intror I)W)]. }
exact(conj(proj1(Step base RM))Step).
Qed.
 
Theorem YjEm(start entry t:S)bo saved key bs pl rows n arr tx log buf msg fence first ret:mapped entry ->Ya entry(strlit "addr")key ->Y5N bo saved entry ->
(exists b x k,Yj6Y entry b x k) ->
(forall p s w,reached commit entry p s ->Y5N bo w s ->Yikz s bo) ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yao entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(commit,entry)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YjEi start log entry t bs tx msg fence first.
Proof.
intros M Addr Joint Inputs Sites Journal Tables Run.
destruct(YjEX entry bo saved M Inputs)as(b0&x0&k& (Bg&Tg&Named&Index) &Clear).
unfold Ya in Named,Addr;rewrite Addr in Named;injection Named as<-.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bg in Bs0;injection Bs0 as ->;rewrite Tg in Ts0;injection Ts0 as ->.
set(R:=fun z:S=>Yao z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
set(P:=fun z:S=>Y5N bo saved z/\Yj6T z bs tx key/\
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) /\R z/\YjEi start log entry z bs tx msg fence first).
assert(Same:forall s z,Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Data Dom Byte((Group&Slot) &Rows&J&Rs&Step).
refine(conj(conj(Yikn s z bo Data Dom Byte Group)_)
(conj(Yj6U s z bs tx key Data Dom Byte Rows)(conj _(conj(YzR s z bs pl rows n bo arr tx log _ msg fence first Data Dom Byte Rs)
(kept_trans start log entry s z _ _ _ _ _ Step(kept_data start log s z _ _ _ _ _ Data Dom Byte)))))).
- unfold Yj;rewrite(f_equal fst Data:memory z=memory s);exact Slot.
- rewrite(f_equal snd Data:globals z=globals s);exact J. }
enough(Done:P t)by(destruct Done as(_&_&_&A&B);exact(conj A B)).
refine(YZX entry t P ret M Run _(fun s z _=>Same s z)_(conj Joint(conj(conj Bg(conj Tg Index))(conj Journal(conj Tables(kept_data start log entry entry _ _ _ _ _ eq_refl eq_refl eq_refl)))))).
- intros s z E;exact(Same s z(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
- intros b u v value Kind Visit Eval(Current& (B&X&I) &J&Ru&Step).
pose proof(Sites b u saved Visit Current)as Pack.
pose proof Pack as(b1&p1&r1&n1&a1&x1&l1&f1&m1&e1&g1&T1&Before&After&_&J1&Cap&Order&KeyG&_).
pose proof T1 as(_&_&_&_&_&_&_&_&_&_&_&_&B1&X1&_).
rewrite B in B1;injection B1 as<-;rewrite X in X1;injection X1 as<-;rewrite J in J1;injection J1 as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct Kind as[->| ->].
+pose proof(Yx8 entry u key(proj1 M)Addr Visit)as K.
destruct(Yj6V entry u v bo saved value key bs tx M Visit Pack B X K I Eval Current)as(Jv&Bv).
destruct(YjEk start entry u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value key
M Visit Ru(conj B(conj X I))K Before After J Cap Eval)as(Rv&Next).
exact(conj Jv(conj Bv(conj(Yikl u v jset _ log(proj1 Mu)eq_refl Eval J)(conj Rv(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
+destruct(YjEO u v bo saved value key bs tx Mu Pack B X I Eval Current(Clear u v value Visit Eval Current Pack B X I))as(Jv&Bv).
destruct I as(Reads&Floor&Links&_).
pose proof(YjEj start log u v bs tx msg fence first(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval))
(proj2(Qcqe.history_covered_destroy_storage u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval)))as Next.
exact(conj Jv(conj Bv(conj(Yikl u v clear_storage _ log(proj1 Mu)eq_refl Eval J)(conj(proj1(Next _ Ru))
(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
Qed.
Theorem YjEn input ctxt s0 k lower bo word s t rv target bs pl rows n arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start credit_body s ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "addr")target ->YjEd s target ->Y5N bo word s ->
(forall p u w,reached credit_body s p u ->Y5N bo w u ->Yikz u bo) ->w2n YG<=w2n bs/\w2n bs+80<=w2n log ->w2n bs<=w2n bo ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YjEi start log s t bs tx msg fence first.
Proof.
intros D0 start U P Root Run Cut Target Ready Joint Sites Order Below Journal0 Tables0.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(YR guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms)in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn L)as(addr& -> &Addr&_).
assert(Key:Ya s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold Ya in Target,Key;rewrite Key in Target;injection Target as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in*.
pose proof(Yn _ _ _ _ _ _ Root Enter)as RootQ.
pose proof(Yiku bo word s q eq_refl Joint)as Jq.
pose proof(YjEe s q addr eq_refl Ready)as Rq.
pose proof(YuU s q bs tx msg fence first _ eq_refl Tables0)as Tq.
destruct(kept_lookup input ctxt s0 k lower bo q z ret addr bs pl rows n arr tx log buf msg fence first
D0 U P RootQ Look ltac:(lia)Addr Rq(proj1 Order) (proj2 Order)Journal0 Tq)as(TablesZ&StepZ).
destruct(YjEf input ctxt s0 k lower bo word q z ret addr D0 U P RootQ Look ltac:(lia)Jq Addr Rq
ltac:(intros b B;pose proof Tq as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_);change(globals q)with(globals s)in B;change(globals q)with(globals s)in Bs;rewrite Bs in B;injection B as<-;exact(conj(proj1 Order)Below)))as(JointZ&Fields).
pose proof(proj1 JointZ)as Group.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof TablesZ as(hp&old&fresh&warm&H&_&Hi&_).
assert(AddrB:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YjEY _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte&AddrMid).
assert(Hp:Yo mid(Yab hp(n2w 56)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Yc5 mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached credit_body s(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&Args&D&_).
assert(Fn2:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj mid _ _ _ _ _ _ _ _(YP _ _(proj1 Ms)_ _ At)Fn2 D)as ->.
assert(Bound:Ya(set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval]in Args.
unfold Ya in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as<-.
unfold lookup_code in D;rewrite(YP _ _(proj1 Ms)_ _ At),Fn2 in D.
destruct(_&&_)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z(set_locals ps(dec_clock mid))hp(Yab hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold Yab;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
pose proof(Yj6b _ _ bo addr _ _ Group Fields Copy Bound)as Seed.
set(e:=set_locals ps(dec_clock mid))in*.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE.
exact(Yikl q z lookup_body _ log(YP _ _(proj1 M0)_ _ RootQ)eq_refl Look Journal0). }
assert(StepE:YjEi start log z e bs tx msg fence first).
{ destruct Copy as[Ha Next1 Al Span B1 T1 D1 E1 Words];intros X RX.
split;[exact(YFN z e bs tx msg fence first hp(Yab hp(n2w 56))X RX Ha Next1 Al Span B1 T1 D1 E1 Words)|].
intros b0 len p I W0 _;apply Words.
pose proof RX as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H1,Ha;rewrite Ha in H1;injection H1 as<-;destruct(Bounds b0 len I)as(_&_&Fit);unfold YB in W0;lia. }
pose proof(proj1(StepE _ TablesZ))as TablesE.
assert(Slot:Y5N bo word e).
{ split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Je TablesE)|].
rewrite<-(proj2 JointZ);unfold Yj;apply W.
pose proof(Yikv z bo hp Group H)as Fit.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YjEm start e last bo word addr bs pl rows n arr tx log buf msg fence first v(path_mapped _ _ _ _ Ms Child)Bound Slot Seed(fun p x w Visit Cr=>Sites p x w(Yn _ _ _ _ _ _ Child Visit)Cr)Je TablesE CallRun)as(_&StepL).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
assert(Returned:Yl t=Yl last)by exact(eq_trans(eq_trans End Finish)Frame).
assert(All:YjEi start log s t bs tx msg fence first).
{ refine(kept_trans start log s q t _ _ _ _ _(kept_data start log s q _ _ _ _ _ eq_refl eq_refl eq_refl)_).
refine(kept_trans start log q z t _ _ _ _ _ StepZ(kept_trans start log z e t _ _ _ _ _ StepE(kept_trans start log e last t _ _ _ _ _ StepL(kept_data start log last t _ _ _ _ _ _ _ _)))).
- exact(f_equal(@Yy _)Returned).
- exact(f_equal(@memaddrs 64 _)Returned).
- exact(f_equal(@be 64 _)Returned). }
exact(conj(proj1(All _ Tables0))All).
Qed.
End Q4H.
Module Qcr7.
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
Import Qaz Qca Qcq QeR QY Qan.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QRu Qd6 Ql7 QVJ QatG QwL QatB QBD Qm0 QWi Qfp Qdi QzZ QgM Q6Y Qdn QdB Qiv Qoh Qf7 QrD QdW Qnp QcI.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QN5 Qzs Q3k.
Import panLang.
Open Scope N_scope.
 
Definition joined_parts(parts V:word 64->N->Prop)(b:word 64)(n:N):=parts b n \/V b n.
Definition YjEo(zones:YAx)(V:word 64->N->Prop):YAx:=fun ad k b n=>YwU(zones ad k)b n/\forall p m,V p m ->YV b n p m.
Lemma YjEp {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)(V:word 64->N->Prop):
(forall p n b len,YTz s hp tab size stride parts p n ->V b len ->YV p n b len) ->Ynv s hp tab size stride parts(fun _ p=>records p) ->Ynv s hp tab size stride(joined_parts parts V)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdI s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->YvO parts tab stride ks ns ord cap ->YvO(joined_parts parts V)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Q];[exact(Apart q n Q)|].
assert(Sep:forall c k,YtA tab ks ns ord cap stride c k ->YV q n c k).
{ intros c k S;destruct(Ceiling c k q n(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart S))))))))))Q)as[L|R];[now right|now left]. }
unfold YnJ;repeat split;apply Sep;unfold YtA;auto 6. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag W future Same;apply(Values i v R Tag W future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
Theorem YjEq {F}(s:state 64 F)hp dir parts records zones parts0 records0 zones0(V:word 64->N->Prop):YcM s hp dir parts records zones ->YcM s hp dir parts0 records0 zones0 ->
(forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall b len,V b len ->Ycx parts0 records0 zones0 b len) ->let more:=joined_parts parts V in let rs:=Yte s hp dir in let zs:=YjEo zones V in
YcM s hp dir more rs zs/\
(forall b len,V b len ->Ycx more rs zs b len) /\
forall c k,Ycx parts records zones c k ->Ycx more rs zs c k.
Proof.
intros D D0 Fit Prot more rs zs.
pose proof(YK3 _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
assert(Away:forall c k p len,Yen s hp dir parts rs zones c k ->V p len ->YV c k p len).
{ intros c k p len J In.
pose proof(Yj5f s hp dir parts0 records0 zones0 c k p len D0(YG6 _ _ _ _ _ _ _ _ _ _ D0 J) (Prot p len In))as A.
unfold YV in*;lia. }
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+intros c k[J|J];[exact(Bounds c k J)|exact(Fit c k J)].
+exact(YjEp s hp dir 20 24 parts rs V(fun c k p len J In=>Away c k p len(or_introl J)In)Index).
+destruct Lists as[At Rc Cov Sep Pair Lim];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
pose proof(proj2(proj2(proj2(proj2(proj2 D0)))))as[At0 _ _ _ _ _].
destruct(At0 ad(A _ _ _ D0)k)as(l0&data0&n0&cap0&Slot0&W0&_&Cap0&_&_&_&Span0&Hd0&Buf0).
pose proof(eq_trans(eq_sym Slot)Slot0)as E;injection E as<-.
destruct W as(Wd&Wn&Wc),W0 as(Wd0&Wn0&Wc0).
pose proof(eq_trans(eq_sym Wd)Wd0)as E;injection E as<-.
pose proof(eq_trans(eq_sym Wc)Wc0)as E;injection E as E.
exists l,data,n,cap;do 8(split;[first[assumption|repeat split;assumption]|]).
assert(Lt:forall x,0<Yw9 k ->x*Yw9 k<=w2n Yz ->x<dimword 64).
{ intros x Pos X;pose proof(w2n_lt Yz);nia. }
assert(Ec:cap=cap0).
{ rewrite !N.mod_small in E by(apply Lt;[assumption|lia]);exact E. }
subst cap0.
assert(Clear:forall c m,YwU(zones0 ad k)c m ->forall p q,V p q ->YV c m p q).
{ intros c m(b&z&J&L&U)p q In.
pose proof(proj2(proj2(Prot p q In))ad k b z(A _ _ _ D0)J)as X;unfold YV in*;lia. }
split;[exists l,24;split;[split;[exact Hd|exact(Clear _ _ Hd0)]|lia]|].
exists data,(cap*Yw9 k);split;[split;[exact Buf|exact(Clear _ _ Buf0)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;split;[now left|exact B].
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[now left|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YV in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&W&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J W);unfold YV in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Lim ad k b m A J);lia.
- split.
+intros p len In;split;[exists p,len;split;[right;exact In|lia]|split].
*intros ad A;pose proof(Away ad 40 p len(or_intror(or_introl(conj A eq_refl)))In);unfold YV in*;lia.
*intros ad k c n A(_&Clear);specialize(Clear p len In);unfold YV in*;lia.
+intros c n((b&m&J&L&U) &Ad&Zone);split;[exists b,m;split;[now left|lia]|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&W&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)W);unfold YV in*;lia.
Qed.
End Qcr7.
Module QUD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzs Qv1 QzA Q5b Qn7 QgF QnF Qbs Qcq Qf0.
 
Import Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q2s QdN Qbu Qbn QaU Qah Qbe Qco QpD Qbt Qcr7 Q5o Qu3 Q21 Qys QaI QaR QrD QdW QPm Qm0 QN5 Qdh QkS Qa9 Qas Qar Qr7 QbNc QXg QcI.
Import panLang.
Open Scope N_scope.
 
Definition YjEr(s:S)hp bo arr(V:word 64->N->Prop)(b:word 64)(len:N):=V b len \/(b=bo/\len=Yc6 bo arr) \/
(exists dir parts zones,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) /\
Yen s hp dir parts(Yte s hp dir)zones b len) \/
(exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\
YaB s hp r/\YZ r b len) \/
(exists w item,YbX s hp w item/\YZ item b len/\w2n arr+128<=w2n b).
Theorem YjEs(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor ceiling msg fence first(X:word 64->N->Prop):let V:=YiH raw rdata rcap stable sdata scap in
mapped s ->w2n bs+80<=w2n bo ->QuA.YdN start pl ->
(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->QuA.YdN start w) ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b len p,YjEr s hp bo arr V b len ->YB b len p ->memory t p=memory s p) ->
(forall p,QuA.YdN start p ->w2n p+8<=w2n bs ->memory t p=memory s p) ->
(forall b len,YjEr s hp bo arr V b len ->X b len) ->Y7 t bs tx msg fence first X ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFd t bs pl rows n bo arr tx log buf c dir floor ceiling ->system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs t/\
forall b len,YjEr t top bo arr V b len ->YjEr s hp bo arr V b len.
Proof.
intros V M Order PlLow WorldLow(Live&h&Lim&At&_&Slot)H Top Span D B Keys Ws High Low Own Tx Group Scan Geo Jn Sk.
pose proof At as(Ptr&_);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (VLow&Rows&Index&W) &Cache).
destruct W as(d0&parts0&records0&zones0&buf0&floor0&W&Protect).
pose proof W as(Dir0&_&Addr0&Range0&_).
pose proof Cat as((Bs&Pl88&PlBs&RowsLow&RowsEnd&Pay48&Pay56) & (idx&Out) &Idx&_).
pose proof Out as(ho&key&log0&hdr&tab0&Ho&Ks&Js&Jc&_&_&BoLow&BoArr&Fields&_).
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(BoWord:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w).
{ intros off O;apply(High bo(Yc6 bo arr));[right;left;auto|].
unfold YB,Yc6;rewrite Yq by lia;lia. }
assert(PlWord:forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w).
{ intros off O;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yq;pose proof(w2n_lt bs);destruct O as[-> | ->];lia).
apply Low;[apply(Qcp3.low_spot_up start pl);[exact PlLow|lia]|destruct O as[-> | ->];lia]. }
assert(HeadWord:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a(off&O& ->);apply(High l 24);[left;exact In|].
pose proof(Fit l 24 In);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);destruct O as[->|[->| ->]];lia).
destruct O as[->|[->| ->]];lia. }
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
 
pose proof Live as(h1&world&item&P1&Work&Wc&Place&Gap).
unfold Yo in P1;rewrite H in P1;injection P1 as<-.
pose proof Wc as(WsName& (WsDom&WsSlot) &ItemWidth&ItemRoom&ItemReady).
pose proof(WorldLow world WsName)as WLow.
pose proof(Yk3 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work))Wc)as CFit.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&Eq&TabEnd&BoundLe&Graph).
unfold Yj in WsSlot;rewrite Eq in WsSlot;injection WsSlot as ETab;rewrite<-ETab in ItemRoom;pose proof(f_equal(@w2n 64)ETab)as NTab.
assert(CacheWord:forall p k,YnZ world item p k ->forall a,YB p k a ->memory t a=memory s a).
{ intros p k Reg a In;destruct Reg as[(-> & ->)|Sg].
- apply Low;[apply(Qcp3.low_spot_up start world);[exact WLow|unfold YB in In;lia]|unfold YB in In;lia].
- pose proof(YtY s hp item ItemReady p k Sg)as Head;unfold YB in In.
destruct(Gap p k Sg)as[E|(E&_)].
+apply Low;[apply(Qcp3.low_spot_up start world);[exact WLow|lia]|lia].
+apply(High p k);[do 4 right;exists world,item;exact(conj Wc(conj Sg E))|exact In]. }
assert(NewCache:YbX t top world item)by exact(Yiz s t hp top world item Wc(proj1 Span)Ws D B(fun p k a R I=>CacheWord p k R a I)).
 
pose proof Tx as(ht&old&fresh&warm&Ht&Al&Lt&_&_&_&_&_&Bt&Tt&Ro&Rf&Rw&RGroup&_&XFit).
unfold Yo in Ht;rewrite Top in Ht;injection Ht as<-.
assert(RowApart:Yuq t bs(fun items=>forall r,List.In r items ->Yaw X r)).
{ intros h items Bind Ready r In.
assert(E:items=old).
{ refine(Yvz t h top bs _ items old Bind Ro _ _).
- intros q Q;exact(YaQ t h q(Ready q Q)).
- intros q Q;exact(proj1(proj1 RGroup q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
subst items;exact(proj2(proj1 RGroup r ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(NewLive:YdW start t bs arr).
{ exists top,world,item;split;[exact Top|split;[exact Work|split;[exact NewCache|split]]].
- exists lo,hi;split;[exact Min|].
refine(Yrr s t world bs lo hi tab Forest Eq _ _).
+exact ItemRoom.
+intros a A1 A2;apply Low;[apply(Qcp3.low_spot_up start world);[exact WLow|lia]|lia].
- intros b len Sg;destruct(Gap b len Sg)as[E|(E&_)];[now left|right;split;[exact E|]].
intros h items Bind Ready r In c0 k0 Sc.
refine(RowApart h items Bind Ready r In b len c0 k0 _ Sc).
apply Own;do 4 right;exists world,item;exact(conj Wc(conj Sg E)). }
 
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false;sk_key;strlit "journal_cap";strlit "bs";strlit "bo"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Keys;unfold YhC;cbn[List.In]in I|-*;tauto. }
destruct Geo as[GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
pose proof(YK3 _ _ _ _ _ _ Dir0)as Mini.
assert(NewDir:YcM t top d0 parts0(Yte s hp d0)zones0).
{ refine(Yps s t hp top d0 parts0 parts0 _ zones0 Mini M D B Top(proj1 Span)(or_introl eq_refl)_ _).
- apply Kin;cbn;tauto.
- intros b len Pc a In;refine(High b len a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact Pc]. }
assert(Protect0:forall b len,V b len ->Ycx parts0(Yte s hp d0)zones0 b len).
{ intros b len In;destruct(Protect b len In)as(C1&C2&C3);split;[exact C1|split].
- intros ad A;exact(C2 ad(A _ _ _ Dir0)).
- intros ad k p l A;exact(C3 ad k p l(A _ _ _ Dir0)). }
assert(IndexSame:forall r,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->YaB t top r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) /\YaB s hp r).
{ intros r Nm Ready.
destruct Idx as(h1&log1&buf1&items&r0&Old1&_&_&_&_&_&_&_&_&_&Nm0&_&_&Ready0&_).
unfold Yo in Old1;rewrite H in Old1;injection Old1 as<-.
assert(ReadyT:YaB t top r0).
{ pose proof Ready0 as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(YfL s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Seg Word;refine(High b len a _ Word);do 3 right;left;exists r0;split;[exact Nm0|split;[exact Ready0|exact Seg]]. }
assert(E:r=r0).
{ apply(Ya8 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(conj Nm0 Ready0). }
assert(CacheSame:forall w it,YbX t top w it ->w=world/\it=item).
{ intros w it(L1& (_&L2) &_&_&L3);destruct NewCache as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yj in L2,N2;rewrite N2 in L2;injection L2 as E;split;[reflexivity|].
exact(Ya8 t top top it item(YaQ t top it L3)(YaQ t top item N3)(eq_sym E)). }
split.
2:{ intros b len[R|[R|[R|[R|R]]]].
- now left.
- right;now left.
- right;right;left;destruct R as(dn&ps&zs&Nm&Pc).
assert(dn=d0)by(rewrite(proj1(proj2 NewDir))in Nm;now injection Nm);subst dn.
exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|].
refine(YvX s t hp top d0 parts0 parts0 _ zones0 Mini _ b len(YG6 _ _ _ _ _ _ _ _ _ _ NewDir Pc)).
intros p k J a In;refine(High p k a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact J].
- do 3 right;left;destruct R as(r&Nm&Ready&Sg);destruct(IndexSame r Nm Ready)as(Q1&Q2);exists r;auto.
- do 4 right;destruct R as(w&it&Wt&Sg&Hb);destruct(CacheSame w it Wt)as(-> & ->).
exists world,item;exact(conj Wc(conj Sg Hb)). }
split;[exact NewLive|exists top;split;[exact(proj2 Span)|]].
 
assert(NewCat:YbR t bo arr pl rows n bs c).
{ refine(YeHx s t bs pl rows n bo arr tx log buf c dir floor idx idx ceiling msg fence first
ltac:(constructor;assumption)Out _ Bs Jn _ _ _ Group Scan).
- exact Sk.
- intros k I;apply Kin;cbn[List.In]in I|-*;tauto.
- destruct Fields as(F1&F2&F3&F4);split;[rewrite Kin by(cbn;tauto);exact F1|split;[exact F2|split]].
+destruct F3 as(hf&Hf&Fl);unfold Yo in H;rewrite H in Hf;injection Hf as<-.
exists top;split;[exact Top|lia].
+intros off v In;destruct(F4 off v In)as(O&Dm&Cell);split;[exact O|split;[rewrite D;exact Dm|]].
unfold Yj in*;rewrite BoWord by lia;exact Cell.
- split;[rewrite Kin by(cbn;tauto);exact Bs|do 4(split;[assumption|])].
unfold Yj in*;rewrite !PlWord by tauto;exact(conj Pay48 Pay56). }
split;[split;[exact Top|split;[exact NewCat|]]|split].
2:{ intros h items Bind Ready q Q b bytes Sg.
refine(RowApart h items Bind Ready q Q bo _ b bytes _ Sg);apply Own;right;left;auto. }
2:{ unfold Yj in*;rewrite BoWord by lia;exact Slot. }
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yj;rewrite BoWord by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yj;rewrite BoWord by lia;exact(proj2 SlotS)]|].
split;[apply(YjE1 s t _ _ _ _ hp top);[exact(HeadWord raw Vr)|exact Span|exact FitR]|].
split;[apply(YjE1 s t _ _ _ _ hp top);[exact(HeadWord stable Vs)|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[|split]].
+intros h items Bind Ready r In b n0 c0 k0 Vb;exact(RowApart h items Bind Ready r In b n0 c0 k0(Own b n0(or_introl Vb))).
+intros r Nm Ready;destruct(IndexSame r Nm Ready)as(Q1&Q2);exact(Index r Q1 Q2).
+pose proof NewCat as(_&_&_&hw&dw&pw&rw&zw&bufw&fw&DirW&Views&AddrW&RangeW&BufW&KeyEndW&Pr1&Pr2&Pr3&Pr4).
pose proof(proj1 DirW)as Hw;unfold Yo in Hw;rewrite Top in Hw;injection Hw as<-.
assert(dw=d0)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 NewDir))as E2;rewrite E1 in E2;now injection E2);subst dw.
destruct(YjEq t top d0 pw rw zw parts0(Yte s hp d0)zones0 V DirW NewDir)as(J&JV&JP).
{ intros b len In;pose proof(proj1(proj2(proj2(proj2 Dir0))));pose proof(VLow b len In);pose proof(Fit b len In).
destruct(XFit b len(Own b len(or_introl In)))as(X1&X2&X3);lia. }
{ exact Protect0. }
exists d0,(joined_parts pw V),(Yte t top d0),(YjEo zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
*intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
*intros r Nm Ready b len Sg;exact(JP b len(proj2 Views r Nm Ready b len Sg)).
*destruct AddrW as(Q1&Q2&Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A((q&r&J0&L&U) &_);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
*exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w0 it Lv b len Sg Hb p k In.
destruct(CacheSame w0 it Lv)as(-> & ->).
exact(Cache world item Wc b len Sg Hb p k In).
Qed.
End QUD.
Module Q5G.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import QaA QZk Qb6 QXe Qar QY QT QFQ QFt QU QaD QQ QQ2 Qab Qbs QJ QeI Qac Qb9 QME Q3q Q30 QXp Qwq QgF QiI Qi5 Q0V QaI QTW QN Qaq Qas QmR Qaz QaQ Qae QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Qaf Q5c QM7 Qfc Qbm Qbo Qam QxJ Qad Q1O QSa QZl Qav Qan Qaj Qmj Qd6 Qc5 Qai QOQ Qgl QnS Qaa QaR Qqq QG QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 SiteTracker Qkj Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX.
Import QEG QWp Qjh Qbh Qxn QHS QZ.
Import panLang.
Import Qa7 Qag.
Open Scope N_scope.
Import QU QaA QkL Qar QT QbF Qan QaJ Qaj QQ Qab Qai Qcr QJ QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic Qaa QN QhQ QG Qaz QdX Qcu Qhe Qb6 Qfo Qb3 QdB Qaq QaR Qgf QFQ QFt QCY Q2T QiL QZJ QKZ Qae Qbo QaW QCI QgJ QgK QY QSL QdI QZ QYS Qac Q4p Qwh Q4A Q38 QYI QaQ Q2b Q4G Q4B Q4H Qdz QwJ.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation commit_body:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation credit_body:= (Yi guestFn_create_ether).
Local Abbreviation lookup_body:= (Yi guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.
 
Theorem YjEt input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Ygl start lookup_body en ->reached QG.entry_call start lookup_body en ->evaluate(lookup_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yax en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Query Reg Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(B:owns bs 80)by(apply Included;left;left;left;left;auto).
assert(X:owns tx 72)by(apply Included;left;left;right;auto).
exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(ex_intro _ key(conj Arg Query))
(YiVF _(or_intror(or_introl eq_refl))en lower bs tx msg fence first owns key(path_mapped _ _ _ _ M Root)B X Arg Query)Reg Links).
Qed.
Theorem YjEu input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)s t rv target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax u in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->Ygl start credit_body s ->reached QG.entry_call start credit_body s ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya s(strlit "addr")target ->Yb6 20 owns target ->Ybt s log ->YbO bs tx log bo arr floor ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n arr+128 ->reg s ->reg t.
Proof.
intros D0 start reg U P Nib Sponge PlBs(out&Out&Under)Root Run Cut Room Included Target Query(Jn&Cap)Geo KeyG KeyEnd(Reg&Links).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(YR guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
assert(Low:w2n pl<=floor/\w2n pl<=w2n arr+128)by(destruct Geo as(G1&G2&G3&G4&G5);lia).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms)in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn L)as(addr& -> &Addr&_).
assert(Key:Ya s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold Ya in Target,Key;rewrite Key in Target;injection Target as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in*.
pose proof(Yn _ _ _ _ _ _ Root Enter)as RootQ.
destruct(YjEt input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns q z ret addr
D0 U P Nib Sponge PlBs(proj1 Low)(proj2 Low) (ex_intro _ out(conj Out(Yn _ _ _ _ _ _ Under Enter)))RootQ Look ltac:(lia)Room Included Addr Query(Ygb s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg)
(Ycc s q eq_refl Links))as(RegZ&LinksZ).
pose proof(proj1 RegZ)as TablesZ.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof TablesZ as(hp&old&fresh&warm&H&_&Hi&_).
assert(AddrB:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YjEY _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte&AddrMid).
assert(Hp:Yo mid(Yab hp(n2w 56)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Yc5 mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached credit_body s(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&Args&D&_).
assert(Fn2:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj mid _ _ _ _ _ _ _ _(YP _ _(proj1 Ms)_ _ At)Fn2 D)as ->.
assert(Bound:Ya(set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval]in Args.
unfold Ya in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as<-.
unfold lookup_code in D;rewrite(YP _ _(proj1 Ms)_ _ At),Fn2 in D.
destruct(_&&_)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z(set_locals ps(dec_clock mid))hp(Yab hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold Yab;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
set(e:=set_locals ps(dec_clock mid))in*.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
pose proof(path_mapped _ _ _ _ Ms Child)as Me.
assert(Mz:mapped z).
{ pose proof(path_mapped _ _ _ _ Ms Enter)as Mq;destruct(evaluate_invariants _ _ _ _ Look)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite Cz;exact(proj1 Mq)|rewrite Dz;exact(proj2 Mq)]. }
assert(Name:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals e)k0=FLOOKUP(globals z)k0).
{ intros k0 Ne;change(FLOOKUP(globals mid)k0=FLOOKUP(globals b)k0);rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(RegE:Ybs e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgM z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp(Yab hp(n2w 56))Mz RegZ Owned Room Copy _ _);apply Name;discriminate. }
pose proof(YtM z e bs tx msg fence first owns hp(Yab hp(n2w 56))TablesZ Copy LinksZ)as LinksE.
assert(Keep:forall k0,(k0=strlit "journal" \/k0=strlit "journal_cap" \/k0=strlit "sk_buf") ->FLOOKUP(globals e)k0=FLOOKUP(globals s)k0).
{ intros k0 K0;rewrite Name by(destruct K0 as[->|[->| ->]];discriminate).
assert(C:forallb(fun g=>forallb(Qag.entry_ok g Ydm)(functions guestAst) &&keeps_key g Ydm lookup_body)
[strlit "journal";strlit "journal_cap";strlit "sk_buf"]=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in C;specialize(C k0 ltac:(cbn;destruct K0 as[->|[->| ->]];tauto)).
apply Bool.andb_true_iff in C as(C1&C2).
exact(Yar k0 _ C1(lookup_body,q)(YP _ _(proj1 M0)_ _ RootQ)C2 _ z Look). }
assert(NamesE:Ybt e log)by(split;rewrite Keep by tauto;assumption).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Run CallRun)as Tc.
assert(Last:Ybs last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yax last).
{ refine(Yij8 e last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns addr v
Me Bound Query Included Room NamesE Geo _ RegE CallRun ltac:(lia)LinksE).
intros u0 v0 value At0 R0 L0 Eval0 T0.
pose proof(Ym9 e u0 commit clear_storage(or_introl eq_refl)(proj1 Me)At0)as Bind.
refine(Yij9 u0 v0 lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value(path_mapped _ _ _ _ Me At0)Included Room _ Geo _ KeyEnd R0 Eval0 T0 L0).
- split;rewrite Bind;first[exact(proj1 NamesE)|exact(proj2 NamesE)|cbn[transfer_table_bindings List.map List.In];tauto].
- rewrite Bind by(cbn[transfer_table_bindings List.map List.In];tauto);rewrite Keep by tauto;exact KeyG. }
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
assert(Returned:Yl t=Yl last)by exact(eq_trans(eq_trans End Finish)Frame).
exact(conj(Ygb last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Returned(proj1 Last))
(Ycc last t Returned(proj2 Last))).
Qed.
End Q5G.
Module QLH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body:= (Yi guestFn_create_ether).
Local Abbreviation YdN:=QuA.YdN.
Example credit_heap_checks:YjY[]credit_body=true/\Yhm credit_body=true/\
excludes_site Yl1 Ymb credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_key_checks:forallb(fun g=>forallb(Qag.entry_ok g YdW7)(functions guestAst) &&keeps_key g YdW7 credit_body)
(strlit "ws"::strlit "ts"::YhC)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjEv(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:let V:=YiH raw rdata rcap stable sdata scap in
YjDw s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->forall b len,YjEr s hp bo arr V b len ->w2n bo<=w2n b.
Proof.
intros V(H&Cat&_&_&_&_&_&_& (Low&_&_&dir&parts&records&zones&buf&floor& (Dir&_&Addr&Range&_) &_) &_)b len R.
pose proof Cat as(_& (idx&h0&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoEnd&_) & (h&log&buf0&items&r&Ptr&_&_&_&_&_&_&_&_&_&Name&_&RLow&RReady&_) &_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct R as[R|[(-> &_)|[(d&ps&zs&Nm&Pc)|[(q&Nm&Ready&Sg)|(w&it&_&_&High)]]]].
- specialize(Low b len R);lia.
- lia.
- assert(d=dir)by(rewrite(proj1(proj2 Dir))in Nm;now injection Nm);subst d.
pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Addr b len(YG6 _ _ _ _ _ _ _ _ _ _ Dir Pc));lia.
- pose proof(YtY s hp q Ready b len Sg)as Head.
rewrite Name in Nm;injection Nm as E;rewrite<-E in Head;lia.
- lia.
Qed.
Section Settled.
Context(start:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64)
(tx log buf dir:word 64)(floor:N)(msg fence first packet stop:word 64)(owns:word 64->N->Prop)
(held:word 64->word_lab 64->Prop).
Let V:=YiH raw rdata rcap stable sdata scap.
Let ready:=YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
 
Definition settled(u:S):=ready u/\
Ybs u bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet) /\
Yax u/\
(exists hp,Yo u hp/\forall b len,YjEr u hp bo arr V b len ->owns b len) /\
Ybt u log/\FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\
forall p v,held p v ->memory u p=v.
 
Definition YjEw:=
(forall b len,base b len ->owns b len) /\w2n msg+176<=w2n packet/\
YbO bs tx log bo arr floor/\w2n(YE bs)+64<=w2n bo/\
Yak bs tx/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
YdN start pl/\w2n pl<=w2n bs/\
forall p v,held p v ->exists b len,owns b len/\YB b len p/\w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b.
 
Definition credited(target:word 64):=88<=w2n target/\w2n target+27<=w2n bs+80 \/aligned 3 target/\owns target 24.
End Settled.
Theorem YjEx input ctxt s0 k lower out en u v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yai en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yai en credit_body u ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
(forall w,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w) ->YdN start w) ->Ya u(strlit "addr")target ->credited bs owns target ->evaluate(credit_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held u ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held v.
Proof.
intros D start U P Out UnderEn Limit BoName Visit(Base&Room&Geo&KeyBo&KeyTx&BufLo&BufAl&BufHi&PlLow&PlBs&HeldAt)World Addr Target Run Cut(Ready&Reg&Links& (hp&H&Region) &Names&BufG&Sk&Held).
assert(M0:mapped start)by(exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D))).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ UnderEn Visit))as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Mu.
pose proof Geo as(G1&G2&G3&G4&G5).
pose proof PlLow as(PlSp&PlNib&_).
pose proof Reg as(Tables&Packet).
assert(Msg:Yao u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(YdY u bs tx msg fence first owns _(fun b len I=>Base b len(or_introl I))Tables).
assert(P88:owns(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;split;reflexivity).
pose proof Tables as(h1&o1&f1&w1&Ptr1&_&Lim1&_&_&_&_&_&Bs1&Ts1&_&_&_&_&_&Bounds).
unfold Yo in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as<-.
assert(Query:Yb6 20 owns target).
{ destruct Target as[(T1&T2)|(Al&Own)];[|exact(Yimj u bs tx msg fence first target owns Tables Own Al)].
pose proof(w2n_lt(YE bs))as KLt;pose proof(w2n_lt tx)as TLt.
split;[lia|].
intros a(j&J& ->);exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YB;change(w2n(n2w 88:word 64))with 88;rewrite(YnA target 20 j ltac:(lia)J);lia. }
assert(Group:Yikm u bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj(proj1 Names)Msg)).
assert(Site:YjEd u target).
{ refine(YjEh u bo target Group(Yj09 u bo Group Links)_).
intros b0 t0 B0 T0;rewrite Bs1 in B0;injection B0 as<-;rewrite Ts1 in T0;injection T0 as<-.
destruct Target as[(_&T2)|(Al&Own)];[left;exact T2|right;exists msg,fence,first;split;[exact Al|exists owns;exact(conj Tables Own)]]. }
destruct Ready as(Live&h2&Lim2&At&Rows&Slot).
pose proof(proj1 At)as Ptr2;unfold Yo in Ptr2;rewrite H in Ptr2;injection Ptr2 as<-.
pose proof(fun p x w Vx Cx=>Yil0 input ctxt s0 k en bo lower D U P(Yn _ _ _ _ _ _ Out UnderEn)Limit BoName p x w(Yn _ _ _ _ _ _ Visit Vx)Cx)as Clear.
destruct(YjEn input ctxt s0 k lower bo(Word rcs)u v rv target bs pl rows n arr tx log buf msg fence first
D U P Root Run Cut Addr Site(conj Group Slot)Clear(conj(N.le_trans _ _ _ PlSp PlBs)G1)ltac:(lia) (proj1 Names)Msg)as(MsgV&Step).
destruct(YjEu input ctxt s0 k lower bs pl rows n bo arr tx log buf c dir floor msg fence first packet stop owns u v rv target
D U P PlNib PlSp PlBs(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ UnderEn Visit)))Root Run Cut Room Base Addr Query Names Geo Sk ltac:(lia) (conj Reg Links))as(RegV&LinksV).
destruct(Step owns Tables)as(TablesV&Keep).
assert(Keys:forall g,List.In g(strlit "ws"::strlit "ts"::YhC) ->FLOOKUP(globals v)g=FLOOKUP(globals u)g).
{ intros g In;pose proof credit_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca&Cb).
exact(Yar g _ Ca(credit_body,u)(proj1 Mu)Cb _ v Run). }
assert(Dec:forall g,List.In g YhC ->FLOOKUP(globals v)g=FLOOKUP(globals u)g)by(intros;apply Keys;cbn;tauto).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct credit_heap_checks as(Ck1&Ck2&Ck3).
destruct(Yhw _ u v(w2n hp)_(proj1 Mu)Ck1 Ck2 Ck3(ex_intro _ hp(conj H(conj(N.le_refl _)Lim1)))Run)as(top&Top&Span).
pose proof(YjEv u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap At)as Above.
destruct(YjEs start u v hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor(w2n top)msg fence first owns)as(ReadyV&Back);try assumption.
- lia.
- split;[exact Live|exists hp;exact(conj Lim2(conj At(conj Rows Slot)))].
- apply Keys;now left.
- intros b len p R I;refine(Keep b len p(Region b len R)I(or_introl _));specialize(Above b len R);lia.
- intros p Lo End;refine(Keep _ _ p P88 _(or_intror(conj End Lo))).
destruct Lo as(Lo&_);assert(88<=w2n YG)by(vm_compute;discriminate).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Yep6 v bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet)top Top(proj2 RegV)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyV|split;[exact RegV|split;[exact LinksV|split]]].
+exists top;split;[exact Top|intros b len R;exact(Region b len(Back b len R))].
+destruct Names as(N1&N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p w Hw;destruct(HeldAt p w Hw)as(b&len&In&W&L1&L2).
rewrite(Keep b len p In W(or_introl(conj L1 L2)));exact(Held p w Hw).
Qed.
End QLH.
Module Q5W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Import QiA QAm.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body:= (Yi guestFn_create_ether).
Local Abbreviation YdN:=QuA.YdN.
 
Definition YjEy(p:prog 64):bool:=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "create_ether") |_=>false end.
Fixpoint before_credit(p:prog 64):option(prog 64):=if YjEy p then Some p else
if YsV p then None else match p with|Dec k _ _ b=>if bool_decide(k=strlit "sender")then None else before_credit b|DecCall k _ f _ b=>if negb(bool_decide(k=strlit "sender")) && (YYy f||YSL f)then before_credit b else None|_=>None end.
Definition YjEz:prog 64:=match before_credit Yb4 with Some(Seq _(Seq _ q))=>q|_=>Skip end.
Definition sender_credit:=Yiko[sender_operand;YilA "gra"].
Definition YjF0:=Yiko[Yil9;YilA "tf"].
Definition YjF1:nat:=(length(YjEB Yb4)-length(YjEB YjEz))%nat.
Example credits_checked:before_credit Yb4=Some(Seq sender_credit(Seq YjF0 YjEz)) /\
before_loop_check YjEz=true/\
skipn YjF1(YjEB Yb4)=YjEB YjEz/\
forallb(YjED(strlit "create_ether"))(YjEB YjEz)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjF2(start s t:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall a,memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(strlit "heap_ptr"::strlit "ts"::strlit "ws"::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->YdN start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros(Base&Room&Geo&KeyBo&KeyTx&BufLo&BufAl&BufHi&PlLow&PlBs&HeldAt)M Mem D B Keys World(Ready&Reg&Links& (hp&H&Region) &Names&BufG&Sk&Held).
pose proof Geo as(G1&G2&G3&G4&G5).
assert(Dec:forall g,List.In g YhC ->FLOOKUP(globals t)g=FLOOKUP(globals s)g)by(intros;apply Keys;cbn;tauto).
pose proof Reg as((h1&o1&f1&w1&Ptr1&Al&Lim1&_) &_).
pose proof H as H0;unfold Yo in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as<-.
assert(Ht:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact H).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact H0|exact Ht|exact Al|exact(conj(N.le_refl _)Lim1)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|intros;apply Mem]. }
assert(RegT:Ybs t bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg _ Room Fr _ _);[apply Base;right;auto|apply Dec|apply Dec];cbn;tauto. }
pose proof Ready as(Live&h2&Lim2&At&Rows&Slot).
pose proof(proj1 At)as Ptr2;unfold Yo in Ptr2;rewrite H in Ptr2;injection Ptr2 as<-.
destruct(YjEs start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor(w2n hp)msg fence first owns)as(ReadyT&Back);try assumption.
- lia.
- exact(conj(N.le_refl _)Lim1).
- apply Keys;cbn;tauto.
- intros;apply Mem.
- intros;apply Mem.
- exact(proj1 RegT).
- exact(YdY t bs tx msg fence first owns _(fun b len I=>Base b len(or_introl I)) (proj1 RegT)).
- exact(Yep6 t bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet)hp Ht(proj2 RegT)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyT|split;[exact RegT|split;[exact(YtM s t bs tx msg fence first owns hp hp(proj1 Reg)Fr Links)|split]]].
+exists hp;split;[exact Ht|intros b len R;exact(Region b len(Back b len R))].
+destruct Names as(N1&N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p v Hv;rewrite Mem;exact(Held p v Hv).
Qed.
 
Definition YjF3:=strlit "heap_ptr"::strlit "ts"::strlit "ws"::strlit "be"::YhC.
Example quiet_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YXK)(functions guestAst))YjF3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjF4(s t:S)f args b ls sh r:mapped s ->YYy f||YSL f=true ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->
(forall a,memory t a=memory s a) /\forall k,List.In k YjF3 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Quiet Enter Run;destruct(YYy f)eqn:R.
- pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(YdKv f R vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Data.
pose proof(f_equal fst Data:memory t=memory s)as W;pose proof(f_equal snd Data:globals t=globals s)as G.
split;intros;[now rewrite W|now rewrite G].
- cbn[orb]in Quiet;unfold YSL in Quiet;apply bool_decide_spec in Quiet;subst f.
pose proof(Yer YdKw YXK division_has_no_guest_stores s _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in*;split.
+intros a;refine(Yg3 b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee s _ _ _ _ _(proj1 M)Enter)r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex X)as Bad;discriminate Bad end.
+intros k In;pose proof quiet_globals_checked as Ck;rewrite List.forallb_forall in Ck;specialize(Ck k In).
exact(Yar k YXK Ck(b,en)(proj1 M)(YAn k YXK Ck s _ _ _ _ _(proj1 M)Enter eq_refl)r t Run).
Qed.
Lemma YjF5(start:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held target u q p s:caller_path YsV target u p s ->before_credit p=Some q ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->YdN start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->exists s1,reached p s q s1/\caller_path YsV target u q s1/\mapped s1/\
(forall w,FLOOKUP(globals s1)(strlit "ws")=Some(ValWord w) ->YdN start w) /\
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s1/\
FLOOKUP(locals s1)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
FLOOKUP(globals s1)(strlit "be")=FLOOKUP(globals s)(strlit "be").
Proof.
intros Path First Order;revert First.
induction Path as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args r s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros First M World Set0.
- cbn[before_credit]in First.
exfalso;destruct target;try discriminate Mk;match type of Mk with YsV(Seq ?a _)=true=>destruct a end;try discriminate Mk.
cbn[before_credit YjEy]in First;repeat match type of First with context[if ?b then _ else _]=>destruct b end;discriminate First.
- cbn[before_credit YjEy]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
destruct(IH First)as(s1&At&Rest&M1&W1&Set1&Sn&Be1).
+exact M.
+exact World.
+exact(YjF2 start s(set_var k v s)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M(fun _=>eq_refl)eq_refl eq_refl(fun _ _=>eq_refl)World Set0).
+exists s1;split;[eapply Yn;[eapply reached_child;[apply reached_root|eapply dec_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split;[|exact Be1]]]]].
rewrite Sn;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite<-E in K];rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K.
- cbn[before_credit]in First;destruct(YjEy(Seq a b))eqn:Cp;[|rewrite Mk in First;discriminate First].
injection First as<-;exists s;split;[apply reached_root|split;[exact(after_seq _ _ _ _ _ _ _ Mk Ev Path)|auto]].
- cbn[before_credit YjEy]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
cbn[negb andb]in First;destruct(YYy f||YSL f)eqn:Q;[|discriminate First].
destruct(YjF4 s mid f args pc ls rt _ M Q Enter Ev)as(Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&By&_&_&_&Co&_).
set(next:=set_var k v(set_locals(locals s)mid))in*.
assert(Mn:mapped next)by(split;[exact(eq_trans Co(proj1 M))|change(memaddrs mid=memaddrs s)in Dm;change(memaddrs next)with(memaddrs mid);rewrite Dm;exact(proj2 M)]).
destruct(IH First)as(s1&At&Rest&M1&W1&Set1&Sn&Be1).
+exact Mn.
+intros w W;apply World;rewrite<-W;symmetry;apply Keys;unfold YjF3;cbn;tauto.
+refine(YjF2 start s next bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M Mem Dm By _ World Set0).
intros g In;apply Keys;unfold YjF3;cbn[List.In]in In|-*;tauto.
+exists s1;split;[eapply Yn;[eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split]]]].
*rewrite Sn;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite<-E in K];rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K.
*rewrite Be1;apply Keys;unfold YjF3;cbn;tauto.
Qed.
 
Lemma YjF6(start caller:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s u:mapped caller ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->Yb5 caller Yc9 Yc8 YG ->w2n bo+88<=w2n rcs ->YjEK caller arr raw stable rcs ->reached Yb4 caller YjEz s ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->caller_path YsV(Seq YsG YAm)u YjEz s ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u.
Proof.
intros Mapped Order Front Scratch Array Sites0 Reach Ready Full.
set(ready:=YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs)in*.
set(P:=fun v:S=>mapped v/\ready v).
assert(Frame:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y E(Mx&R);pose proof(f_equal(@code 64 _)E:code y=code x)as Co;pose proof(f_equal(@memaddrs 64 _)E:memaddrs y=memaddrs x)as Da.
split;[split;[rewrite Co;exact(proj1 Mx)|rewrite Da;exact(proj2 Mx)]|].
refine(YjEG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front x y Mx _ Da(f_equal(@be 64 _)E)R).
exact(f_equal(fun z:S=>(memory z,globals z))E). }
assert(Data:forall x y:S,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->ready x ->ready y)by exact(YjEG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front).
enough(Spine:spine_ok Yb4 caller ready YsV YjEz).
{ refine(proj2(YeaV Yb4 caller P Frame YsV _ u _ s Full Reach _(conj(path_mapped _ _ _ _ Mapped Reach)Ready))).
exact(YjEF Yb4 caller ready Mapped YsV YjEz Spine). }
clear Frame P.
destruct credits_checked as(_&Check&Skip&NoEther).
assert(Sub:forall p,List.In p(YjEB YjEz) ->List.In p(YjEB Yb4)).
{ intros p In;rewrite<-Skip in In;rewrite<-(firstn_skipn YjF1(YjEB Yb4));apply in_or_app;now right. }
destruct loop_sites_checked as(Stores&Other).
apply YjEE;[exact Mapped|exact Data|exact Check| |].
- intros p In0 Leaf;pose proof(Sub p In0)as In;unfold YKs in Leaf;destruct(YdKx p)eqn:Store in Leaf.
+assert(I:List.In p(filter YdKx(YjEB Yb4)))by(apply filter_In;auto).
rewrite Stores in I;apply in_app_or in I as[I|[<-|[<-|[]]]];[|eapply YjEL;eassumption|eapply YjEL;eassumption].
apply filter_In in I as(I&B);eapply YjEM;eassumption.
+change(arithmetic_read_only YYy p=true)in Leaf;intros x r v At Live E Flow.
pose proof(Ydq _ YdKv p Leaf x v r(YP _ _(proj1 Mapped)_ _ At)E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Data x v(path_mapped _ _ _ _ Mapped At)Dt D B Live).
- intros p f args In0 Allow Here;pose proof(Sub p In0)as In;unfold Yivk in Allow;apply Bool.andb_true_iff in Allow as(Allow&NoPush).
unfold receipt_callee in Allow;destruct(YYy f)eqn:R in Allow.
+intros x b ls rt r v At Live(vs&A&L&Tick)E Good.
pose proof(YP _ _(proj1 Mapped)_ _ At)as Cu;rewrite Cu in L.
pose proof(YdKv f R vs b ls rt L(set_locals ls(dec_clock x))v r Cu E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Data x v(path_mapped _ _ _ _ Mapped At)Dt D B Live).
+destruct(YSL f)eqn:Div in Allow.
*unfold YSL in Div;apply bool_decide_spec in Div;subst f.
intros x b ls rt r v At Live Enter E Good;refine(YjEI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x v args b ls rt r _ Enter E Live);first[assumption|exact(path_mapped _ _ _ _ Mapped At)].
*change(YdKy f=true)in Allow;unfold YdKy in Allow;apply existsb_exists in Allow as(name&Mem&Eq).
apply bool_decide_spec in Eq;subst name.
rewrite forallb_forall in Other;specialize(Other p In);rewrite forallb_forall in NoEther;specialize(NoEther p In0).
cbn[receipt_writers List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exfalso;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate NoEther.
-- eapply YjEH;eassumption.
-- eapply YjEJ;eassumption.
-- discriminate NoPush.
-- exfalso;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Other.
Qed.
 
Lemma YjF7(s t:S)f args:mapped s ->evaluate(Call(Some(None,None))(strlit "create_ether")[f;args],s)=(None,t) ->exists ps rv v target,reached(Call(Some(None,None))(strlit "create_ether")[f;args])s credit_body(set_locals ps(dec_clock s)) /\
eval s f=Some(ValWord target) /\Ya(set_locals ps(dec_clock s))(strlit "addr")target/\
evaluate(credit_body,set_locals ps(dec_clock s))=(Some(panSem.Return rv),v) /\
Yl t=Yl v/\locals t=locals s/\
exists sh,QJ.entry_call s(strlit "create_ether")[f;args]credit_body ps sh.
Proof.
intros M Run.
destruct(Yc5 s t None(strlit "create_ether")[f;args]Run)as(body&ps&sh&rv&v&Entry&CallRun&Frame&Loc).
pose proof Entry as(xs&Args&D&_).
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 M)Fn D)as ->.
destruct(YilB s f args ps sh(fun key=>eval s f=Some(ValWord key)) (proj1 M)Entry(fun _ E=>E))as(key&Arg&Val).
exists ps,rv,v,key;split;[|exact(conj Val(conj Arg(conj CallRun(conj Frame(conj Loc(ex_intro _ sh Entry))))))].
eapply reached_child;[apply reached_root|eapply called_run;exact Entry].
Qed.
Lemma YjF8(start s t:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:Yl t=Yl s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->YdN start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros E Set0 Order M World.
pose proof(f_equal(fun z:S=>memory z)E:memory t=memory s)as W;pose proof(f_equal(fun z:S=>globals z)E:globals t=globals s)as G.
refine(YjF2 start s t bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M _(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)_ World Set0);intros;[now rewrite W|now rewrite G].
Qed.
Example fee_key_checks:forallb(fun g=>forallb(Qag.entry_ok g YdW7)(functions guestAst) &&keeps_key g YdW7 credit_body)
(strlit "be"::strlit "ws"::YhC)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YjF9 input ctxt s0 k lower out en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yai en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yai en Yeu caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->
(forall w,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord w) ->YdN start w) ->Yb5 caller Yc9 Yc8 YG ->w2n bo+88<=w2n rcs ->YjEK caller arr raw stable rcs ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yivm start caller bo arr pl rows n bs/\
QEv.Yivj start caller bo arr pl rows n bs.
Proof.
intros D start U P Out UnderEn Limit BoName Visit Run Cut World Scratch Array Sites Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ UnderEn Visit)))as Mapped.
pose proof Order as(_&_&Geo&KeyBo&_&_&_&_&PlLow&_).
pose proof Geo as(G1&G2&G3&G4&G5).
enough(All:forall s,caller_path YsV(Seq YsG Yhrk)s(YekI false)caller ->YdW start s bs arr/\Yj5h s bo arr pl rows n bs).
{ split.
- apply(Yj5k start caller bo arr pl rows n bs Mapped ltac:(lia));intros s Path _;exact(proj2(All s Path)).
- intros s Path;destruct(All s Path)as(Live&Vectors).
destruct(Yj5j s bo arr pl rows n bs(path_mapped _ _ _ _ Mapped(cut_path_reaches _ _ _ _ _ Path))ltac:(lia)Vectors)as(c0&raw0&stable0&read&hp&Pair&Ptr&Cover).
exists c0,raw0,stable0,read,hp;exact(conj Pair(conj Ptr(conj Live Cover))). }
intros s Path.
destruct checked_loop_prefix as(_&Replace).
pose proof(Yhrm YsV(Seq YsG YAm)_ _ _ _ Path eq_refl _ Replace)as Full.
destruct credits_checked as(First&_).
destruct(YjF5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held _ s _ _ caller Full First Order Mapped World Set0)as(s1&R1&Path1&M1&W1&Set1&Sn1&Be1).
inversion Path1;subst;try discriminate.
match goal with E:evaluate(sender_credit,_)=(None,?m),Q:caller_path _ _ _ _ ?m|- _=>rename m into s2,E into Ev1,Q into Path2 end.
inversion Path2;subst;try discriminate.
match goal with E:evaluate(YjF0,_)=(None,?m),Q:caller_path _ _ _ _ ?m|- _=>rename m into s3,E into Ev2,Q into Path3 end.
assert(Rs2:reached Yb4 caller(Seq YjF0 YjEz)s2)by(eapply reached_child;[exact R1|eapply seq_right_run;exact Ev1]).
assert(Rs3:reached Yb4 caller YjEz s3)by(eapply reached_child;[exact Rs2|eapply seq_right_run;exact Ev2]).
 
assert(Pay:forall f amount x y rest target,reached Yb4 caller(Seq(Yiko[f;amount])rest)x ->evaluate(Yiko[f;amount],x)=(None,y) ->(forall key,eval x f=Some(ValWord key) ->key=target) ->credited bs owns target ->
(forall w,FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->YdN start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held x ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held y/\locals y=locals x/\
forall g,List.In g(strlit "be"::strlit "ws"::YhC) ->FLOOKUP(globals y)g=FLOOKUP(globals x)g).
{ intros f amount x y rest target Rx Ev Arg Credited Wx Sx.
pose proof(path_mapped _ _ _ _ Mapped Rx)as Mx.
destruct(YjF7 x y f amount Mx Ev)as(ps&rv&v&t0&Child&Arg0&Addr&Body&Fr&Loc&sh&Entry).
pose proof(Arg _ Arg0);subst t0.
assert(Rb:reached Yb4 caller credit_body(set_locals ps(dec_clock x)))by(refine(Yn _ _ _ _ _ _ Rx(Yn _ _ _ _ _ _ _ Child));eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Real:reached Yeu caller credit_body(set_locals ps(dec_clock x))).
{ refine(Y6Z YJd Yeu caller(Yiko[f;amount])x _ _ _ ps sh _(conj eq_refl eq_refl)Entry).
eapply reached_child;[exact Rx|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Rb Run Body)as Tv.
assert(Se:settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held(set_locals ps(dec_clock x)))by exact(YjF8 start x(set_locals ps(dec_clock x))bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held eq_refl Sx Order Mx Wx).
pose proof(YjEx input ctxt s0 k lower out en _ v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held D U P Out UnderEn Limit BoName(Yn _ _ _ _ _ _ Visit Real)Order Wx Addr Credited Body ltac:(lia)Se)as Sv.
assert(Keys:forall g,List.In g(strlit "be"::strlit "ws"::YhC) ->FLOOKUP(globals v)g=FLOOKUP(globals x)g).
{ intros g In;pose proof fee_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca&Cb).
exact(Yar g _ Ca(credit_body,set_locals ps(dec_clock x))(proj1 Mx)Cb _ v Body). }
assert(Mv:mapped v)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv&_&_&_&_&_&Cv&_);split;[rewrite Cv;exact(proj1 Mx)|rewrite Dv;exact(proj2 Mx)]).
split;[|split;[exact Loc|]].
- refine(YjF8 start v y bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Fr Sv Order Mv _).
intros w W;apply Wx;rewrite<-W;symmetry;apply Keys;cbn;tauto.
- intros g In;rewrite(f_equal(fun z:S=>globals z)Fr:globals y=globals v);exact(Keys g In). }
destruct(Pay sender_operand _ s1 s2 _ sender R1 Ev1 ltac:(intros key K;cbn in K;rewrite Sn1 in K;unfold Ya in Sender;rewrite Sender in K;now injection K)Sd W1 Set1)as(Set2&Loc2&Keys2).
assert(W2:forall w,FLOOKUP(globals s2)(strlit "ws")=Some(ValWord w) ->YdN start w)by(intros w W;apply W1;rewrite<-W;symmetry;apply Keys2;cbn;tauto).
assert(FeeArg:forall key,eval s2 Yil9=Some(ValWord key) ->key=fee).
{ assert(Be2:FLOOKUP(globals s2)(strlit "be")=Some(ValWord env))by(rewrite Keys2 by(now left);rewrite Be1;exact Env).
pose proof Set2 as(_&_&_&_&_&_&_&Held);pose proof(Held _ _ Fee)as Cell.
intros key Eval;destruct(YcNg s2(strlit "be")32 _ Eval)as(holder&w&G&_&Read&Eq).
rewrite Be2 in G;injection G as<-;injection Eq as<-.
unfold Yj in Read;rewrite Cell in Read;now injection Read. }
destruct(Pay Yil9 _ s2 s3 _ fee Rs2 Ev2 FeeArg Fd W2 Set2)as(Set3&_&_).
pose proof(YjF6 start caller bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s3 s Mapped ltac:(lia) (proj1 PlLow)Scratch Array Sites Rs3(proj1 Set3)Path3)as(Live&hp&_&V&_).
split;[exact Live|].
exact(YjDx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V).
Qed.
End Q5W.
Module Q6k.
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
Import list.
Import extra.
Import SourceSemantics Parameters.
Import QbH Qmd QvU QT Qag Qav QUe Qax QaT Qaj QcG Qa7 Qaww Qbi Qbj QaZ Qcd QcU QQ Qab Qaf Qao QJ QfC QaS QbE QbC Qaa Q8D Qjg QN QG Qj1 QeL Qda Qae Qam Qay Qau Qanm QcF Qgb QGs Qad Qas Qbm QaC QaNQ QaZ1 Qha QaX Qd9 Qcf QfB QcD Qah Qac Qbg Qa3 QaH QY Q4u QdD Qan Qxk QjC Qcz QaX4 QaWv QaWx QaWw Qu7 Qb8 Qcm7 QB0 Qts.
Import panLang.
Import Qij.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Example state_key_marks:forallb(YaG Y0E Y1E)(functions guestAst)=true/\
forallb(YaG Y0E writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjFA {F}(s t u:state 64 F)p:mapped s ->Y8 s ->evaluate(YQK,s)=(None,t) ->reached YEj t p u ->Y0E p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeL7 s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yal _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ynf YEj t(w2n key+128)Ct _ Y0E(proj2 state_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YjFB {F} p q(e u:state 64 F)target:Y0E(Seq p q)=false ->code e=Yh ->excludes_site Y0E Y1E p=true ->Y0E target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Off C Check Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Off in Mark;discriminate Mark|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 state_key_marks)_ _ _ _ C Check Tail)as No;rewrite No in Mark;discriminate Mark|eauto].
Qed.
Lemma YjFC {F} xs(e u:state 64 F)p:forallb(fun a=>negb(Y0E(Seq a Skip)) && (excludes_site Y0E Y1E a&&arena_check Yy6 a))xs=true ->mapped e ->Y8 e ->Y0E p=true ->reached(YPS xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\
FLOOKUP(globals(YSp e(List.app xs[YQK])))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YjFB YQK YEj e u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YjFA e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yal _ _ Closed _ _ _ _(proj1(YQ _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[Off0 H];apply andb_true_iff in H as[No Good].
assert(Off:Y0E(Seq a(YPS rest))=false)by(apply Bool.negb_true_iff in Off0;exact Off0).
destruct(YjFB a(YPS rest)e u p Off(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YQ _ _ _ _ Run M)(Yv9 Yy6 YIE _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YSp;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YjFD {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->Y0E p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y5I start))Yef=Some(ValWord key) /\
FLOOKUP(globals u)Yef=Some(ValWord key) /\YaJ(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(E& <-)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf3(YPS Y7M))en p u)in Tail.
destruct(YjFB Yf3 _ en u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YjFC Y7M mid u p ltac:(vm_compute;reflexivity)(YQ _ _ _ _ Mem M)(Yx1 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y5I,YSp;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
 
Theorem YjFE input ctxt s0 k st w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->FLOOKUP(globals st)(strlit "ws")=Some(ValWord w) ->YLV start w.
Proof.
intros D start Site World.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:Yeo<>discard "state_init" YGK)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YP _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(YkH _ _ _ _ Returned). }
destruct(Yduk(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbL0 input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
pose proof(proj1 Own)as Name;cbn[set_kvar set_globals set_locals globals]in World,Name.
rewrite World in Name;injection Name as<-.
destruct(YjFD start(set_locals ls(dec_clock pre)) (Yi guestFn_state_init)M(Yae _ _ _ D)eq_refl At)as(key&_&_&Key&_& (hq&Hq&Room)).
unfold Yo in Incoming;rewrite Incoming in Hq;injection Hq as<-.
intros kb Kb;rewrite Key in Kb;injection Kb as<-;exact(proj1 Room).
Qed.
Theorem YjFF input ctxt s0 k p(x:state 64 HostMemory.HostMemory)w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yfc Yd4 ProofBatch0087.Qts.Y1D ProofBatch0087.Qts.Yfjn p=false ->reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->QuA.YdN start w.
Proof.
intros D start Cut At W.
destruct(world_order input ctxt s0 k p x w D Cut At W)as(Sp&_& (digits&Dg&DgRoom) &nib&Nb&NbRoom).
split;[exact Sp|split;[|split]].
- intros b B;fold start in Nb;rewrite B in Nb;injection Nb as<-;exact NbRoom.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Cut At)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Init) (proj2 ws_pointer_after_init)Path))in W.
exact(YjFE input ctxt s0 k st w D Init W).
- intros d Hd;unfold Yo in Hd,Dg;fold start in Dg;rewrite Hd in Dg;injection Dg as<-;exact DgRoom.
Qed.
End Q6k.
Module Q6w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YjFG(start first site ret:S)out bo arr raw stable rcs:mapped start ->reached QG.entry_call start YcP site ->mapped ret ->YnC start first bo arr ->Yj first bo 32=Word rcs ->
(forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->YjEK(set_var(strlit "out")(ValWord out)(set_locals(locals site)ret))arr raw stable rcs.
Proof.
intros M Site Mr(pub&count&txs&rcs0&Pub&Count& (_&_&_&Fields) &_&_&End)Cell RawEnd StEnd high u At.
assert(rcs0=rcs).
{ destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_&_&E);unfold Yj in E,Cell;rewrite Cell in E;now injection E. }
subst rcs0.
destruct(Yh9e high start site ret u out M(proj1 Mr)Site At)as(pub2&n2&j&Pub2&N2&Id&_&Lt).
pose proof(YejP start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold Ya in N2,Count;rewrite Count in N2;injection N2 as<-.
specialize(RawEnd pub count Pub Count);exists j;split;[exact Id|lia].
Qed.
 
Theorem YjFH input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yai en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yai en Yeu caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->YnC start b bo arr ->Yj b bo 32=Word rcs ->
(forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yivm start caller bo arr pl rows n bs/\
QEv.Yivj start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Under)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Tc.
pose proof(YaE _ _ _ _ Msg)as Te.
destruct(YilG start en caller lower M0 Root Msg ltac:(lia))as(site&ls&ret&val&Site&TimeS&Enter&Body&TimeR&Eq).
pose proof(Yn _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
destruct(YAW _ ret val(proj1 Me)Body)as(out& -> &_).
pose proof(YdWC start _ ret out M0(Yae _ _ _ D)Re Body)as(_&Scratch).
assert(Mr:mapped ret)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv&_&_&_&_&_&Cv&_);split;[rewrite Cv;exact(proj1 Me)|rewrite Dv;exact(proj2 Me)]).
assert(Array:w2n bo+88<=w2n rcs).
{ destruct Seed as(pub&count&txs&rcs0&_&_& (_&_&_&Fields) &A1&A2&_).
destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_&_&E);unfold Yj in E,Cell;rewrite Cell in E;injection E as<-;lia. }
refine(YjF9 input ctxt s0 k lower out0 en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held
D U P Out Under _ BoName Msg Run Cut _ _ Array _ Order Set0 Sender Sd Env Fee Fd).
- lia.
- intros w W;refine(YjFF input ctxt s0 k Yeu caller w D _(Yn _ _ _ _ _ _ Root Msg)W);vm_compute;reflexivity.
- rewrite Eq;exact Scratch.
- rewrite Eq;exact(YjFG start b site ret out bo arr raw stable rcs M0 RootS Mr Seed Cell RawEnd StEnd).
Qed.
End Q6w.
Module Q4D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YjFI {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yirw after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z ->Yax en ->Yax z.
Theorem YjFJ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->base fence(w2n first-w2n fence) ->YfpX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjFI start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yirx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros D start U P Slab Writers Sites after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA Final Links.
specialize(Sites after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA).
destruct ContextA as(Scan&Pl&Bo&ArrTx&Recipient&FreeHead).
specialize(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init).
set(Good:=fun s=>registered s/\Yax s).
assert(Initial:Good after)by exact(conj Init Links).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycp _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc s t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yax s ->Yax t).
{ intros s t h(Tables&_) [H T A S B G Dom Byte Keep].
pose proof Tables as(hp&os&fs&ws0&Ptr&_&_&_&_&_&Low&High&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
refine(Yf3e s t bs tx msg fence first h h owns h 0 Tables H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _).
intros x Bound _;exact(Keep x Bound). }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap s t hp(conj Group Cat)Fr W)]. }
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Good post ->Yax last).
{ intros post To Ev Active(Reg&W).
destruct(Yfp4 input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yax en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock mid).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
assert(Gmid:Good mid).
{ destruct(classic(YjR en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeFq en mid frame rec rv hp Yrf handler_catalog_keys ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
split;[|exact(Heap en mid hp RegEn Framed L)].
refine(YgM en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me RegEn Owned Room Framed _ _);apply K;cbn;tauto.
- pose proof(Yn _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(K:Y3T after(Yi guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Start InitRun Time RegEn)))as R.
split;[exact R|exact(Sites _ en _ mid(or_introl K)Start InitRun Time RegEn R L)]. }
destruct Gmid as(Rm&Lm).
apply(Ycc finish last Fend).
exact(Sites driver head(Some(panSem.Return out))finish(or_introl(or_intror(conj(or_introl eq_refl)(ex_intro _ out eq_refl))))
(Yn _ _ _ _ _ _ ToLaunch Head)Drive T(Ygb mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fh Rm)
(Ygb last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final)
(Ycc mid head Fh Lm)). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(K:Y3T after YaY depth frame(Ydy raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Depth Body ltac:(lia) (proj1 Gd))))as R.
pose proof(conj R(Sites _ depth _ finish(or_introl K)Depth Body ltac:(lia) (proj1 Gd)R(proj2 Gd)))as Gf.
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
apply(Ycc done last End).
destruct(classic(YAf handler))as[Match|No].
{ refine(Yirv start handler done lower frame msg _ bs tx fence first owns
M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler(or_introl Slab) (proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(SlabOwned:owns fence(w2n first-w2n fence))by(left;exact Slab).
pose proof(Yyd after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte SlabOwned Scan)as Sd.
pose proof(proj2(Writers _ _ _ _(or_introl K)Depth Body ltac:(lia)(proj1 Gd))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(Yyd finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YQ _ _ _ _ Body Md) (f_equal(@memory _ _)Same) (f_equal(@globals _ _)Same)
(f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)SlabOwned Sf)as Sh.
exact(Sites _ handler _ done(or_intror(conj eq_refl(conj No(conj Live(conj N(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH(Ygb last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final)WordsH).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
End Q4D.
Module QZt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY Qky QU QbF QiG QaF QfG Qdj Qe2 Qwu Qjz QBZ QJ QAp Q4D QJh QeJ Qic Qe9 QaR QN QG QdL Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YjFK {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) :=forall after last frame packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yirw after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z/\forall a,watch a ->memory z a=memory en a) /\
(p=YaY ->(exists v,r=Ydy true v) ->scan en ->scan z) /\
(Yax en ->Yax z).
Theorem YjFL {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:YjFK start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YfpX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch/\
YjFI start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros Joint;split.
- unfold YfpX,YfpW;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Scan Pl Bo ArrTx Recipient FreeHead Init p en r z Kind To Ev Time Reg.
destruct(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init(conj Scan(conj Pl(conj Bo(conj ArrTx(conj Recipient FreeHead)))))p en r z Kind To Ev Time Reg)as(Returned&Raise&_).
exact(conj Returned Raise).
- unfold YjFI;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind To Ev Time Reg _.
exact(proj2(proj2(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind To Ev Time Reg))).
Qed.
End QZt.
Module Q4b.
Import QwJ.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QT QU QOm QbF Qan QiG Qai QdB QJ QJq QXE Qic QaR QN QG QdX Qcu QYv QQ Qaj Qab Qb3R Qb3Q Qgc Qgn Qb3P Qaa Qao Qaf QZ QY Qb3n QcN Qaq Qae Qcl6 QQO Qdz QhD.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YjFM msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(bridge:state 64 F->word 64->word 64->Prop):=forall en mid val packet stop,let child:=Yi guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
Ya en(strlit "msg")msg ->bridge en packet stop ->YiLn en msg base ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->registered mid ->Yax en ->YpJ en bs pl rows n bo arr tx log buf msg fence first ->Yax mid.
End Creation.
Theorem YjFN input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)watch(seed:state 64 HostMemory.HostMemory->word 64->word 64->Prop)bridge:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall en packet stop,seed en packet stop ->Y1b en bs tx msg fence first(Yah base packet stop) /\Ybt en log/\Yy7 en msg) ->YjFM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch bridge ->YiLp start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Included Seed Steps en mid child val packet stop owns registered
Kind Origin Root Run Time Room Fit Before Init Final Links Al Bag.
destruct Kind as[(-> &Entry)|(-> &Named&Bridge)].
- destruct(Seed en packet stop Entry)as(OperandSeed&Journal&Placement).
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yax mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(YiVD _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiVF _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y7a _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YB;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
split;[exact(proj1 Out)|intro E;split;[exact(YiLo en mid msg base(proj2(proj2 Out)a eq_refl)Al)|]].
destruct Bag as(world&kb&X&Old);exists world,kb,X.
exact(YiuI input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old).
- split;[exact(Steps en mid val packet stop Named Bridge Al Origin Root Run Time Room Fit Before Init Final Links Bag)|intro E;discriminate E].
Qed.
End Q4b.
Module Qcr8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf Qar QT Qdz QHa QxL QaU QQ QcH Qab QdT Qao QJ Qb8k QcN QN Qam QadP Qcu Qqz.
Open Scope N_scope.
Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yi guestFn_state_restore).
Definition YjFO:=forall q args s ls rt rv z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->Yax call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->exists address,YrV call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first.
Theorem YjFP:mapped entry ->YbO bs tx log bo arr floor ->YjFO ->forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reg call owns ->Yax call ->Yax z/\Yka call z.
Proof.
intros M Bounds Live.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R Links.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdED call z rv Eq Ev)as ->.
exact(conj(Ycc call(empty_locals call)eq_refl Links)(YmE _ _ eq_refl)).
- destruct(Live q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(address&Seed).
exact(Yf42 call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds Seed Ev).
Qed.
End Writers.
End Qcr8.
Module Qcr9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qey Qij Qfo QT Qag QaT Qaj Qbi QQ Qab Qaf Qts QJ Qb8 QhD Qaa QN QG QbAF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YjFQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False).
Proof.
intros(R&item&address&L&Place&Gap&J&_&Rows&Sep).
split;[exact(Yej s bs tx msg fence first _ X R(fun _ _ E=>False_rect _ E))|].
exists item,address,L;refine(conj Place(conj Gap(conj J(conj _(conj Rows _))))).
- intros b len E;contradiction.
- intros q I b len c k[E|Cell]Seg;[contradiction|exact(Sep q I b len c k(or_intror Cell)Seg)].
Qed.
Lemma YjFR input ctxt s0 k s t ret bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_frame_start)s ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yba start ws.
Proof.
intros D start Root Run(_&item&address&L& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YTE s t ret(proj1(path_mapped _ _ _ _ M Root))Run)as(en&z&before&last&Entry&C0&At&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Pro.
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Name:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws))by(rewrite(f_equal globals Entry:globals en=globals s);exact Ws).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ en C(proj2 ws_pointer_after_init)Path))in Name.
destruct(Y5G input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Name in Other;injection Other as<-;exact Work.
Qed.
End Qcr9.
Module QcrA.
Import Base Classical.
Import words.
Import panSem.
Import QaA Qfo Qhe QY QcVf QRr QcPo QaI QaR QdC QmR Qaz Qcu.
Open Scope N_scope.
Lemma YjFS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->Yax s ->YiVK s msg fence owns ->Ybv s bs pl rows n bo arr tx log builder msg fence first/\
exists sender recipient,Yj s msg 16=Word sender/\Yj s msg 32=Word recipient/\
YiO s bs tx msg fence first sender/\YiO s bs tx msg fence first recipient.
Proof.
intros R Sub Gap Links(_&_& (dst&To&Query) &Place&src&FromCell&_&Align&Owned).
split.
- pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(Yej s bs tx msg fence first _ owns R Sub)Links Gap)as Ix.
exact(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows))).
- exists src,dst;refine(conj FromCell(conj To(conj(conj Align(ex_intro _ owns(conj R Owned)))_))).
destruct(Place dst To)as(Al&Low).
destruct(Y54 s bs tx msg fence first owns dst R Al Low Query)as(A&_&Held).
exact(conj A Held).
Qed.
End QcrA.
Module QcrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import HostMemory.
Import QxN Qag Qa2 Qf5 QaD QT QkZ QQ ProtectedGlobal Qah Qchz QhD QvA QqA QN Qbo.
Import QTV.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example exception_storage:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)YqC=true.
Proof. vm_compute;reflexivity. Qed.
Section Storage.
Context(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation B:=(fun x:T=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YjFT:Yird B.
Proof.
split.
- intros x y Same Dom Byte.
apply(YBA x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After).
exact(conj(f_equal snd Same)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Same)))).
- intros x y hp q r M[Ptr Stop Al Span Bs Ts Dom Byte Keep]Kind Run Old.
refine(YiUM x y hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Stop Al Span Dom Byte _ Before After(fun a _=>Keep a)Old).
intros k I;destruct Kind as[->|G];[|now rewrite G].
exact(YbI k _(Ybx k 5)YmF(proj1(forallb_forall _ _)exception_storage k I)x y _(proj1 M)Run).
Qed.
Lemma YjFU x ls z h top value:let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(Yi guestFn_emit_transfer_log,en)=(Some(panSem.Return value),z) ->table_heap_frame en z h top ->B x ->B z.
Proof.
intros en M Run[Ptr Stop Al Span Bs Ts Dom Byte Keep]Old.
refine(YiUM x z h top bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Stop Al Span Dom Byte _ Before After(fun a _=>Keep a)Old).
intros k I.
pose proof(proj1(forallb_forall _ _)storage_global_check k I)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C H].
exact(Yar _ _ C(Yi guestFn_emit_transfer_log,en)(proj1 M)H _ _ Run).
Qed.
End Storage.
End QcrB.
Module QcrC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QY QT Qdz QcGk QbF QjA Qan QZ Qaj QaD QQ Qab Qai QJ QcVf QZi QbFE QcN QIG Qic QN Qaq QG QdX QclJ Qchz Qcu Qk1 Qd2 Qap.
Import HostMemory.
Import Qfo Qb6 QclK Qny QcrA QcrB QhD QRB Qah Qac Qaa Qb8 Qaz QdC QmR QaU QdG QaF Qla.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YjFV input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret world kb(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=Yi guestFn_frame_start in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiVK s msg fence owns ->Yfp2 s child ->Yj s child 112=Word msg ->YbO bs tx log bo arr floor ->
(forall en,reached startup s(Yi guestFn_move_ether)en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgX s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yax s ->w2n(YE bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yba start world ->(forall b len,X b len ->owns b len) ->let Inv:=fun y=>Yjc y bs pl rows n bo arr tx log buf msg fence first world kb X in
Inv s ->reg t/\Yax t/\Inv t/\
(forall a,YiuX msg fence a \/YiuY child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
Geometry Link Geo Journal Logs Ready Run Cut R Links Bound J Work SubX Inv Old.
pose proof Geo as(Before&LT&BA&AT&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
refine(Yiub input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links
Inv(YjFT bs pl rows n bo arr tx log buf msg fence first world kb X Before After)Old _).
split;[|exact(YjFU bs pl rows n bo arr tx log buf msg fence first world kb X Before After)].
intros p To E Time site args x body ls rt r z Here Visit Enter Call Flow End.
destruct(YjFS s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns(proj1 R) (fun b len K=>Sub _ _(or_introl K))Bound Links Fields)as(Init&sender&dst&FromCell&ToCell&Src&Dst).
destruct(evaluate(prologue,p))as[o last]eqn:Body;cbn[snd]in Time.
assert(Cells:forall q i,Yj p q i=Yj s q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory s)).
assert(G:globals p=globals s)by exact(f_equal globals E).
pose proof(Ya4 s p bs tx msg fence first E)as Pass.
refine(proj1(YiTV bs pl rows n bo arr tx log buf msg fence first world kb X p z(Y8R s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Old)_)).
intros tag Seed.
exact(YiZY tag buf world X kb input ctxt s0 k lower p o last child msg bs pl rows n bo arr tx log msg fence first sender dst
D U P(Yn _ _ _ _ _ _ Root To)Work
Seed
Body Time ltac:(unfold YF;rewrite G;exact(proj1 Geometry)) (proj1(proj2 Geometry)) (eq_trans(Cells _ _)Link)
(Yel s p _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Init)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)FromCell) (eq_trans(Cells _ _)ToCell)
(or_intror(Yqv s p _ _ _ _ _ _ Pass Src))
(or_intror(Yqv s p _ _ _ _ _ _ Pass Dst))site x args body ls rt Visit Here Enter r z Call Flow(Yej z bs tx msg fence first X owns End SubX)).
Qed.
End QcrC.
Module QcrD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qij Qhe Qar QT Qag QU Qan Qaj Qa7 QaD QlU QdD QQ Qcz Qbr Qai Qaf QJ Qb8 QRr QclQ QagX QhD Qic Qaa Qjg QaR QN QG Qaz Qcu Qii.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YjFW input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb key packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower(Yi guestFn_get_pre_state_account)s msg packet ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yax s ->Ycb s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first(fun _ _=>False) ->Yjc s bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False) ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge Gap Links Key Name RT(_&item&address&L&Place&Gaps&J&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(Y9b start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Path.
pose proof(YP _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yeo st p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y5G input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links Gap)as Ix.
destruct(Ylf s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(Yius input ctxt s0 k lower Yeo st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
split;[exact RT|exists item,address,L;auto 8].
Qed.
End QcrD.
Module QcrE.
Import QwJ QkG QjN Qcg Qct QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav Qbg QaF Qaj QaN QQ QcH QaK Qdm Qdj Qe2 Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QclI QR4 QCY QJh QcN QiL QIG Qic Qcb Qe9 Qaa QM2 QN QG QdL Qae Qbo Qbf Qcu QcVf QvW QcGo QXE QYv QdX Qan QaA QbF Qar QaH QcGF QaR Qaq Qj3 QclM QclN Qb5 QbJl QclL QZ QcGq QjA QcGR QaF3 Qc7 QZi QcGe QclK Qdz Qk1 QdZ QMs QbnR QOq Qms Qcr Qce QbFF Qb5x Qb5t QcVh QhQ Qrf QcVm QcGC QcVg QbFE QcGV Qgx Qa8 QkN QdB Qaz QMv Qjk QsJ Qdt QuV QhD QcVG Qcr9 QcrC Qny QaD QcrD QclS QcPo Qfo QvA QqA QTV.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s/\Yax s).
Definition YjFX(start:state 64 F):=forall s ls rt child z,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->forall after last hp,table_heap_frame call after hp hp ->reached creation_body entry Yay after ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->opened_child_layout after child ->Yl6 after child ->Yj after child 112=panSem.Word msg ->Ydf after child msg ->linked after ->YiVK after msg fence owns ->
(forall x rv y,reached Yay after driver x ->evaluate(driver,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->linked x ->reg y ->Ycl x ->
~YzW x ->~YAy x ->Yib6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start x lower).
End Creation.
Theorem YjFY input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)(seen:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->owns packet(w2n stop-w2n packet) ->owns fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall st,caller_path(Yn9(strlit "process_message"))Ye5 st creation_body entry ->lower<=clock st ->commit_rows st tx fence) ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->Ybt entry log ->mapped entry ->Yhpr entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen ->YiVQ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ->YE6 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns creation_body ->
(forall u world kb X,caller_path(Yn9(strlit "process_message"))Ye5 u creation_body entry ->lower<=clock u ->Yjc entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Yjc u bs pl rows n bo arr tx log buf msg fence first world kb X) ->
(exists world kb X,Yjc entry bs pl rows n bo arr tx log buf msg fence first world kb X) ->YjFX entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->YiuS entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start.
Proof.
intros D start U P SeedHeads Owned Slab Room Digit Nib Sponge Bl Floor Arr Sub RouteRows KeyEnd Geo Journal Me0 SaveRestore LiveRestore Publish ToSite StartBag All site ls rt frame mid Path SitePath Enter call Arg ECall TimeCall Pre after last cap OpenFrame OpenGlobals InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Final Fields.
pose proof(All site ls rt frame mid Path SitePath Enter Arg ECall TimeCall Pre after last cap OpenFrame InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Fields)as DriveLinks.
set(registered:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
set(Good:=fun st=>registered st/\Yax st).
destruct Initial as(Init&Links);assert(Initial:Good after)by exact(conj Init Links).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycp _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros u t Fm[Reg W];split;[exact(Ygb u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc u t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yax s ->Yax t).
{ intros u t h(Tables&_)Fm;exact(YtM u t bs tx msg fence first owns h h Tables Fm). }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros u t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory u)as Mem;pose proof(f_equal snd Eq:globals t=globals u)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
assert(Fr:table_heap_frame u t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgM u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap u t hp(conj Group Cat)Fr W)]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(Ready:=fun u:state 64 HostMemory.HostMemory=>commit_rows u tx fence).
assert(RowsExit:forall s t,Yl t=Yl s ->Ready s ->Ready t).
{ intros u t E H;change(Ready(Yl t));now rewrite E. }
assert(RowsMove:forall s t,Good s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ready s ->Ready t).
{ intros u t((G&_) &_)E Dom Byte Q.
pose proof G as(h&os&fs&ws0&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
pose proof(f_equal fst E:memory t=memory u)as Mem;pose proof(f_equal snd E:globals t=globals u)as Gl.
refine(YOz u t bs tx msg fence first owns h h G Prefix _ Q).
constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
assert(RowsCall:Ready call).
{ change(Ready site);apply(RouteRows site Path).
pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(YOz call after bs tx msg fence first owns cap cap(proj1(proj1 Pre))Prefix OpenFrame RowsCall)as RowsAfter.
set(watch:=YiuX msg fence).
pose proof(proj1 Init)as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a A;pose proof(YiuZ after msg fence owns a Fields A);lia. }
assert(Inside:forall a,watch a ->YB fence(w2n first-w2n fence)a).
{ intros a A;pose proof(YiuZ after msg fence owns a Fields A);unfold YB;lia. }
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
pose proof(YhrD input ctxt s0 k after frame rootRec D Root Layout RootCur)as Logs0.
set(Above:=Yiud frame rootRec).
set(Kept:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a \/Above a ->memory u a=memory after a).
assert(Stack0:Ygu after frame).
{ destruct(YdhD input ctxt s0 k lower after D U' P'
(Yn _ _ _ _ _ _ Root(Yqy after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YF in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;exact Stack0. }
assert(AboveStack:forall a,Yevf frame a ->Above a).
{ intros a A;destruct(Yevg frame rootRec a RootRecord RootGap A)as((Away&_) &Lower).
split;[lia|intros i K;apply Away;cbn[List.In]in K|- *;tauto]. }
pose proof Geo as(BL&LB&OB&AX&_).
assert(LX:w2n log+YJ<=w2n tx)by lia.
set(Bag:=fun(x:state 64 HostMemory.HostMemory)world kb=>Yjc x bs pl rows n bo arr tx log buf msg fence first world kb(fun _ _=>False)).
set(Carry:=fun x=>forall world kb,Bag after world kb ->Bag x world kb).
assert(CarryMove:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Carry x ->Carry y).
{ intros x y Same Dm By Ix w b Old.
apply(YBA x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX);[|exact(Ix w b Old)].
exact(conj(f_equal snd Same)(conj Dm(conj By(fun a _=>f_equal(fun d=>fst d a)Same)))). }
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->Carry post ->YF post frame ->Good post ->Kept post ->Ready post ->Ygu post frame ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rootRec) ->Good last).
{ intros post To Ev Transport Active(Reg&W)Preserve RowsPost StackPost PostCur.
destruct(Yfp4 input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&started&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yax en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock started).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as MStart.
pose proof(Yn _ _ _ _ _ _ ToLaunch Head)as HeadSite.
assert(StackEn:Ya5 en frame rootRec).
{ split;[exact(proj1 Geometry)|split].
- rewrite(f_equal(@globals _ _)In:globals en=globals launch),(proj1 Cells);exact PostCur.
- split;[exact(proj1(proj2(proj2 Geometry)))|].
change(Ygu(Yl en)frame);rewrite In.
exact(YfBQ post launch frame rootRec RootRecord RootGap StackPost(proj1 Cells) (proj2 Cells rootRec PostCur)). }
assert(KeptEn:forall a,watch a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(Older _ _ a Slab(Inside a A))(Preserve a(or_introl A))). }
assert(FieldsEn:YiVK en msg fence owns).
{ apply(YiVL after en msg fence owns Fields).
intros a A;exact(KeptEn a(or_introl A)). }
assert(HighEn:forall a,Above a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(f_equal(fun z=>memory z a)In)
(eq_trans(Yiuf post launch frame rootRec RootRecord RootGap PostCur Cells a A)
(Preserve a(or_intror A)))). }
destruct(Yiue after en frame rootRec msg RootRecord RootGap Logs0 Link HighEn)as(LogsEn&LinkEn).
assert(HeightEn:Yj en frame 16=Word(n2w 0)).
{ refine(eq_trans(HighEn _(AboveStack _(ex_intro _ 16(conj _ eq_refl))))_).
- cbn;auto.
- exact(YhqT input ctxt s0 k after frame D(Yn _ _ _ _ _ _ Root(Yqy after)) (proj1(proj2 Layout))). }
pose proof(Yn _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(StartupOrigin:wrapper_packet_origin start lower(Yi guestFn_frame_start)en msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 Start))))))). }
assert(StartupJournal:forall x,reached(Yi guestFn_frame_start)en(Yi guestFn_move_ether)x ->Ybt x log).
{ intros x Seen;refine(YlU creation_body entry _ x log(proj1 Me0)ltac:(split;reflexivity)_ Journal).
exact(Yn _ _ _ _ _ _ InsideTail(Yn _ _ _ _ _ _ Start Seen)). }
assert(Inputs:YiVK en msg fence owns/\commit_rows en tx fence/\Yj en frame 112=Word msg/\
(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n frame/\YgX en frame(ptr+n2w 103)%w)).
{ split.
*exact FieldsEn.
*split;[exact(RowsExit launch en In(YOz post launch bs tx msg fence first owns h h(proj1 Reg)Prefix HF RowsPost))|].
split;[exact LinkEn|exists rootRec;split].
-- rewrite(f_equal(@globals _ _)In:globals en=globals launch),(proj1 Cells);exact PostCur.
-- split;[rewrite Yq by(pose proof(w2n_lt frame);lia);lia|exact(conj RootGap LogsEn)]. }
pose proof Inputs as(Flds&RowsEn&MsgEn&Logs).
assert(Gplaced:Good started/\Ycl head/\
(forall a,watch a \/YiuY frame a ->memory started a=memory en a)).
{ destruct(Yiuc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv
D U P Nib Sponge Bl Arr Floor StartupOrigin(Yn _ _ _ _ _ _ Root Start)Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L)as(Rs&Ls&Held).
split;[exact(conj Rs Ls)|split;[|exact Held]].
exact(Yfbq start en started head lower frame rootRec rv M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root HeadSite)
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh MStart StackEn RootRecord RootLow RootGap InitRun(fun a K=>Held a(or_intror(or_introl(or_introl K))))). }
apply(Exit finish last Fend).
pose proof(Ygb last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final)as Rf.
destruct Gplaced as(Gstarted&StackHead&Retained).
assert(HighFields:forall a,Yfbj frame a ->memory started a=memory en a)by exact(fun a K=>Retained a(or_intror(or_introl K))).
assert(TargetEq:Yj started msg 32=Yj en msg 32).
{ apply Retained;left;left;right;right;now left. }
assert(Unique:forall ev,YF head ev ->ev=frame).
{ intros ev Key;assert(A:YF head frame).
{ change(YF(Yl head)frame);rewrite Fh;exact(Yfbo en started frame rv MStart(proj1 Geometry)InitRun). }
unfold YF in A,Key;rewrite A in Key;now injection Key. }
assert(EmptyHead:forall ev,YF head ev ->Ybj head ev 16=0).
{ intros ev Key;rewrite(Unique ev Key);unfold Ybj.
assert(Z:Yj head frame 16=Word(n2w 0)).
{ change(Yj(Yl head)frame 16=Word(n2w 0));rewrite Fh.
refine(eq_trans(HighFields _(or_introl(ex_intro _ 16(conj _ eq_refl))))HeightEn);cbn;auto. }
rewrite Z;reflexivity. }
assert(OwnedHead:Ym2 owns head).
{ intros ev Key;rewrite(Unique ev Key).
destruct FieldsEn as(_&_& (dst&Name&Query) &_).
exists msg,dst;split.
- pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
change(w2n hp<=scratchStart)in High;lia.
- split.
+change(Yj(Yl head)frame 112=Word msg);rewrite Fh;exact(eq_trans(HighFields _(or_intror eq_refl))LinkEn).
+split;[change(Yj(Yl head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name)|exact Query]. }
pose proof(Exit started head Fh Gstarted)as Gh.
refine(YiVV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head finish out lower(path_mapped _ _ _ _ Ma HeadSite)Owned Room(conj Gh StackHead)_ Drive T).
intros More Different.
assert(RootQuery:Yi5 head msg owns).
{ intros key Cell.
destruct FieldsEn as(_&_& (dst&Name&Query) &_).
change(Yj(Yl head)msg 32=Word key)in Cell.
rewrite Fh in Cell;change(Yj started msg 32=Word key)in Cell.
rewrite TargetEq,Name in Cell;injection Cell as<-;exact Query. }
assert(RootLocation:Yy7 head msg).
{ apply(YII en head msg).
- change(Yj(Yl head)msg 32=Yj en msg 32);rewrite Fh;exact TargetEq.
- exact(proj1(proj2(proj2(proj2 FieldsEn)))). }
assert(InitialTargets:Yne(Yc0 head) ->YoC head bs msg(Yc0 head)).
{ intro InitialRoot.
assert(Ptr:forall ev,YF head ev ->Yj head ev 112=Word msg).
{ intros ev A;rewrite(Unique ev A).
change(Yj(Yl head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(HighFields _(or_intror eq_refl))LinkEn). }
assert(K:exists key,Yj head msg 32=Word key).
{ destruct FieldsEn as(_&_& (dst&Name&_) &_).
exists dst;change(Yj(Yl head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name). }
destruct K as(dst&Name).
intros ev rec tail(HeadActive&HeadCur&HeadChain).
exact(YiGx head bs msg InitialRoot Ptr(ex_intro _ dst(conj Name(RootLocation dst Name)))ev rec tail(conj HeadActive(conj HeadCur(Yie(Yc0 head)head ev rec _ eq_refl HeadChain)))). }
assert(LaunchLinks:forall child,YF head child ->Ybg head child msg).
{ intros child A;rewrite(Unique child A).
refine(Yiug after head frame rootRec msg fence RootRecord RootGap _ _ _).
- exact(Yiuh input ctxt s0 k lower after frame msg D U' P' Root(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run))Child Named(proj1(proj1(proj1 Fields)))
(Yfp6 after bs tx msg fence first owns(proj1 Init))).
- intros a K;change(memory(Yl head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_introl K))(KeptEn a K)).
- intros a K B;change(memory(Yl head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_intror K))(HighEn a B)). }
assert(LoopJournal:forall x,reached driver head Qba.Yb7 x ->Ybt x log).
{ intros x Seen;refine(YlU creation_body entry _ x log(proj1 Me0)ltac:(split;reflexivity)_ Journal).
exact(Yn _ _ _ _ _ _ InsideTail(Yn _ _ _ _ _ _ HeadSite Seen)). }
pose proof(DriveLinks head out finish HeadSite Drive T Gh Rf StackHead More Different)as Sites.
assert(EntryStorage:lower+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first).
{ intro TimeHead.
destruct StartBag as(world&kb&Prev&EntryBag).
assert(SiteTime:lower<=clock site).
{ pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(Y8R site call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl(ToSite site world kb Prev Path SiteTime EntryBag))as InputBag.
pose proof OpenFrame as[Pin Pout AlignOpen SpanOpen _ _ DomainOpen ByteOpen OlderOpen].
pose proof(YiUM call after cap cap bs pl rows n bo arr tx log buf msg fence first world kb Prev
Pin Pout AlignOpen SpanOpen DomainOpen ByteOpen OpenGlobals BL LX(fun a _=>OlderOpen a)InputBag)as Seed0.
set(X:=fun(_:word 64) (_:N)=>False).
pose proof(Transport world kb(YjFQ after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed0))as Bundle.
pose proof Geo as(Before&LT&BA&AT&_).
assert(After:w2n log+YJ<=w2n tx)by lia.
pose proof(YiUR post launch en h bs pl rows n bo arr tx log buf msg fence first world kb X
Before After HF Cells In Bundle)as Opened.
pose proof(YjFR input ctxt s0 k en started rv bs pl rows n bo arr tx log buf msg fence first world kb X
D(Yn _ _ _ _ _ _ Root Start)InitRun Opened)as Work.
pose proof(YlU creation_body entry _ en log(proj1 Me0)ltac:(split;reflexivity)
(Yn _ _ _ _ _ _ InsideTail Start)Journal)as Names.
destruct(YjFV input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv world kb(fun _ _=>False)D U P Nib Sponge Bl Arr Floor StartupOrigin(Yn _ _ _ _ _ _ Root Start)Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L
ltac:(lia) (proj1 Names)Work(fun _ _ E=>False_rect _ E)
(YjFQ en bs pl rows n bo arr tx log buf msg fence first world kb X Opened))as(_&_&Stored&_).
right;right;left;exists world,kb,(fun _ _=>False).
exact(Y8R started head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fh Stored). }
exact(YiVm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns entry head lower seen(path_mapped _ _ _ _ Ma HeadSite)Owned Room(Yn _ _ _ _ _ _ InsideTail HeadSite)SaveRestore LiveRestore Publish(YiVq input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yay after head
D U P Digit Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root HeadSite Room Sub KeyEnd Geo EmptyHead OwnedHead(Yib7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns
input ctxt s0 k head lower D U P SeedHeads(proj1 M) (Yn _ _ _ _ _ _ Root HeadSite)Digit Sponge Bl Floor Arr(fun x len X=>Sub x len(or_introl X))KeyEnd Geo LoopJournal(proj1(proj1 Gh))RootQuery InitialTargets LaunchLinks EmptyHead(path_mapped _ _ _ _ Ma HeadSite)Owned Room OwnedHead(fun a b op Here=>YO2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
Yay after a b op D U P Digit Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root(Yn _ _ _ _ _ _ HeadSite Here)Room Sub KeyEnd Geo)EntryStorage Sites))). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+exact(CarryMove after post Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)(fun _ _ h=>h)).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
+intros a _;now rewrite(f_equal fst Same:memory post=memory after).
+exact(RowsMove after post Initial Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)RowsAfter).
+exact(YdAW after post frame Same Stack0).
+rewrite(f_equal snd Same:globals post=globals after);exact RootCur.
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(Yn _ _ _ _ _ _ Root Depth)as RootDepth.
assert(Order:Yd8(w2n rootRec)(globals depth)).
{ destruct(YE9 start depth(proj1 M)RootDepth)as(_&current&NameCur&Bound).
rewrite(f_equal snd Eq:globals depth=globals after),RootCur in NameCur;injection NameCur as<-;exact Bound. }
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
set(Tracked:=fun u=>Good u/\Ready u/\Kept u).
assert(KeepExit:forall s t,Yl t=Yl s ->Tracked s ->Tracked t).
{ intros u t E(G&Q&H);split;[exact(Exit u t E G)|split;[exact(RowsExit u t E Q)|intros a A;rewrite(f_equal(@memory _ _)E:memory t=memory u);exact(H a A)]]. }
set(Both:=fun x=>Tracked x/\Carry x).
assert(BothExit:forall s t,Yl t=Yl s ->Both s ->Both t).
{ intros a b FrameB(Tr&I);split;[exact(KeepExit a b FrameB Tr)|].
intros w j Old;exact(Y8R a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX FrameB(I w j Old)). }
assert(Gboth:Both finish).
{ destruct Fields as(((_&_&Env&Empty) &_) &Zero& (key&Addr&Query) &PlaceKey&Sender).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
destruct(YPE raised depth finish frame msg fence v(proj1 Md)ltac:(unfold YF;now rewrite Gl) (Ycg depth frame 112 Md Rec ltac:(lia)eq_refl)ltac:(unfold Yj;now rewrite Mem)ltac:(unfold Yj;now rewrite Mem)ltac:(unfold Yj;now rewrite Mem)Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(BothExit ended finish End).
refine(Yiuu Both frame(fun u t _=>BothExit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(BothExit depth dispatch Frame(conj(conj Gd(conj(RowsMove after depth Initial Eq Dom Byte RowsAfter)_))
(CarryMove after depth Eq Dom Byte(fun _ _ h=>h))))_).
- intros flag fa fb result MapA(Tr&CarryA)Live RunA;split.
2:{ intros w j Old;exact(Yiut flag fa fb frame result bs pl rows n bo arr tx log buf msg fence first w j _
Rec MapA Live RunA BL LX(CarryA w j Old)). }
refine(YhrA Tracked frame Rec _ _ _ flag fa fb result MapA(conj Tr Live)RunA).
*intros u t Mu E Dom' Byte' (G&Q&H);split;[exact(Move u t Mu E Dom' Byte' G)|].
split;[exact(RowsMove u t G E Dom' Byte' Q)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(H a A).
*intros u(((G&_) &_) &_);destruct G as(h&os&fs&ws0&Ptr&Al&Max&_);exists h;auto.
*intros u t h Mu Fr A I Cell((R&W) &Q&H);split.
-- split;[exact(YgM u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mu R Owned Room Fr A I)|exact(Heap u t h R Fr W)].
-- split;[exact(YOz u t bs tx msg fence first owns h h(proj1 R)Prefix Fr Q)|].
intros a[B|B].
2:{ exact(eq_trans(Cell a(proj2 B))(H a(or_intror B))). }
rewrite(table_older_words _ _ _ _ Fr);[exact(H a(or_introl B))|].
pose proof(proj1 R)as(h1&os&fs&ws0' &Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
pose proof(Fits _ _ Owned);pose proof(Range a B);lia.
- unfold YF;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Active.
- split;[exact(Ycg dispatch frame 112 Ms Rec ltac:(lia)eq_refl)|].
unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Link.
- unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Zero.
- unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Addr.
- intros a _;now rewrite Mem.
- intros x fin value Earlier Name Read(((R&W) &Q&H) &CarryX).
pose proof(Yn _ _ _ _ _ _ Depth(Yn _ _ _ _ _ _ ToBody Earlier))as Nested.
pose proof(Yn _ _ _ _ _ _ Root Nested)as ToRead.
assert(O:wrapper_packet_origin start lower(Yi guestFn_get_pre_state_account)x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaO _ _ _ _ Nested)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub(fun a A=>ex_intro _ fence(ex_intro _ _(conj Slab(Inside a A))))Name Query)as Updates.
destruct(YiVD _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiVF _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
split.
2:{ intros world kb Old.
destruct(PlaceKey key Addr)as(Al&Low).
exact(YjFW input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first world kb key packet
D O U P Read ltac:(lia)BL LX ltac:(lia)ltac:(lia)W(Y54 x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(Yej fin bs tx msg fence first _ owns(proj1 Rf) (fun _ _ E=>False_rect _ E))
(CarryX world kb Old)). }
split;[exact(conj Rf Wf)|].
split;[|].
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcGF.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
intros a[A|A];[exact(eq_trans(Kf a A)(H a(or_introl A)))|].
pose proof(proj1 A)as HighCell.
exact(eq_trans(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key a(w2n rootRec)D U P Nib Sponge Bl Arr Floor O RootDepth(Yn _ _ _ _ _ _ ToBody Earlier)Order ltac:(lia)ltac:(lia)Read ltac:(lia)Room Sub Name Query R)
(H a(or_intror A))). }
destruct Gboth as((Gf&RowsF&KeptF) &CarryF).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Done:registered done)by exact(Ygb last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final).
apply(Exit done last End).
destruct(classic(YAf handler))as[Match|No].
{ split;[exact Done|].
refine(Yirv start handler done lower frame msg _ bs tx fence first owns
M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler Slab(proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(proj2(proj2(proj1(proj1 Fields)))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(CarryMove finish post Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact CarryF].
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
*intros a A;rewrite(f_equal fst Same:memory post=memory finish);exact(KeptF a A).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(RowsMove finish post Gf Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact RowsF].
*apply(YdAW finish post frame Same).
apply(YfBR depth finish frame false v(proj1 Md) (YdAW after depth frame Eq Stack0)Body).
intros a A;rewrite(KeptF a(or_intror(AboveStack a A)));now rewrite(f_equal fst Eq:memory depth=memory after).
*rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact RootCur.
Qed.
End QcrE.
Module QcrF.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Theorem YjFZ input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->Yjc entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Yjc s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybf(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(Y9b start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(Yhpb entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(YhpM entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yj entry msg 32=Word key)by(unfold Yj in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y54 z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yjc z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YBA entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybv z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YHr entry z Data Dom Byte Links)as W.
pose proof(Yvn z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y58 z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YnG z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiUN en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(Y8R z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YSP en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y58 m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yd2 _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yi guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YnG fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YlU creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(Y8R last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiUO X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(Y8R fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QcrF.
Module QZu.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QY QT QU Qav QbF QiG Qaj QbG QQ QaK Qab Qai QdB QJ QaV QcVg Q4b QCR Qic Qaa QaR QN QcGs QG Qcu QAl QaA QiI Qcez QcGP QOm Qaq Qar QclA QclB QdX Qan Qdz Q2P QMv Qcba QcbZ Qcr8 QclI QcrE Qaz Q4o QT0 QhQ Qjk Qdt QcrF QwJ QWA.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yh guestAst.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YjFa msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yi guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
Ya en(strlit "msg")msg ->YCe en bs tx log msg fence first owns ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->registered mid ->Yax en ->forall target sender(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
Yj en msg 32=Word target ->Yj en msg 16=Word sender ->Y7 en bs tx msg fence first protected ->Yb6 20 protected target ->Yb6 20 protected sender ->YjFO en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected/\
YjFX en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected start.
End Creation.
Theorem YjFb input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YE bs)+64<=w2n arr+128 ->YbO bs tx log bo arr floor ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YiVH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjFa start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjFM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch(fun st packet stop=>YCe st bs tx log msg fence first(Yah base packet stop)).
Proof.
intros D start U P SeedHeads Digit Nib Sponge Bl Arr Floor KeyEnd Bounds Included Watched Sources en mid val packet stop child owns registered Named Seed0(other&Other&Al&Hold)Origin Root Run Time Room Fit Before Init Final Links Bag.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
specialize(Sources en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init Final Links).
specialize(Watched en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init).
pose proof Seed0 as(Seed&Names&Env&Zero&Loc&SenderSeed).
destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(YhrG en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)as(YKj&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
rewrite SenderCell in Other;injection Other as<-.
set(protected:=fun b len=>owns b len \/YKj b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQJ msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
specialize(Watched target sender YKj TargetCell SenderCell TargetTables TargetQuery SenderQuery).
specialize(Sources target sender YKj TargetCell SenderCell TargetTables TargetQuery SenderQuery).
destruct Watched as(Watched&RouteRows).
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
assert(BroadKey:YhpI en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(YdY en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(Mark:YiVO en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros s t Ms Data Dom Byte Target Eval(R&W).
destruct(YhqH en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
exact(conj Rt(YinB en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval W)). }
assert(Nonce:YiVP en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros s t At Key(R&W)Eval Cut.
exact(YiuM en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected s t(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)At Cut Key R(Protect _ _(or_intror(conj eq_refl eq_refl)))Room W(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop protected
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Eval). }
destruct Sources as(Live&BodySites).
assert(Install:YE6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected child).
{ exact(YHI input ctxt s0 k lower child en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names ltac:(split;reflexivity)
(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Room). }
assert(Restore:YiVQ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros q args s undoBody ls rt r z At Here Enter call Ev Flow Cut(R&W).
exact(YjFP en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected(path_mapped _ _ _ _ M Root)Bounds Live q args s undoBody ls rt r z At Here Enter Ev Flow Cut R W). }
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(YiuU input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room(YjFY input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P SeedHeads(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(apply Protect;left;right;auto)Room Digit Nib Sponge Bl Floor Arr Protect RouteRows KeyEnd Bounds Names(path_mapped _ _ _ _ M Root)
(proj2(proj1(proj2(proj2(proj2 Watched)))))Restore Install(fun u world kb X=>YjFZ input ctxt s0 k lower en u msg packet bs pl rows n bo arr tx log buf fence first owns world kb X
D U P Origin Named Seed0 Links BL ltac:(lia)ltac:(lia)ltac:(lia))Bag BodySites))as Process.
refine(proj2(YiVT en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time(or_introl(or_intror(conj eq_refl eq_refl)))Room _ _ Named(proj1(proj1 Seed))
(conj Env(conj Zero(conj(ex_intro _ target(conj TargetCell TargetQuery))(conj Loc(ex_intro _ sender(conj SenderCell(conj SenderQuery(conj Al(or_introl(or_introl Hold))))))))))_
Watched Mark Nonce Restore Process _(conj(conj TargetTables(proj2 Init))Links))).
unfold child in Root,Run.
+exact(QbG.Yez input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;unfold child in Run;pose proof(YaO _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yi guestFn_process_create_message,en)))<=clock(snd(evaluate(QaK.Ycj,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QAl.YcSV start s t _ fr lower M(Qav.Yae _ _ _ D)_ _(or_introl eq_refl) (Yn _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).
+intros a[Field|[->|[->| ->]]];unfold seen;auto 8.
+intros call fin ptr len value At OriginKey Code Len Small Range Exec Cut Pre.
destruct(YijA en call msg ptr seen protected(or_intror(or_introl eq_refl))
(ex_intro _ target(conj TargetCell TargetQuery))OriginKey)as(dst&Address&Query).
refine(Install call fin ptr len value At _ Code Len Small Range Exec Cut Pre).
exists dst,protected;exact(conj Address(conj(proj1(proj1 Pre))Query)).
Qed.
End QZu.
Module QSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YjFc(s:S)bs tx msg r:=exists hp old fresh warm,Yo s hp/\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\
List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
(forall q,List.In q((old++fresh)++warm) ->Ybd s hp q) /\List.In r((old++fresh)++warm).
Definition YjFd(s:S)bo arr(V owns:word 64->N->Prop)b len:=owns b len \/exists hp,Yo s hp/\YjEr s hp bo arr V b len.
 
Definition YjFe(s:S)bs bo arr c V tx msg:=forall hp,Yo s hp ->YKu s hp bs bo arr c V/\Y2S s hp arr V/\
forall b len,YjEr s hp bo arr V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\
forall r,YjFc s bs tx msg r ->forall q k,YZ r q k ->YV b len q k.
Lemma YjFf(s:S)bs bo arr c V tx msg fence first owns:YjFe s bs bo arr c V tx msg ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first(YjFd s bo arr V owns).
Proof.
intros Res(hp&old&fresh&warm&H&A&Max&X1&X2&X3&X4&X5&B&T&O&R&W& (Items&Pairs) &Unique&Bounds).
destruct(Res hp H)as(_&_&Fresh).
exists hp,old,fresh,warm;do 13(split;[assumption|]);split;[split;[|exact Pairs]|split;[exact Unique|]].
- intros r In;destruct(Items r In)as(Ready&Apart);split;[exact Ready|].
intros b k q l[Old|(h&Hh&Reg)]Seg;[exact(Apart b k q l Old Seg)|].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
apply(proj2(proj2(proj2(Fresh b k Reg)))r);[exists hp,old,fresh,warm;do 4(split;[assumption|]);split;[intros x X;exact(proj1(Items x X))|exact In]|exact Seg].
- intros b k[Old|(h&Hh&Reg)];[exact(Bounds b k Old)|].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Fresh b k Reg)as(F1&F2&F3&_);auto.
Qed.
 
Definition Y3B pl bo raw stable(held:word 64->word_lab 64->Prop)a:=YgR pl bo a \/a=(bo+n2w 32)%w \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/header_word raw a \/header_word stable a \/exists v,held a v.
Theorem YjFg(start site ret:S)lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held:let V:=YiH raw rdata rcap stable sdata scap in
let s:=set_locals ls(dec_clock site)in
let watch:=Y3B pl bo raw stable held in
mapped start ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->YepB bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first ->Yo s packet ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Yc6 bo arr) ->YaT s bs tx msg fence first owns ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) ->
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) ->Yilm start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch ->Yax site ->YkJ bo arr pl rows n bs(fun x=>x=c)site ->Ybt site log ->FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf) ->Yan site bo 40 raw ->Yan site bo 72 stable ->Yj site bo 32=Word rcs ->YHW site raw rdata rn rcap packet ->YHW site stable sdata sn scap packet ->YV raw 24 stable 24 ->YV rdata(8*rcap)stable 24 ->
(forall p v,held p v ->memory site p=v) ->YdW start ret bs arr ->
(forall stop,Y7 ret bs tx msg fence first(Yah owns packet stop) ->Ymf ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->YbR ret bo arr pl rows n bs c ->YjFe ret bs bo arr c V tx msg) ->exists stop,settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop(YjFd ret bo arr V(Yah owns packet stop))held ret.
Proof.
intros V s watch M At Enter Run Cut Layout Hp Cover OwnRec Tables Room Process PLinks CLinks Links Inv Names BufG RawSlot StSlot Rcs RawFit StFit Sep1 Sep2 Held Cache Resv.
pose proof Layout as(Msg&MsgIn&Ptr&Kind&Geo&Sk&J&_&Before).
destruct(Yiln start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first owns watch
M At Enter Run Cut Msg MsgIn Ptr Kind Hp Cover Tables Before Room Process PLinks CLinks(Ycc site s eq_refl Links))as(LinksT&stop&Own&Reg&Keep).
assert(Child:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Child)as Ms.
assert(Mem:forall a,watch a ->memory ret a=memory site a)by(intros a W;exact(Keep a W(Room a W))).
destruct(Yep8 s ret packet bs pl rows n bo arr tx log buf c dir floor msg fence first stop owns
Ms Run(YeaU bo arr pl rows n bs(fun x=>x=c)site s(path_mapped _ _ _ _ M At)eq_refl Inv)Geo Sk J Cover OwnRec Own Reg(fun a E=>Mem a(or_introl E)))as((_&Cat) &Rows).
exists stop.
specialize(Resv stop Own Reg(Cat c eq_refl)).
pose proof Own as(top&_&_&_&Top&_&Lim&_).
destruct(Resv top Top)as(RegC&Clear&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Grow:w2n packet<=w2n top).
{ pose proof Own as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bd).
unfold Yo in Top,Hh;rewrite Top in Hh;injection Hh as<-.
destruct(Bd packet _(or_intror(conj eq_refl eq_refl)))as(_&_&E);lia. }
assert(Fits:forall l d k cp,(l=raw \/l=stable) ->YHW site l d k cp packet ->YHW ret l d k cp top).
{ intros l d k cp Which F;refine(YjE1 site ret l d k cp packet top _(conj Grow Lim)F).
intros a W;apply Mem;unfold watch,Y3B;destruct Which as[-> | ->];tauto. }
split;[|split;[|split;[exact LinksT|split;[|split;[|split;[|split]]]]]].
- split;[exact Cache|exists top;split;[exact Lim|split;[|split;[exact Rows|]]]].
+split;[exact Top|split;[exact(Cat c eq_refl)|]].
split;[destruct RawSlot as(D1&E1);split;[rewrite Dom;exact D1|unfold Yj in*;rewrite Mem;[exact E1|unfold watch,Y3B;tauto]]|].
split;[destruct StSlot as(D1&E1);split;[rewrite Dom;exact D1|unfold Yj in*;rewrite Mem;[exact E1|unfold watch,Y3B;tauto]]|].
split;[exact(Fits _ _ _ _(or_introl eq_refl)RawFit)|split;[exact(Fits _ _ _ _(or_intror eq_refl)StFit)|]].
split;[exact Sep1|split;[exact Sep2|exact(conj RegC Clear)]].
+unfold Yj in*;rewrite Mem;[exact Rcs|unfold watch,Y3B;tauto].
- split;[exact(YjFf ret bs bo arr c V tx msg fence first _ Resv Own)|exact Reg].
- exists top;split;[exact Top|intros b len R;right;exists top;exact(conj Top R)].
- destruct Names as(N1&N2);split.
+rewrite(Yar _ _(proj2(proj1 journal_globals_fixed))(Ybf,s)(proj1 Ms)eq_refl _ _ Run);exact N1.
+rewrite(Yar _ _(proj2(proj2 journal_globals_fixed))(Ybf,s)(proj1 Ms)eq_refl _ _ Run);exact N2.
- change(FLOOKUP(globals ret)YbC=Some(ValWord buf));rewrite(Yar _ _(proj1 builder_key_checks)(Ybf,s)(proj1 Ms) (proj2(proj2(proj2 builder_key_checks)))_ _ Run);exact BufG.
- destruct initialized_tail_checked as(_&_&_&_&_&Table&_).
rewrite(Yar _ _ Table(Ybf,s)(proj1 Ms) (eq_refl:keeps_key sk_key Ydm Ybf=true)_ _ Run);exact Sk.
- intros p v H;rewrite Mem;[exact(Held p v H)|unfold watch,Y3B;right;right;right;right;right;right;exists v;exact H].
Qed.
 
Definition YjFh(start:S) (bo arr bs pl tx log buf:word 64) (floor:N) (msg packet:word 64) (owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop):=w2n msg+176<=w2n packet/\YbO bs tx log bo arr floor/\w2n(YE bs)+64<=w2n bo/\
Yak bs tx/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
QuA.YdN start pl/\w2n pl<=w2n bs/\
forall p v,held p v ->exists b len,owns b len/\YB b len p/\w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b.
Lemma YjFi(start:S)bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held(more:word 64->N->Prop):
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YjFh start bo arr bs pl tx log buf floor msg packet owns held ->
(forall b len,Yah owns packet stop b len ->more b len) ->YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held.
Proof.
intros Base(X1&X2&X3&X4&X5&X6&X7&X8&X9&Held)More.
split;[intros b len[B|B];apply More;[left;exact(Base b len B)|right;exact B]|].
do 9(split;[assumption|]);intros p v H;destruct(Held p v H)as(b&len&O&Rest);exists b,len;split;[apply More;left;exact O|exact Rest].
Qed.
 
Definition YjFj(start site ret:S)lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:=let V:=YiH raw rdata rcap stable sdata scap in
let s:=set_locals ls(dec_clock site)in
let watch:=Y3B pl bo raw stable held in
YepB bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first/\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\
owns bo(Yc6 bo arr) /\
YaT s bs tx msg fence first owns/\
(forall a,watch a ->w2n a+8<=w2n packet) /\
((sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
Yilm start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
(Yax site/\YkJ bo arr pl rows n bs(fun x=>x=c)site/\
Ybt site log/\FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf)) /\
(Yan site bo 40 raw/\Yan site bo 72 stable/\Yj site bo 32=Word rcs/\
YHW site raw rdata rn rcap packet/\YHW site stable sdata sn scap packet/\
YV raw 24 stable 24/\YV rdata(8*rcap)stable 24/\
forall p v,held p v ->memory site p=v) /\
YjFh start bo arr bs pl tx log buf floor msg packet owns held/\
forall stop,Y7 ret bs tx msg fence first(Yah owns packet stop) ->Ymf ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->YbR ret bo arr pl rows n bs c ->YjFe ret bs bo arr c V tx msg.
Theorem loop_geometry_from_message input ctxt s0 k lower out0 en caller cut b env sender fee site ls ret packet
bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yai en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yai en Yeu caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->YnC start b bo arr ->Yj b bo 32=Word rcs ->
(forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached Yai en YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->YdW start caller bs arr ->YjFj start site ret lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yivm start caller bo arr pl rows n bs/\
QEv.Yivj start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache(Layout&Cover&OwnRec&Tables&Room& (Pr&Pl&Cl) & (Links&Inv&Names&BufG) & (L1&L2&Rcs&F1&F2&S1&S2&Held) &Order&Res)Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Out Under)as Root.
pose proof(Yn _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached QG.entry_call start Ybf(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
pose proof(YQ _ _ _ _ Body Me)as Mr.
destruct(YAW _ ret _(proj1 Me)Body)as(o&E&Hp&_);injection E as<-.
assert(CacheR:YdW start ret bs arr).
{ rewrite Eq in Cache;exact Cache. }
destruct(YjFg start site ret lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held
M0 RootS Enter Body Tr Layout Hp Cover OwnRec Tables Room Pr Pl Cl Links Inv Names BufG L1 L2 Rcs F1 F2 S1 S2 Held CacheR Res)as(stop&Done).
set(more:=YjFd ret bo arr(YiH raw rdata rcap stable sdata scap)(Yah owns packet stop))in*.
assert(Wide:YjEw start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held)by(apply(YjFi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns _ _ Cover);[exact Order|intros;now left]).
assert(Grow:forall t,credited bs owns t ->credited bs more t)by(intros t[L|(Al&O)];[now left|right;split;[exact Al|left;left;exact O]]).
assert(World:forall w,FLOOKUP(globals ret)(strlit "ws")=Some(ValWord w) ->QuA.YdN start w).
{ intros w W;refine(YjFF input ctxt s0 k Yeu caller w D _(Yn _ _ _ _ _ _ Root Msg)_);[vm_compute;reflexivity|rewrite Eq;exact W]. }
refine(YjFH input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held
D U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Wide _ Sender(Grow _ Sd)Env Fee(Grow _ Fd)).
rewrite Eq;refine(YjF2 start ret _ bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held Wide Mr _ _ _ _ World Done);intros;reflexivity.
Qed.
End QSE.
Module Q0A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QwL QaA QaI QPm QaW QbF.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS QUD QSE Qcr7 QtL QiG Qm0 QrD QaR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjFk(s:S)hp tab parts b len:YTz s hp tab 20 24 parts b len ->24<=len.
Proof.
intros(ks&ns&ord&pos&cap&_&_&Cap&_&_& [(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]]);lia.
Qed.
 
Definition reads_clear(t:S)bs pl rows n bo arr tx log buf c dir floor msg packet bytes(V:word 64->N->Prop):=YT1 t bs pl rows n bo arr tx log buf c dir floor packet bytes(fun hp parts records zones=>(forall b len,V b len ->Ycx parts records zones b len) /\
YAN t hp parts records zones msg) /\
(forall hp r,Yo t hp ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->YaB t hp r ->Yaw V r/\
forall warm,List.Forall2(YaR t msg)message_access_rows warm ->
(forall q,List.In q warm ->Ybd t hp q) ->forall q,List.In q warm ->Yaw(YZ r)q) /\
forall hp w item,Yo t hp ->YbX t hp w item ->forall b len,YZ item b len ->w2n arr+128<=w2n b ->
(forall p k,V p k ->YV p k b len) /\
forall r,YjFc t bs tx msg r ->forall q k,YZ r q k ->YV b len q k.
 
End Q0A.
Module QcrG.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QY QT QU QT0 Qdz QOm QcGP QcGE QcGO Qav QbF Qan QZ Qaj QaD QQ QcGB QDD Qab Qai QbQT QcGr QdB QJ QaV Qac Qah QZi QcGN QCR QcGH QcN QKZ QcGC Qic QiI Qb3o QcGF Qaa QaR Qaq QhQ QG Qaz QdX QaN Qdm QcH.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import FunctionalExtensionality PropExtensionality.
Import Q4o Qbs Qcm QaI Qas QiG QkN QcGa QcGZ Q7w Q9Z Qb2z QbQX Q91 QcGM QcGB QcGA.
 
Definition YjFl(bs a:word 64):=88<=w2n a/\w2n a<=w2n bs.
Lemma YjFm bs pl lo rows n log bo arr builder tx r:YjFl bs pl ->YjFl bs lo ->Yaw(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)r ->Yaw(Ydo(Ybq bs lo rows n log bo arr builder tx)tx)r.
Proof.
intros P[L H]A b len c k B C.
destruct B as[[Q|[[-> ->]|Q]]|Q].
- apply A;[left;left;exact Q|exact C].
- specialize(A(n2w 88) (w2n bs+80-88)c k(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))C).
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in A;lia.
- apply A;[left;right;right;exact Q|exact C].
- apply A;[right;exact Q|exact C].
Qed.
Definition YjFn {F}(bs pl:word 64)(s:state 64 F):=YT1 s bs pl.
Lemma YjFo {F} bs pl lo:YjFl bs pl ->YjFl bs lo ->
@YjFn F bs pl= @YjFn F bs lo.
Proof.
intros P L.
repeat(apply functional_extensionality_dep;intro).
unfold YjFn,YT1,Yc1.
cbv zeta.
match goal with|- context[Yaw(Ydo(Ybq bs pl ?rs ?n ?lg ?bo ?arr ?b ?tx) ?tx)] =>assert(E:Yaw(Ydo(Ybq bs pl rs n lg bo arr b tx)tx)=Yaw(Ydo(Ybq bs lo rs n lg bo arr b tx)tx))by(apply functional_extensionality_dep;intro r;apply propositional_extensionality;split;apply YjFm;assumption)end.
rewrite E;reflexivity.
Qed.
Lemma YjFp {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjFl bs pl ->YjFl bs lo ->YhrH start lower bo arr pl rows n bs ws=YhrH start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold YhrH,YhqC,YhqA,Yhq8,YhrE,Yhqk,Yhqi,Yhqf,Yhqd,Yhqc,Yg8D,Yevl,YeoS,Yg8g,YfDj,Ybs,Ymf.
change(@YT1 F)with(fun s b p=>@YjFn F b p s).
cbv beta.
rewrite(@YjFo F bs pl lo P L);reflexivity.
Qed.
Lemma YjFq {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjFl bs pl ->YjFl bs lo ->YiVH start lower bo arr pl rows n bs ws=YiVH start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold YiVH,YiVG,Yhpm,Yhpi,Yhph,Yhpu,Yhps,Yhpq,Yhpr,Ybs,Ymf.
change(@YT1 F)with(fun s b p=>@YjFn F b p s).
cbv beta.
rewrite(@YjFo F bs pl lo P L);reflexivity.
Qed.
Import QSv.
Lemma YjFr {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjFl bs pl ->YjFl bs lo ->Yert start lower bo arr pl rows n bs ws=Yert start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold Yert,Ymf.
change(@YT1 F)with(fun s b p=>@YjFn F b p s).
cbv beta.
rewrite(@YjFo F bs pl lo P L);reflexivity.
Qed.
End QcrG.
Module Q7t.
Import QeT QvP Qcb Q39.
Import Qbh QcI QTf Qca QRk QLK Qcp QQO Q4o QZ.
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
Import QDp Qdz QOm QbF Qan Qaj QbG QQ QUu QM4 Qwu Qbr QPb QSx Qab Qai Qaf QJ QXF QgF QSv QCR QN Qaq QhQ QG Qaz Qbo QdX Qjk Qdt Qny QqA QMn Qod Q2u Qcu QTV QU QaA Qar.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaA Qar QY QU Qdz QbF Qjn QRx Qaj QQ QdJ QM4 Qmi QSS Qbr Qw1 QP9 QSx QQs Qab Qai QJ QQP QHh QYd QR0 QIz QgF Qic Qc0 Qa4 QN QG Qaz Qae QiB QFE Qtn QXp QiI Qag Qa7 Qgo QeH QGe QaR.
Import alignment.
Import Qc0 Qic QP9 QFE Qtn Qjn Qmi QaD Qa4.
Import panLang.
Import Q5x QAp Q4D QZt QJq Q4b QZu QT0 QY.
 
Import QcrG.
Theorem low_children_from_calls lo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yax site ->forall env0,Y4S start site env0(lower+1) ->Yzm site tx log ->
(exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->owns key 24 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YhA start lo ->Ybc start lo ->w2n YG<=w2n lo ->w2n lo<=w2n pl ->
(forall b len,YS bs lo rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall a,watch a ->w2n lo<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YepB bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->Ybt site log/\YbO bs tx log bo arr floor ->YaT entry bs tx msg fence first owns ->Y9y site bs tx fence ->storage_before site tx fence ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->QM4.YL0 site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelK site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->
(sourceBase<=w2n ptr ->YjFK start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YhrH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjFa start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->
(sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
Yilm start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P SeedHeads Digit Nib Sponge PlBefore Order SiteLinks env0 Via Owner(pl0&rs0&n0&bo0&arr0&buf0&Earlier)entry
Sender SenderCell SenderAligned SenderOwned Cover DigL NibL SpL Lpl CoverL WatchAll At Enter Run Cut Layout JournalLayout Tables Cold Storage0 Seed Warm SenderRegion Empty Dest Safe Joint Create Steps.
pose proof(fun Low=>YjFL start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(Joint Low))as Views.
destruct JournalLayout as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(F88:88<=w2n YG)by(vm_compute;discriminate).
assert(BaseP:YjFl bs pl)by(unfold YjFl;lia).
assert(BaseL:YjFl bs lo)by(unfold YjFl;lia).
rewrite(YjFp start lower bo arr pl lo rows n bs ws BaseP BaseL)in Create.
pose proof(YiVI input ctxt s0 k lower bo arr lo rows n bs ws msg tx log buf dir floor fence first owns
watch D U P DigL NibL SpL ltac:(lia)ltac:(lia)ltac:(lia)
(fun a W=>proj1(WatchAll a W))CoverL(fun a W=>proj1(proj2(WatchAll a W)))Geometry(fun a W=>proj1(proj2(proj2(WatchAll a W))))ltac:(lia) (fun a W=>proj1(proj2(proj2(proj2(WatchAll a W)))))Create)as Watched.
rewrite<-(YjFq(set_clock k s0)lower bo arr pl lo rows n bs ws BaseP BaseL)in Watched.
pose proof(YjFN input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns
watch(fun en packet stop=>Y1b en bs tx msg fence first(Yah owns packet stop) /\Yvd en tx fence/\Ybt en log/\YhpG en msg fence/\Yj en msg 24=Word(n2w 0) /\Yy7 en msg/\YL0 en bs tx msg fence first)_ D U P Nib Sponge PlBefore ltac:(lia)ltac:(lia)Cover(fun _ _ _ Facts=>conj(proj1 Facts)(conj(proj1(proj2(proj2 Facts)))(proj1(proj2(proj2(proj2(proj2(proj2 Facts))))))))
(YjFb input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns
watch D U P SeedHeads Digit Nib Sponge PlBefore ltac:(lia)ltac:(lia)ltac:(lia)Geometry Cover Watched Steps))as Links.
split.
- intros Low;refine(YfpV input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls
msg tx log buf dir floor fence first owns watch _ _(conj Buf(conj Fit Floor))Seed Warm _).
+refine(YfpY input ctxt s0 k lower bo arr pl rows n bs ws D U P msg tx log buf dir floor fence first owns
watch _ _(proj1(Views Low))).
*apply Cover;right;auto.
*intros a _ _ W;exact(conj(proj2(proj2(proj2(proj2(WatchAll a W)))))(proj1(proj2(WatchAll a W)))).
+intros a _ _ W;exact(proj2(proj2(proj2(proj2(WatchAll a W))))).
+assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))].
- split.
{ intros Low;refine(Yiry input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch(conj Buf(conj Fit Floor))Seed Warm _(YjFJ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch D U P
ltac:(apply Cover;right;auto) (proj1(Views Low)) (proj2(Views Low)))).
assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))]. }
intros route last packet stop base registered Origin Visit Body Time Named Zero Out Room Span Before Prefix Keys ZeroEntry GKeep ToRoute Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YhrJ input ctxt s0 k lower bo arr lo rows n bs ws msg tx log buf dir floor fence first owns
watch D U P DigL NibL SpL ltac:(lia)ltac:(lia)ltac:(lia)
(fun a W=>proj1(WatchAll a W))CoverL(fun a W=>proj1(proj2(WatchAll a W)))Geometry(fun a W=>proj1(proj2(proj2(WatchAll a W))))ltac:(lia) (fun a W=>proj1(proj2(proj2(proj2(WatchAll a W)))))Create)as Children.
rewrite<-(YjFr(set_clock k s0)lower bo arr pl lo rows n bs ws BaseP BaseL)in Children.
refine(YiLq start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns
watch _(fun s packet stop=>YCe s bs tx log msg fence first(Yah owns packet stop)) (fun s t packet stop=>YhrI s t bs tx log msg fence first _)M _ Cover Links Children route last packet stop Origin Visit Body Time Named Zero Out Room Span Before _ _ _ _ Init).
+exact(Yez input ctxt s0 k QG.entry_call QG.entry_call start(strlit "evm_empty")D(reached_root _ _) (or_introl eq_refl)).
+intros lc rt Call.
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
pose proof(QM4.Yg5S site route bs tx msg fence first packet stop SenderRegion SFrame Room)as SRoute.
assert(SCall:QM4.YL0(set_locals lc(dec_clock route))bs tx msg fence first)by exact(YhpC route(set_locals lc(dec_clock route))_ _ _ _ _ eq_refl SRoute).
split;[|split;[exact(Yeoq site route ls tx msg bs fence first packet stop owns Storage0 Cold Tables ltac:(apply Cover;left;left;right;right;right;right;right;auto)Prefix Room)|exact(conj(YlU Ybf entry _ route log(proj1(path_mapped _ _ _ _ M At))ltac:(split;reflexivity)ToRoute Jnames) (conj(YhpP site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Zero) (conj Zero(conj(YhpQ site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Zero)SCall))))]].
exact(YhpL site route ls ptr bs tx msg fence first packet stop owns(YP _ _(proj1 M)_ _ Visit)ltac:(apply Cover;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Zero lc rt Call).
+exists key;split;[|split;[exact SenderAligned|exact SenderOwned]].
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
unfold Yj;rewrite(table_older_words _ _ _ _ SFrame);[exact SenderCell|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+assert(E:ptr=n2w 0)by(rewrite Target in ZeroEntry;now injection ZeroEntry).
assert(Cache:Ync entry bs pl rows n bo arr tx log buf msg fence first).
{
destruct(YiLv start site env0(lower+1)bs pl rows n bo arr tx log buf msg fence first owns
pl0 rs0 n0 bo0 arr0 buf0 M Via ltac:(lia)Tables Cover Warm Earlier)as(w&item&Gaps&Placed&Live&Sep&Rt).
exists w,item;refine(conj Gaps(conj Placed(conj(Yqc site entry w item Live eq_refl eq_refl eq_refl)(conj Sep _)))).
destruct Rt as(h&past&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&Group&ND&Bounds).
exists h,past,fresh,warm;exact(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(YkI site entry h h _ _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl))
(conj ND Bounds))))))))))))))). }
assert(History:Yzm entry tx log).
{ destruct Owner as(Hist&Targets);split;[|exact Targets].
intros h j Hp Count off Member.
destruct(Hist h j Hp Count off Member)as(r&Slot&Row&Apart&Keys0).
exists r;exact(conj Slot(conj(Yib site entry h r eq_refl Row)(conj Apart Keys0))). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge PlBefore)).
destruct(YiLr entry bs pl rows n bo arr tx log buf msg fence first owns Tables
Cover LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage0 History Cache)as(world&kb&X&Old);exists world,kb,X.
destruct Prefix as[Hp New Al Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiUM entry route packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Al Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old).
+intros a b Eq(world&kb&X&Old);exists world,kb,X.
destruct Geometry as(BL&LB&BA&AX&_).
exact(Y8R a b bs pl rows n bo arr tx log buf msg fence first world kb X BL ltac:(lia)Eq Old).
Qed.
Theorem wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yax site ->forall env0,Y4S start site env0(lower+1) ->Yzm site tx log ->
(exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->owns key 24 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YepB bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->Ybt site log/\YbO bs tx log bo arr floor ->YaT entry bs tx msg fence first owns ->Y9y site bs tx fence ->storage_before site tx fence ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->QM4.YL0 site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelK site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->
(sourceBase<=w2n ptr ->YjFK start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YhrH start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjFa start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->
(sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
Yilm start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier entry Sender Cell Al Own Cover.
exact(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first owns watch
D U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier Sender Cell Al Own Cover Digit Nib Sponge(N.le_refl _)Cover).
Qed.
End Q7t.
Module QcrH.
Import Qgx Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcN QiL QaR QIG QBZ QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QJh Qb4 QM2.
Definition YjFs {F}(after:state 64 F)(p:prog 64)(en:state 64 F):=p=Yi guestFn_frame_start ->exists launch,reached Yay after Yce launch/\
reached Yce launch(Yi guestFn_frame_start)en/\
Yl en=Yl launch.
Import Qav QbFF QbFE Qce QdZ Qcr QbJo Q0k.
Theorem YjFt(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after ->
(forall s t,Yl t=Yl s ->Q s ->Q t) ->
(forall s t h,registered s ->table_heap_frame s t h h ->Yfp3 s t ->Q s ->Q t) ->
(forall st,Q st ->track ->Ygu st frame/\Yj st frame 16=Word(n2w 0)) ->
(forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Y0u st frame(w2n rec+104)) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yi guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaY \/p=Yi guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycl en/\Yf96 en frame/\Yj en frame 16=Word(n2w 0) /\YF en frame/\Yj en frame 112=Word msg) ->registered en ->(registered z/\forall a,watch a ->memory z a=memory en a) /\(track ->p=YaY ->Yj z frame 112=Word msg) /\(p=YaY ->Q z) /\(track ->p=Yi guestFn_frame_start ->(forall a,Yfbj frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y0u z frame(w2n rec+104)))) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->YfpC after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s/\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycp _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y3T after p en frame r ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->(track ->p=Yi guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaY \/p=Yi guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycl en/\Yf96 en frame/\Yj en frame 16=Word(n2w 0) /\YF en frame/\Yj en frame 112=Word msg) ->Good en ->Good z/\(track ->p=YaY ->Yj z frame 112=Word msg) /\(p=YaY ->Q z) /\(track ->p=Yi guestFn_frame_start ->(forall a,Yfbj frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y0u z frame(w2n rec+104)))).
{ intros p en r z Kind Direct To Ev StartLink Extra Placed[Reg W].
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind Direct To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End&Same) &SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->(track ->Yj post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg&W).
destruct(Yfp4 input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b&len&R&Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn&Fr&Empty&rec&Name&Low&Gap).
assert(StackEn:track ->Ya5 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(Yfbp en mid rec rv Me Name InitRun). }
assert(HeightField:Yevf frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,Yfbj frame a ->memory mid a=memory en a) ->track ->Yj head frame 16=Word(n2w 0) /\YF head frame/\Yj head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yj(Yl head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YF(Yl head)frame);rewrite Fh;exact(Yfbo en mid frame rv Me ActiveEn InitRun)|].
change(Yj(Yl head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head/\(track ->Ycl head/\Yf96 head frame/\Yj head frame 16=Word(n2w 0) /\YF head frame/\Yj head frame 112=Word msg)).
{ destruct(classic(YjR en frame))as[IsQuiet|NQ].
- split.
+destruct(Quiet IsQuiet)as(R&K);split;[exact R|intros a A;destruct(Away a A)as(b&len&Rb&Fit);exact(eq_trans(K b len a Rb Fit)(W a A))].
+intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(YdAH en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(Yfbk frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(Yf95 mid head frame _(f_equal memory Fh)
(YfpE en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya5(Yl head)frame rec);rewrite Fh.
exact(YdCM en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y3T after(Yi guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(fun _=>ex_intro _ launch(conj ToLaunch(conj Entry In))) (Yn _ _ _ _ _ _ ToLaunch Entry)InitRun(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)as(Gmid&_&_&Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(Yf95 mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(Yfbq start en mid head lower frame rec rv M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToLaunch Head))
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _ ltac:(intros Bad;discriminate Bad) (Yn _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+intro _T;unfold Yj;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+exact(MoveQ after post Init Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)InitQ).
+exact(Move after post Ma Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y3T after YaY depth frame(Ydy raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind ltac:(intros Bad;discriminate Bad)Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf&DepthLink&Qfinish&_).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD&WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*intro T;unfold Yj;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
Theorem YjFu input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->YfpC after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YjFt False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind Direct To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind Direct To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.
Theorem YjFv input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YjFu input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K Direct At Ev Time0 _;exact(Sites p en r z K Direct At Ev Time0).
-
intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QcrH.
Module QcrI.
Import QcrH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
Definition YjFw msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YrP after msg bs ->YNu after msg stop ->registered after ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z/\forall a,watch a ->memory z a=memory en a) /\
(p=YaY ->(exists v,r=Ydy true v) ->scan en ->scan z).
Definition YjFx msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,YjFw msg tx log buf dir floor fence first base watch after last frame packet stop.
End RegisteredTail.
Theorem YjFy input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),base fence(w2n first-w2n fence) ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg/\exists b len,base b len/\YB b len a) ->YjFx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YfpU start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(YjFv input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b&len&R&Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind Direct To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)Direct To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaO _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yyd after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)(YbD _ _ _ _ Depth)(Qbg.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaO _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y3T after YaY depth frame(Ydy true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites YaY depth _ finish(or_introl Kind)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA handler msg).
{ refine(Yyd finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YQ _ _ _ _ Body Md)_ _ _ _ Slab Sf);
[exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(YAf handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&End&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exact(proj1(Sites Yj6 handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))ltac:(intros Bad;discriminate Bad)Entry Handler ltac:(lia)RegH)). }
destruct(Ycp _ _ _ U P)as(U' &P').
destruct(YevA start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns
M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia)
(proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result&_) &Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End QcrI.
Module QcrJ.
Import QcrI QcrH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YjFz {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yirw after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z ->Yax en ->Yax z.
Theorem YjG0 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->base fence(w2n first-w2n fence) ->YjFx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjFz start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yirx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros D start U P Slab Writers Sites after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA Final Links.
specialize(Sites after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA).
destruct ContextA as(Scan&Pl&Bo&ArrTx&Recipient&FreeHead).
specialize(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init).
set(Good:=fun s=>registered s/\Yax s).
assert(Initial:Good after)by exact(conj Init Links).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycp _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc s t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yax s ->Yax t).
{ intros s t h(Tables&_) [H T A S B G Dom Byte Keep].
pose proof Tables as(hp&os&fs&ws0&Ptr&_&_&_&_&_&Low&High&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
refine(Yf3e s t bs tx msg fence first h h owns h 0 Tables H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _).
intros x Bound _;exact(Keep x Bound). }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap s t hp(conj Group Cat)Fr W)]. }
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Good post ->Yax last).
{ intros post To Ev Active(Reg&W).
destruct(Yfp4 input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yax en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock mid).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
assert(Gmid:Good mid).
{ destruct(classic(YjR en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeFq en mid frame rec rv hp Yrf handler_catalog_keys ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
split;[|exact(Heap en mid hp RegEn Framed L)].
refine(YgM en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me RegEn Owned Room Framed _ _);apply K;cbn;tauto.
- pose proof(Yn _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(Direct:YjFs after(Yi guestFn_frame_start)en)by exact(fun _=>ex_intro _ launch(conj ToLaunch(conj Entry In))).
assert(K:Y3T after(Yi guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Direct Start InitRun Time RegEn)))as R.
split;[exact R|exact(Sites _ en _ mid(or_introl K)Direct
Start InitRun Time RegEn R L)]. }
destruct Gmid as(Rm&Lm).
apply(Ycc finish last Fend).
exact(Sites driver head(Some(panSem.Return out))finish(or_introl(or_intror(conj(or_introl eq_refl)(ex_intro _ out eq_refl))))ltac:(intros Bad;discriminate Bad) (Yn _ _ _ _ _ _ ToLaunch Head)Drive T(Ygb mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fh Rm)
(Ygb last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final)
(Ycc mid head Fh Lm)). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaO _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(K:Y3T after YaY depth frame(Ydy raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia) (proj1 Gd))))as R.
pose proof(conj R(Sites _ depth _ finish(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia) (proj1 Gd)R(proj2 Gd)))as Gf.
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaO _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
apply(Ycc done last End).
destruct(classic(YAf handler))as[Match|No].
{ refine(Yirv start handler done lower frame msg _ bs tx fence first owns
M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler(or_introl Slab) (proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
assert(SlabOwned:owns fence(w2n first-w2n fence))by(left;exact Slab).
pose proof(Yyd after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte SlabOwned Scan)as Sd.
pose proof(proj2(Writers _ _ _ _(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia)(proj1 Gd))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(Yyd finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YQ _ _ _ _ Body Md) (f_equal(@memory _ _)Same) (f_equal(@globals _ _)Same)
(f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)SlabOwned Sf)as Sh.
exact(Sites _ handler _ done(or_intror(conj eq_refl(conj No(conj Live(conj N(conj Sh(conj Auth eq_refl)))))))ltac:(intros Bad;discriminate Bad)Entry Handler ltac:(lia)RegH(Ygb last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final)WordsH).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
End QcrJ.
Module QcrK.
Import QcrI QcrJ QcrH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY Qky QU QbF QiG QaF QfG Qdj Qe2 Qwu Qjz QBZ QJ QAp Q4D QJh QeJ Qic Qe9 QaR QN QG QdL Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YjG1 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) :=forall after last frame packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yirw after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjFs after p en ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z/\forall a,watch a ->memory z a=memory en a) /\
(p=YaY ->(exists v,r=Ydy true v) ->scan en ->scan z) /\
(Yax en ->Yax z).
Theorem YjG2 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:YjG1 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjFx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch/\
YjFz start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros Joint;split.
- unfold YjFx,YjFw;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Scan Pl Bo ArrTx Recipient FreeHead Init p en r z Kind Direct To Ev Time Reg.
destruct(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init(conj Scan(conj Pl(conj Bo(conj ArrTx(conj Recipient FreeHead)))))p en r z Kind Direct To Ev Time Reg)as(Returned&Raise&_).
exact(conj Returned Raise).
- unfold YjFz;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind Direct To Ev Time Reg _.
exact(proj2(proj2(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind Direct To Ev Time Reg))).
Qed.
End QcrK.
Module QcrL.
Import QcrI QcrK QcrJ QeT QvP Qcb Q39.
Import Qbh QcI QTf Qca QRk QLK Qcp QQO Q4o QZ.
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
Import QDp Qdz QOm QbF Qan Qaj QbG QQ QUu QM4 Qwu Qbr QPb QSx Qab Qai Qaf QJ QXF QgF QSv QCR QN Qaq QhQ QG Qaz Qbo QdX Qjk Qdt Qny QqA QMn Qod Q2u Qcu QTV QU QaA Qar.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaA Qar QY QU Qdz QbF Qjn QRx Qaj QQ QdJ QM4 Qmi QSS Qbr Qw1 QP9 QSx QQs Qab Qai QJ QQP QHh QYd QR0 QIz QgF Qic Qc0 Qa4 QN QG Qaz Qae QiB QFE Qtn QXp QiI Qag Qa7 Qgo QeH QGe QaR.
Import alignment.
Import Qc0 Qic QP9 QFE Qtn Qjn Qmi QaD Qa4.
Import panLang.
Import Q5x QAp Q4D QZt QJq Q4b QZu QT0 QY.
Definition YjG3(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch:=Yert start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun en packet stop=>Y1b en bs tx msg fence first(Yah owns packet stop) /\Yvd en tx fence/\Ybt en log/\YhpG en msg fence/\Yj en msg 24=Word(n2w 0) /\Yy7 en msg/\YL0 en bs tx msg fence first)
(fun st packet stop=>YCe st bs tx log msg fence first(Yah owns packet stop)).
Definition YjG4(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch:=YjFM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun st packet stop=>YCe st bs tx log msg fence first(Yah owns packet stop)).
 
Import QcrG.
Theorem low_children_from_calls lo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yax site ->forall env0,Y4S start site env0(lower+1) ->Yzm site tx log ->
(exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->owns key 24 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YhA start lo ->Ybc start lo ->w2n YG<=w2n lo ->w2n lo<=w2n pl ->
(forall b len,YS bs lo rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall a,watch a ->w2n lo<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YepB bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->Ybt site log/\YbO bs tx log bo arr floor ->YaT entry bs tx msg fence first owns ->Y9y site bs tx fence ->storage_before site tx fence ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->QM4.YL0 site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelK site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->
(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YjG3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjG4 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->
(sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
Yilm start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P SeedHeads Digit Nib Sponge PlBefore Order SiteLinks env0 Via Owner(pl0&rs0&n0&bo0&arr0&buf0&Earlier)entry
Sender SenderCell SenderAligned SenderOwned Cover DigL NibL SpL Lpl CoverL WatchAll At Enter Run Cut Layout JournalLayout Tables Cold Storage0 Seed Warm SenderRegion Empty Dest Safe Joint Create Steps.
pose proof(fun Low=>YjG2 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(Joint Low))as Views.
destruct JournalLayout as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
pose proof(YjFN input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns
watch(fun en packet stop=>Y1b en bs tx msg fence first(Yah owns packet stop) /\Yvd en tx fence/\Ybt en log/\YhpG en msg fence/\Yj en msg 24=Word(n2w 0) /\Yy7 en msg/\YL0 en bs tx msg fence first)_ D U P Nib Sponge PlBefore ltac:(lia)ltac:(lia)Cover(fun _ _ _ Facts=>conj(proj1 Facts)(conj(proj1(proj2(proj2 Facts)))(proj1(proj2(proj2(proj2(proj2(proj2 Facts))))))))Steps)as Links.
split.
- intros Low;refine(YfpV input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls
msg tx log buf dir floor fence first owns watch _ _(conj Buf(conj Fit Floor))Seed Warm _).
+refine(YjFy input ctxt s0 k lower bo arr pl rows n bs ws D U P msg tx log buf dir floor fence first owns
watch _ _(proj1(Views Low))).
*apply Cover;right;auto.
*intros a _ _ W;exact(conj(proj2(proj2(proj2(proj2(WatchAll a W)))))(proj1(proj2(WatchAll a W)))).
+intros a _ _ W;exact(proj2(proj2(proj2(proj2(WatchAll a W))))).
+assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))].
- split.
{ intros Low;refine(Yiry input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch(conj Buf(conj Fit Floor))Seed Warm _(YjG0 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch D U P
ltac:(apply Cover;right;auto) (proj1(Views Low)) (proj2(Views Low)))).
assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))]. }
intros route last packet stop base registered Origin Visit Body Time Named Zero Out Room Span Before Prefix Keys ZeroEntry GKeep ToRoute Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(YiLq start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns
watch _(fun s packet stop=>YCe s bs tx log msg fence first(Yah owns packet stop)) (fun s t packet stop=>YhrI s t bs tx log msg fence first _)M _ Cover Links Create route last packet stop Origin Visit Body Time Named Zero Out Room Span Before _ _ _ _ Init).
+exact(Yez input ctxt s0 k QG.entry_call QG.entry_call start(strlit "evm_empty")D(reached_root _ _) (or_introl eq_refl)).
+intros lc rt Call.
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
pose proof(QM4.Yg5S site route bs tx msg fence first packet stop SenderRegion SFrame Room)as SRoute.
assert(SCall:QM4.YL0(set_locals lc(dec_clock route))bs tx msg fence first)by exact(YhpC route(set_locals lc(dec_clock route))_ _ _ _ _ eq_refl SRoute).
split;[|split;[exact(Yeoq site route ls tx msg bs fence first packet stop owns Storage0 Cold Tables ltac:(apply Cover;left;left;right;right;right;right;right;auto)Prefix Room)|exact(conj(YlU Ybf entry _ route log(proj1(path_mapped _ _ _ _ M At))ltac:(split;reflexivity)ToRoute Jnames) (conj(YhpP site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Zero) (conj Zero(conj(YhpQ site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Zero)SCall))))]].
exact(YhpL site route ls ptr bs tx msg fence first packet stop owns(YP _ _(proj1 M)_ _ Visit)ltac:(apply Cover;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Zero lc rt Call).
+exists key;split;[|split;[exact SenderAligned|exact SenderOwned]].
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
unfold Yj;rewrite(table_older_words _ _ _ _ SFrame);[exact SenderCell|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia.
+assert(E:ptr=n2w 0)by(rewrite Target in ZeroEntry;now injection ZeroEntry).
assert(Cache:Ync entry bs pl rows n bo arr tx log buf msg fence first).
{
destruct(YiLv start site env0(lower+1)bs pl rows n bo arr tx log buf msg fence first owns
pl0 rs0 n0 bo0 arr0 buf0 M Via ltac:(lia)Tables Cover Warm Earlier)as(w&item&Gaps&Placed&Live&Sep&Rt).
exists w,item;refine(conj Gaps(conj Placed(conj(Yqc site entry w item Live eq_refl eq_refl eq_refl)(conj Sep _)))).
destruct Rt as(h&past&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&Group&ND&Bounds).
exists h,past,fresh,warm;exact(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(YkI site entry h h _ _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl))
(conj ND Bounds))))))))))))))). }
assert(History:Yzm entry tx log).
{ destruct Owner as(Hist&Targets);split;[|exact Targets].
intros h j Hp Count off Member.
destruct(Hist h j Hp Count off Member)as(r&Slot&Row&Apart&Keys0).
exists r;exact(conj Slot(conj(Yib site entry h r eq_refl Row)(conj Apart Keys0))). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge PlBefore)).
destruct(YiLr entry bs pl rows n bo arr tx log buf msg fence first owns Tables
Cover LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage0 History Cache)as(world&kb&X&Old);exists world,kb,X.
destruct Prefix as[Hp New Al Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiUM entry route packet stop bs pl rows n bo arr tx log buf msg fence first world kb X
Hp New Al Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old).
+intros a b Eq(world&kb&X&Old);exists world,kb,X.
destruct Geometry as(BL&LB&BA&AX&_).
exact(Y8R a b bs pl rows n bo arr tx log buf msg fence first world kb X BL ltac:(lia)Eq Old).
Qed.
Theorem wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val
key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yax site ->forall env0,Y4S start site env0(lower+1) ->Yzm site tx log ->
(exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in
Ya site(strlit "sender")key ->Yj site msg 16=Word key ->aligned 3 key ->owns key 24 ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YepB bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->Ybt site log/\YbO bs tx log bo arr floor ->YaT entry bs tx msg fence first owns ->Y9y site bs tx fence ->storage_before site tx fence ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->QM4.YL0 site bs tx msg fence first ->(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) ->
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelK site msg msg)) ->
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) ->
(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YjG3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjG4 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->
(sourceBase<=w2n ptr ->YepC start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->Yill start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\
Yilm start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier entry Sender Cell Al Own Cover.
exact(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first owns watch
D U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier Sender Cell Al Own Cover Digit Nib Sponge(N.le_refl _)Cover).
Qed.
End QcrL.
Module QGm.
Import QcrK QcrJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QAV QST Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A QcrL Qcm.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YjG5(bo arr pl rows n bs raw stable tx log buf:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop):YbO bs tx log bo arr floor ->Yak bs tx ->w2n(YE bs)+64<=w2n bo ->w2n pl+64<=w2n bs ->w2n tx<=w2n msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Yc6 bo arr) ->
(forall l,l=raw \/l=stable ->owns l 24/\w2n bo+88<=w2n l/\w2n l+24<=w2n msg) ->
(forall p v,held p v ->(exists b len,owns b len/\YB b len p/\w2n log+YJ<=w2n b/\w2n(YE bs)+64<=w2n b) /\
w2n p+8<=w2n msg) ->forall a,Y3B pl bo raw stable held a ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg.
Proof.
intros(G1&G2&G3&G4&G5) (K1&K2)KeyBo Pl Msg Cover Rec Heads Held a W.
assert(Bmsg:w2n msg<dimword 64)by apply w2n_lt.
assert(PlCase:forall off,off=48 \/off=56 ->a=(pl+n2w off)%w ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros off O ->;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yq;destruct O as[-> | ->];lia).
rewrite E;split;[lia|split;[|split;[|split;[left|]]]];try(destruct O as[-> | ->];lia).
exists pl,64;split;[apply Cover;left;left;right;left;auto|unfold YB;rewrite E;destruct O as[-> | ->];lia]. }
assert(BoCase:forall off,off=32 \/off=40 \/off=56 \/off=64 \/off=72 ->a=(bo+n2w off)%w ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros off O ->;assert(B:off<=72)by lia;clear O;assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;lia).
rewrite E;split;[lia|split;[|split;[lia|split;[right;lia|lia]]]].
exists bo,(Yc6 bo arr);split;[exact Rec|unfold YB,Yc6;rewrite E;lia]. }
assert(Head:forall l,l=raw \/l=stable ->header_word l a ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros l Which(off&O& ->);destruct(Heads l Which)as(H1&H2&H3).
assert(B:off<=16)by lia;clear O;assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yq;lia).
rewrite E;split;[lia|split;[|split;[lia|split;[right;lia|lia]]]].
exists l,24;split;[exact H1|unfold YB;rewrite E;lia]. }
destruct W as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];[apply(PlCase 48)|apply(PlCase 56)|apply(BoCase 56)|apply(BoCase 64)];auto 6.
- apply(BoCase 32);auto.
- apply(BoCase 40);auto.
- apply(BoCase 72);auto 6.
- exact(Head raw(or_introl eq_refl)E).
- exact(Head stable(or_intror eq_refl)E).
- destruct(Held a v E)as((b&len&O& (C1&C2) &L1&L2) &Top).
split;[lia|split;[exists b,len;split;[exact O|split;assumption]|split;[lia|split;[right;lia|exact Top]]]].
Qed.
 
Definition YLY(start site:S)ls(packet key:word 64) (bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64)(owns:word 64->N->Prop)(held:word 64->word_lab 64->Prop):=let V:=YiH raw rdata rcap stable sdata scap in
let s:=set_locals ls(dec_clock site)in
YepB bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first/\
(Ya site(strlit "sender")key/\Yj site msg 16=Word key/\aligned 3 key/\owns key 24) /\
((forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\
owns bo(Yc6 bo arr) /\(forall b len,V b len ->owns b len/\w2n bo+88<=w2n b) /\w2n raw+24<=w2n msg/\w2n stable+24<=w2n msg/\
forall p v,held p v ->w2n p+8<=w2n msg) /\
(YaT s bs tx msg fence first owns/\Y9y site bs tx fence/\storage_before site tx fence/\
YfpP site bs pl rows n bo arr tx log buf c dir floor fence/\YMk site msg fence first/\
QM4.YL0 site bs tx msg fence first/\(Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence) /\
((ptr<>n2w 0 ->Yj site msg 32=Word ptr) /\(ptr=n2w 0 ->YelK site msg msg)) /\
(ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs)) /\
(Yax site/\YkJ bo arr pl rows n bs(fun x=>x=c)site/\
Ybt site log/\FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf)) /\
(Yan site bo 40 raw/\Yan site bo 72 stable/\Yj site bo 32=Word rcs/\
YHW site raw rdata rn rcap packet/\YHW site stable sdata sn scap packet/\
YV raw 24 stable 24/\YV rdata(8*rcap)stable 24/\
forall p v,held p v ->memory site p=v) /\
YjFh start bo arr bs pl tx log buf floor msg packet owns held.
 
Definition YjG6(start:S)lower(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64)(owns:word 64->N->Prop)(held:word 64->word_lab 64->Prop):=let watch:=Y3B pl bo raw stable held in(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\
YjG3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\
YjG4 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
End QGm.
Module Q5M.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QarU QJR Qma QdB QaE4.
Local Abbreviation item_body:=(Yi guestFn_htab_item).
Import Q4j QRX Qac Qcj Qib Q44 Qdh Qd8 QkS Qep Qoh Qdi QbP Qaz Qan.
Import Parameters.
Import Qfx QeS Qev QmQ QdW.
 
Lemma YjG7 {F}(s:state 64 F)floor:YTN s floor ->forall dir idx,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals s)(Yag false)=Some(ValWord idx) ->floor<=w2n dir/\ floor<=w2n idx.
Proof.
intros(lo&buf&stop&Bound&_&_&_&_&Tables)dir idx D I.
destruct Tables as(next&Name&Space&_&after&Index&_).
change(FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord lo))in Name.
change(FLOOKUP(globals s)(Yag false)=Some(ValWord next))in Index.
rewrite D in Name;injection Name as<-;rewrite I in Index;injection Index as<-;lia.
Qed.
Theorem YjG8 {F}(s:state 64 F)bs pl rows n bo arr floor:sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr ->YFH s bs pl rows n bo arr ->YTN s floor ->exists hp directory last buf,let parts:=Y5p directory last hp in
YcM s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Ywb directory(fun _=>False)(fun _ _ _ _=>False)floor/\
w2n arr+128<=w2n directory/\floor<=w2n hp/\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y2R s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\
Ycx parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\
(forall cell,88<=w2n cell ->w2n cell+8<=w2n bs ->Ycx parts(fun _=>False)(fun _ _ _ _=>False)cell 8) /\
(forall b len,Yen s hp directory parts(fun _=>False)(fun _ _ _ _=>False)b len ->floor<=w2n b) /\
(forall b len,88<=w2n b ->24<=len ->w2n b+len<=floor ->Ycx parts(fun _=>False)(fun _ _ _ _=>False)b len).
Proof.
intros Low B K Prepared Built.
destruct(YeCA s bs pl rows n bo arr Low B K Prepared)as(hp&directory&last&buf&Dir&Floor&Range&Key&Views&Block&Buffer&Scratch&Cells).
pose proof Built as(lo&key&stop&Before&Ptr&_&Limit&_&Init).
pose proof(YczH s YvS key lo Init)as Ext.
destruct Init as(next&Name&Extent&_&after&Index&_).
change(FLOOKUP(globals s)(Yag false)=Some(ValWord next))in Index.
destruct(YjG7 s floor Built directory next(proj1(proj2 Dir))Index)as(Front&_).
assert(Fit:floor<=w2n hp).
{ pose proof(proj1 Dir)as H;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lia. }
assert(A:Ywb directory(fun _=>False)(fun _ _ _ _=>False)floor)by(split;[exact Front|split;intros;contradiction]).
assert(Early:forall cell,88<=w2n cell ->w2n cell+8<=w2n bs ->Ycx(Y5p directory last hp)(fun _=>False)(fun _ _ _ _=>False)cell 8).
{ intros cell Base End;split;[|split;intros;contradiction].
destruct(proj1 Block)as(b&len&Seg&_&Upper).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len Seg)as(_&_&Top).
pose proof(proj1 Floor)as After.
exists(n2w 88:word 64),(w2n bs+80-88);unfold Y5p,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;try lia;left;lia. }
exists hp,directory,last,buf;cbn zeta.
refine(conj Dir(conj A(conj(proj1 Floor)(conj Fit(conj Key(conj Views(conj Block(conj Buffer(conj Scratch(conj Early _)))))))))).
split.
- intros b len;apply(Yu2 s hp directory _ _ _ floor(proj2(proj2(proj2(proj2(proj2 Dir)))))A).
- intros b len Base Size End;split;[|split;intros;contradiction].
exists b,len;split;[unfold Y5p;repeat split;try lia;left;lia|lia].
Qed.
End Q5M.
Module QZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Lemma YjG9 {F}(s:state 64 F)bs(V:word 64->N->Prop)lo:sourceBase<=w2n bs ->Ysf s bs ->w2n(YE bs)<=lo ->(forall b len,V b len ->lo<=w2n b) ->Yuq s bs(fun items=>forall r,List.In r items ->Yaw V r).
Proof.
intros Low(Room&Key&Order)Before Vs hp items Bind Ready r In b len c k Vb Sg.
destruct(YcnF s bs(YE bs)(block_rows++[YaF])(Yab bs(n2w 80))ltac:(lia)YcnD Order)as(initial&Fields&Ordered).
assert(Eq:items=initial).
{ apply(YuK s hp(YE bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(YcnH s _ _ _ item Ordered I)as(stop&_&Max&R);exact(Ycn5 s stop _ item R Max). }
subst items;destruct(YcnH s _ _ _ r Ordered In)as(stop&_&Max&R).
pose proof(Yde s stop r c k R Sg)as(_&End);pose proof(Vs b len Vb);unfold YV;lia.
Qed.
 
Theorem YjGA input ctxt s0 k sys lower b bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->reached YaV b body sys ->lower<=clock sys ->YbR b bo arr pl rows n bs ws ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->YhpA b bs pl rows n bo arr ws/\
exists raw rdata stable sdata rcs,Yj b bo 40=Word raw/\Yj b bo 72=Word stable/\Yj b bo 32=Word rcs/\w2n arr+128<=w2n stable/\w2n rdata+128<=w2n arr/\
YJE start bo arr pl rows n bs ws raw rdata 0 16 stable sdata 0 16 rcs b.
Proof.
intros D start U P At Site Cut Cat Wn.
pose proof(Yn _ _ _ _ _ _ At Site)as Sys.
pose proof(YhpB input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as Seed.
split;[exact Seed|].
pose proof Seed as(rcs&count&raw&rdata&stable&sdata&F&I&Space&Size&Head&End&Stable&Data&Lw&Sw&_).
pose proof(Yexl input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as Rows.
destruct(Y9p input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as(Base&Tables&KeyBo).
pose proof(YiOH input ctxt s0 k b sys lower bs arr D U P At Site Cut(proj1(proj1 Cat)))as Live.
destruct(YczG input ctxt s0 k sys lower D Sys Cut U P)as(b1&first&hdr&bo1&arr1&pl1&rows1&n1&bs1&At1&Body1&Frame&_&J&W&KeyEnd&Low&Group&Builder).
pose proof(YfH start b b1(evaluate_decls_functions _ guestAst s0 D)At At1)as<-.
change(YFw(Yl first)bo1 arr1(n2w 0))in J;rewrite Frame in J;change(YFw b bo1 arr1(n2w 0))in J.
change(Ysf(Yl first)bs1)in Group;rewrite Frame in Group;change(Ysf b bs1)in Group.
change(YTN(Yl first)(w2n arr1+128))in Builder;rewrite Frame in Builder;change(YTN b(w2n arr1+128))in Builder.
pose proof(YmG input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ At Body1)(reached_root _ _))as Key.
change(installed_key_address(Yl first))in Key;rewrite Frame in Key;change(installed_key_address b)in Key.
pose proof(YczP b b hdr bs1 pl1 rows1 n1 bo1 arr1 eq_refl W Group KeyEnd Low Key J Builder)as Prepared.
pose proof(proj1(proj2 W))as EB;pose proof(proj1(proj1 Cat))as EB1;rewrite EB1 in EB;injection EB as<-.
pose proof J as(h&key&log&hdr0&tab&_&_&_&_&_&_&_&After& (Bo&_&_&F0) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr1(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 arr ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(proj2(proj2(proj2 F))40 raw ltac:(cbn;tauto))as(_&Praw).
destruct(proj2(proj2(proj2 F))72 stable ltac:(cbn;tauto))as(_&Pstable).
destruct(proj2(proj2(proj2 F))32 rcs ltac:(cbn;tauto))as(_&_&Prcs).
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
destruct(YjG8 b bs pl1 rows1 n1 bo arr(w2n sdata+128)ltac:(lia)Gap ltac:(lia)Prepared I)as(hp&dir&last&buf&Dir&Floor&Range&Fit&Buf&Views&Block&Buffer&Scratch&Cells&Reads&Protect).
pose proof(proj1 Dir)as H.
assert(Lim:w2n hp<=w2n Yz).
{ destruct I as(lo&bf&stop&_&Q&_& (_&L) &_);unfold Yo in Q,H;rewrite H in Q;injection Q as<-;exact L. }
assert(BsBo:w2n bs+80<=w2n bo)by lia.
assert(VLow:forall b0 len,YiH raw rdata 16 stable sdata 16 b0 len ->w2n bo+88<=w2n b0/\24<=len/\w2n b0+len<=w2n sdata+128)by(intros b0 len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
exists raw,rdata,stable,sdata,rcs.
split;[exact(proj2 Praw)|split;[exact(proj2 Pstable)|split;[exact Prcs|split;[exact Stable|split;[exact End|]]]]].
split;[exact Live|exists hp;split;[exact Lim|split;[|split;[exact Rows|exact Prcs]]]].
split;[exact H|split;[exact Cat|split;[exact Praw|split;[exact Pstable|]]]].
split;[repeat split;first[exact(proj1 Lw)|exact(proj1(proj2 Lw))|exact(proj2(proj2 Lw))|lia]|].
split;[repeat split;first[exact(proj1 Sw)|exact(proj1(proj2 Sw))|exact(proj2(proj2 Sw))|lia]|].
split;[unfold YV;lia|split;[unfold YV;lia|split]].
- split;[intros b0 len V;exact(proj1(VLow b0 len V))|split;[|split]].
+refine(YjG9 b bs _(w2n bo+88)Base Tables ltac:(lia)_);intros b0 len V;exact(proj1(VLow b0 len V)).
+intros r Nm Ready b0 len c q V Sg.
pose proof(proj2(YjG7 b _ I dir(Yx r) (proj1(proj2 Dir))Nm))as Lo.
pose proof(YtY b hp r Ready c q Sg);pose proof(VLow b0 len V);unfold YV;lia.
+exists dir,(Y5p dir last hp),(fun _=>False),(fun _ _ _ _=>False),buf,(w2n sdata+128);split.
*split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Buf|split;[lia|split;[exact Block|split;[|split;[exact Buffer|exact Scratch]]]]]]]]].
destruct(Yhp5 input ctxt s0 k b sys lower D At Site Cut U P)as(b9&a9&p9&r9&n9&bs9&w9&Ws9&_&Sp9&Lo9&Cat9).
rewrite Wn in Ws9;injection Ws9 as<-.
pose proof(proj1(proj1 Cat9))as E9;rewrite(proj1(proj1 Cat))in E9;injection E9 as<-.
apply Cells;[|exact Lo9].
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
*intros b0 len V;destruct(VLow b0 len V);apply Protect;lia.
- destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)as(b0&hq&world&base&bo0&item&At0&_&Hq&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(YfH start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite(proj1(proj1 Cat))in Name;injection Name as<-.
unfold Yo in Hq;rewrite H in Hq;injection Hq as<-.
intros w it(L1& (_&L2) &_&_&L3)b0 len Sg High;exfalso.
destruct Cache as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yj in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Ya8 b hp hp it item(YaQ b hp it L3)(YaQ b hp item N3)(eq_sym E))as ->.
pose proof(Early b0 len Sg);lia.
Qed.
End QZN.
Module QCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Definition loop_entry(start:S)bo arr pl rows n bs c raw stable rcs(u:S):=exists rdata rn rcap sdata sn scap,3<=rcap/\3<=scap/\YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u.
Section Frame.
Variables(start:S) (bo arr pl rows n bs c raw stable rcs:word 64).
Hypothesis Order:w2n bs+80<=w2n bo.
Local Abbreviation I:=(loop_entry start bo arr pl rows n bs c raw stable rcs).
 
Theorem YjGB(s t:S)hp top:mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->Y62 s t hp bs ->
(forall k,List.In k(strlit "ws"::YhC) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->I s ->I t.
Proof.
intros M H T Span D B Keep Keys(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Live&h&Lim&At&Rows&Rcs).
pose proof At as(Ptr&_);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists rdata,rn,rcap,sdata,sn,scap;split;[exact RCap|split;[exact SCap|]].
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (VLow&VRows&Index&W) &Cache).
set(V:=YiH raw rdata rcap stable sdata scap)in*.
destruct W as(dir&parts&records&zones&buf&floor&W&Protect).
pose proof W as(Dir&Views&Addr&Range&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
pose proof(VLow raw 24 Vr)as RawLow;pose proof(Fit raw 24 Vr)as RawTop.
assert(Names:forall k,List.In k YhC ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k In;apply Keys;right;exact In).
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;apply Names;unfold YhC;cbn[List.In]in In|-*;tauto. }
pose proof(YeCR s t bo arr pl rows n bs c hp top M H T Span D B Keep Names Cat)as CatT.
pose proof Cat as(_& (idx&Jn) &Idx&_).
pose proof Jn as(ho&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoArr&_).
pose proof(w2n_lt hp)as Small.
destruct Live as(h1&world&item&P1&Work&Wc&Place&Gap).
unfold Yo in P1;rewrite H in P1;injection P1 as<-.
assert(Live:YdW start s bs arr)by(exists hp,world,item;exact(conj H(conj Work(conj Wc(conj Place Gap))))).
pose proof(YiM2 start s t bs pl rows n bo arr c hp top Cat ltac:(lia)H T(proj1 Span)D B(Keys _(or_introl eq_refl))Keep Live)as LiveT.
pose proof(fun P Q=>Yext s t bs pl rows n bo arr c hp P Cat H D B Keep Q)as RowStep.
assert(BlockLow:88<=w2n bs).
{ destruct(proj1 Block)as(b&len&R&Lo&Hi);pose proof(proj1(proj2(proj2(proj2 Dir)))b len R);lia. }
assert(BoField:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w)by(intros off O;apply Keep;rewrite Yq by lia;lia).
assert(HeadKeep:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In).
apply Keep;rewrite Yq by(destruct O as[->|[->| ->]];lia);destruct O as[->|[->| ->]];lia. }
assert(WLo:sourceBase<=w2n world).
{ pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(CacheT:YbX t top world item).
{ refine(Yiz s t hp top world item Wc(proj1 Span)(Keys _(or_introl eq_refl))D B _).
intros b len a Reg[L R];pose proof(Yk3 s hp world item WLo Wc b len Reg)as(F1&F2&F3).
apply Keep;[lia|lia|].
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&End&_).
pose proof Wc as(_& (_&Slot) &_&Room&_);unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]. }
split;[exact LiveT|exists top;split;[lia|split;[|split;[exact(RowStep _ Rows)|unfold Yj;rewrite BoField by lia;exact Rcs]]]].
split;[exact T|split;[exact CatT|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yj;rewrite BoField by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yj;rewrite BoField by lia;exact(proj2 SlotS)]|].
split;[exact(YjE1 s t _ _ _ _ hp top(HeadKeep raw Vr)Span FitR)|].
split;[exact(YjE1 s t _ _ _ _ hp top(HeadKeep stable Vs)Span FitS)|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[exact(RowStep _ VRows)|split]].
+intros r Nm Ready.
destruct Idx as(h2&log1&buf0&items&r0&Old&_&_&_&_&_&_&_&_&Bounds&Nm0&_&_&Ready0&Apart&_).
unfold Yo in Old;rewrite H in Old;injection Old as<-.
assert(ReadyT:YaB t top r0).
{ pose proof Ready0 as(Base&Wd&Wide&Content).
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(YfL s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Sg(L&U);pose proof(Yde s hp r0 b len Ready0 Sg)as(Lo&Hi).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Sg)as Z.
unfold sourceBase in Base;unfold YV in Z;change(w2n(n2w 88:word 64))with 88 in Z;apply Keep;lia. }
assert(E:r=r0).
{ apply(Ya8 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[|split;[|split;[exact Addr|split;[lia|split;[rewrite Kin by(cbn;tauto);exact Buf|auto]]]]].
*refine(Yps s t hp top dir parts parts records zones Dir M D B T(proj1 Span)(or_introl eq_refl) (Kin(strlit "bal_accounts")ltac:(cbn;tauto))_).
intros b len Pc a(L&U);pose proof(Ynk s hp dir parts records zones Dir b len Pc)as(Lo&_&Hi).
pose proof(YCc s hp dir parts records zones bs 80(proj2(proj2(proj2(proj2(proj2 Dir)))))
(proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))b len Pc)as Ap.
unfold YV in Ap;apply Keep;lia.
*exact(YeCF s t hp top bs(proj1 Span)D B Keep ltac:(lia) (Kin(Yag false)ltac:(cbn;tauto))pl rows n bo arr parts records zones H Idx Views).
- intros w it(L1& (_&L2) &_&_&L3)b len Sg High p k In.
destruct CacheT as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yj in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Ya8 t top top it item(YaQ t top it L3)(YaQ t top item N3)(eq_sym E))as ->.
exact(Cache world item Wc b len Sg High p k In).
Qed.
Lemma entry_heap(s:S):I s ->exists hp,Yo s hp/\w2n hp<=w2n Yz/\w2n bs+80<=w2n hp/\88<=w2n bs/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof.
intros(rdata&rn&rcap&sdata&sn&scap&_&_&_&hp&Lim&At&_).
pose proof(YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At ltac:(left;auto))as Fit.
destruct At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
pose proof(Low raw 24 ltac:(left;auto)).
pose proof Cat as((Bs&Pl&PlBs&_) &_).
exists hp;split;[exact H|split;[exact Lim|split;[lia|split;[lia|exact Bs]]]].
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YD QG.entry_call start lower.
Hypothesis Saved:YC QG.entry_call start lower.
 
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
 
End Frame.
End QCN.
Module QcrM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation blocks:=(block_rows++[YaF]).
 
Lemma YjGC {F}(s:state 64 F)bs tx msg fence first(O E:word 64->N->Prop):YaT s bs tx msg fence first O ->
(forall h old fresh warm,Yo s h ->List.Forall2(YaR s bs)blocks old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
(forall r,List.In r((old++fresh)++warm) ->YaB s h r) ->forall r,List.In r((old++fresh)++warm) ->Yaw E r) ->
(forall h b len,Yo s h ->E b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h) ->YaT s bs tx msg fence first(fun b len=>O b len \/E b len).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&A1&A2&A3&A4&A5&B1&B2&Ro&Rf&Rw& (Items&Pairs) &Nd&Fit)Sep Size.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact Nd|]].
- intros r In;split;[exact(proj1(Items r In))|].
intros b len c k[X|X]Sg;[exact(proj2(Items r In)b len c k X Sg)|].
exact(Sep hp old fresh warm H Ro Rf Rw(fun q Q=>proj1(Items q Q))r In b len c k X Sg).
- intros b len[X|X];[exact(Fit b len X)|exact(Size hp b len H X)].
Qed.
Lemma YjGD {F}(s:state 64 F)bs tx msg fence first(O E:word 64->N->Prop):YaT s bs tx msg fence first O ->(forall b len,E b len ->O b len) ->YaT s bs tx msg fence first E.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&A1&A2&A3&A4&A5&B1&B2&Ro&Rf&Rw& (Items&Pairs) &Nd&Fit)Sub.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact Nd|]].
- intros r In;split;[exact(proj1(Items r In))|].
intros b len c k X Sg;exact(proj2(Items r In)b len c k(Sub b len X)Sg).
- intros b len X;exact(Fit b len(Sub b len X)).
Qed.
 
Lemma YjGE {F}(s:state 64 F)bs tx msg fence first(O:word 64->N->Prop)b0 len0 b1 len1:YaT s bs tx msg fence first O ->O b0 len0 ->w2n b0<=w2n b1 ->w2n b1+len1<=w2n b0+len0 ->24<=len1 ->YaT s bs tx msg fence first(fun b len=>O b len \/(b=b1/\len=len1)).
Proof.
intros T Own Lo Hi Wide;pose proof T as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&_) &_&Fit).
refine(YjGC s bs tx msg fence first O _ T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k(-> & ->)Sg.
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
assert(E:forall base rows xs ys,List.Forall2(YaR s base)rows xs ->List.Forall2(YaR s base)rows ys ->
(forall q,List.In q xs ->List.In q((os++fs)++ws)) ->(forall q,List.In q ys ->List.In q((old++fresh)++warm)) ->xs=ys).
{ intros base rows xs ys Bx By Ix Iy;refine(YuK s hp hp base rows xs ys Bx By _ _);intros q Q;[exact(Ready q(Ix q Q))|exact(proj1(Items q(Iy q Q)))]. }
assert(os=old)by(refine(E _ _ _ _ Bo Ro _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now left).
assert(fs=fresh)by(refine(E _ _ _ _ Bf Rf _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now right).
assert(ws=warm)by(refine(E _ _ _ _ Bw Rw _ _);intros q Q;apply List.in_or_app;now right).
subst os fs ws;pose proof(proj2(Items r In)b0 len0 c k Own Sg)as Sep;unfold YV in*;lia.
- intros h b len Hh(-> & ->);unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Fit b0 len0 Own);lia.
Qed.
 
Lemma YjGF {F}(s:state 64 F)bs tx msg fence first fence1 first1(O X:word 64->N->Prop)b1 len1:YaT s bs tx msg fence first O ->Y7 s bs tx msg fence1 first1 X ->X b1 len1 ->YaT s bs tx msg fence first(fun b len=>O b len \/(b=b1/\len=len1)).
Proof.
intros T(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&_) &_&Fit)Own.
refine(YjGC s bs tx msg fence first O _ T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k(-> & ->)Sg.
assert(E:forall base rows xs ys,List.Forall2(YaR s base)rows xs ->List.Forall2(YaR s base)rows ys ->
(forall q,List.In q xs ->List.In q((os++fs)++ws)) ->(forall q,List.In q ys ->List.In q((old++fresh)++warm)) ->xs=ys).
{ intros base rows xs ys Bx By Ix Iy;refine(Yvz s h hp base rows xs ys Bx By _ _);intros q Q;[exact(YaQ s h q(Ready q(Ix q Q)))|exact(proj1(Items q(Iy q Q)))]. }
assert(os=old)by(refine(E _ _ _ _ Bo Ro _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now left).
assert(fs=fresh)by(refine(E _ _ _ _ Bf Rf _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now right).
assert(ws=warm)by(refine(E _ _ _ _ Bw Rw _ _);intros q Q;apply List.in_or_app;now right).
subst os fs ws;exact(proj2(Items r In)b1 len1 c k Own Sg).
- intros h b len Hh(-> & ->);unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Fit b1 len1 Own).
Qed.
 
Lemma YjGG {F}(s:state 64 F)bs tx msg fence first(O V:word 64->N->Prop):YaT s bs tx msg fence first O ->YMk s msg fence first ->Yb1 s tx ->Yuq s bs(fun items=>forall r,List.In r items ->Yaw V r) ->
(forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->YaT s bs tx msg fence first(fun b len=>O b len \/V b len).
Proof.
intros T(top&wm&Htop&_&_&_&_&_&Bm& (Wi&_) &_&Lo)After Rows Size.
pose proof T as(hp&_&_&_&H&_&_&_&A2&A3&A4&A5&_).
refine(YjGC s bs tx msg fence first O V T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k Vb Sg.
destruct(Size b len Vb)as(_&_&End).
apply List.in_app_or in In as[In|In];[apply List.in_app_or in In as[In|In]|].
+refine(Rows h os Bo _ r In b len c k Vb Sg);intros q Q;apply Ready;apply List.in_or_app;left;apply List.in_or_app;now left.
+assert(Rd:YaB s h r)by(apply Ready;apply List.in_or_app;left;apply List.in_or_app;now right).
pose proof(YtY s h r Rd c k Sg)as Head.
assert(Row:exists spec,List.In spec tx_rows/\YaR s tx spec r).
{ clear -Bf In;induction Bf as[|x y xs ys Hd Tl IH];[contradiction|].
destruct In as[<-|In];[exists x;split;[now left|exact Hd]|destruct(IH In)as(z&Z1&Z2);exists z;split;[now right|exact Z2]]. }
destruct Row as(spec&Is& ((_&Cell) &_)).
pose proof(After spec(Yx r)Is Cell);unfold YV;lia.
+assert(ws=wm).
{ refine(YuK s h top msg _ ws wm Bw Bm _ _);intros q Q;[apply Ready;apply List.in_or_app;now right|exact(proj1(Wi q Q))]. }
subst ws;assert(Rd:YaB s h r)by(apply Ready;apply List.in_or_app;now right).
pose proof(YtY s h r Rd c k Sg)as Head;pose proof(Lo r In);unfold YV;lia.
- intros h b len Hh Vb;destruct(Size b len Vb)as(S1&S2&S3).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
Qed.
End QcrM.
Module QcrN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Definition YjGH(s:S)(bs bo raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64):=let V:=YiH raw rdata rcap stable sdata scap in
exists hp,Yo s hp/\Yan s bo 40 raw/\Yan s bo 72 stable/\
YHW s raw rdata rn rcap hp/\YHW s stable sdata sn scap hp/\
YV raw 24 stable 24/\YV rdata(8*rcap)stable 24/\
(forall b len,V b len ->w2n bo+88<=w2n b) /\Yuq s bs(fun items=>forall r,List.In r items ->Yaw V r) /\
Yj s bo 32=Word rcs.
Lemma YjGI start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s:YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->YjGH s bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros(_&hp&_& (H&_&SlotR&SlotS&FitR&FitS&Heads&Tail& (Low&Rows&_) &_) &_&Rcs).
exists hp;exact(conj H(conj SlotR(conj SlotS(conj FitR(conj FitS(conj Heads(conj Tail(conj Low(conj Rows Rcs))))))))).
Qed.
Lemma YjGJ(s t:S)bs items:memaddrs t=memaddrs s ->w2n bs+80<dimword 64 ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bs+80 ->memory t a=memory s a) ->List.Forall2(YaR s bs)(block_rows++[YaF])items ->List.Forall2(YaR t bs)(block_rows++[YaF])items.
Proof.
intros Dom Fit Keep Rows.
set(plan:=block_rows++[YaF])in*.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows YaF List.app List.In]in H.
repeat destruct H as[<-|H];try(left;reflexivity);try(left;vm_compute;discriminate);try(right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((D&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Slot| |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite Yq by lia;lia.
- apply IH;intros q In;apply Slots;now right.
Qed.
 
Theorem YjGK(e t:S)bs pl rows n bo arr tx log buf(V:word 64->N->Prop)hp:Ycy bs pl rows n bo arr tx log buf V e ->Yo e hp ->memaddrs t=memaddrs e ->be t=be e ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory e a) ->Yuq t bs(fun items=>forall r,List.In r items ->Yaw V r).
Proof.
intros(Group&_&Clear)H Dom Byte Keep.
destruct Group as(h&old&fresh&P&_&_&BsTx&TxHp&_&_&Bind&Tr&_&G&Bounds).
unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof(w2n_lt hp)as Small.
assert(Bs:88<=w2n bs)by exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))).
assert(BindT:=YjGJ e t bs old Dom ltac:(lia)ltac:(intros a L U;apply Keep;lia)Bind).
assert(Gt:YdQ t hp(Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ apply(Yxd e t hp hp _ _ G(N.le_refl _)Dom Byte).
intros q b len a In Sg(Lo&Hi).
pose proof(Yde e hp q b len(proj1(proj1 G q In))Sg)as(Lower&End).
pose proof(proj1(proj1(proj1 G q In)))as Min.
pose proof(proj2(proj1 G q In)bs 80 b len(or_introl(or_introl(conj eq_refl eq_refl)))Sg)as A1.
assert(Under:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88))by(left;do 5 right;split;reflexivity).
pose proof(proj2(proj1 G q In)_ _ b len Under Sg)as A2.
unfold YV in A1,A2;change(w2n(n2w 88:word 64))with 88 in A2;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=old).
{ exact(YuK t top hp bs _ xs old Slots BindT Ready(fun q I=>proj1(proj1 Gt q(List.in_or_app old fresh q(or_introl I))))). }
subst xs;intros r In;exact(Clear hp old fresh H Bind Tr G r(List.in_or_app old fresh r(or_introl In))).
Qed.
Lemma YjGL(s t:S)hp top bs bo raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
Yo s hp ->Yo t top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->
(forall off,List.In off[32;40;72] ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,header_word raw a \/header_word stable a ->memory t a=memory s a) ->Yuq t bs(fun items=>forall r,List.In r items ->Yaw V r) ->YjGH s bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjGH t bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V H T Span Dom Fields Words Rows(h&P&SlotR&SlotS&FitR&FitS&Heads&Tail&Low&_&Rcs).
unfold Yo in H,P;rewrite H in P;injection P as<-.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact(proj1 SlotR)|unfold Yj;rewrite Fields by(cbn;tauto);exact(proj2 SlotR)]|].
split;[split;[rewrite Dom;exact(proj1 SlotS)|unfold Yj;rewrite Fields by(cbn;tauto);exact(proj2 SlotS)]|].
split;[exact(YjE1 s t _ _ _ _ hp top(fun a W=>Words a(or_introl W))Span FitR)|].
split;[exact(YjE1 s t _ _ _ _ hp top(fun a W=>Words a(or_intror W))Span FitS)|].
split;[exact Heads|split;[exact Tail|split;[exact Low|split;[exact Rows|unfold Yj;rewrite Fields by(cbn;tauto);exact Rcs]]]].
Qed.
Lemma YjGM(l a hp:word 64)top:header_word l a ->w2n l+24<=top ->top<=w2n hp ->w2n l<=w2n a/\w2n a+8<=w2n l+24.
Proof. intros(off&O& ->)A B;pose proof(w2n_lt hp);rewrite Yq by(destruct O as[->|[->| ->]];lia);destruct O as[->|[->| ->]];lia. Qed.
 
Theorem YjGN(start site e:S)lower bs pl rows n bo arr tx log buf raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
Y4S start site e lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Ycy bs pl rows n bo arr tx log buf V e ->YjGH e bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjGH site bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V(pre&mid&_&_&_&_&_&_&Frame&Keep)Sp Bo L Held.
pose proof Held as(hp&H&_&_& (_&_&_&R1&R2&_) & (_&_&_&S1&S2&_) &_&_&Low&_).
destruct Frame as((eh&top&Eh&Top&Span) &_&Dom&Byte&_).
unfold Yo in Eh,H;rewrite H in Eh;injection Eh as<-.
pose proof(Low raw 24 ltac:(left;auto))as Lr;pose proof(Low stable 24 ltac:(right;right;left;auto))as Ls.
pose proof(w2n_lt hp)as Small.
refine(YjGL e site hp top bs bo raw rdata rn rcap stable sdata sn scap rcs H Top Span Dom _ _ _ Held).
- intros off In;apply(Keep hp _ H);cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- intros a[W|W].
+pose proof(YjGM raw a hp(w2n hp)W ltac:(lia) (N.le_refl _));apply(Keep hp a H);lia.
+pose proof(YjGM stable a hp(w2n hp)W ltac:(lia) (N.le_refl _));apply(Keep hp a H);lia.
- exact(YjGK e site bs pl rows n bo arr tx log buf V hp L H Dom Byte(fun a A B=>Keep hp a H(N.le_trans _ _ _ Sp A)B)).
Qed.
End QcrN.
Module QcrO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP QYj.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Yc6 bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n bo<=w2n arr ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bounds).
intros hp H b len[-> ->];unfold Yo in H,P;rewrite H in P;injection P as<-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold Yc6;lia.
- intros h os fs H B T G item I b len c k[-> ->]Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ycy bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros((hp&old&fresh&Ptr&_&_&_&_&_&_&B&T&_&G&_) &_&Apart)h os fs Bl Tr Group.
destruct(Yp3 s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo(Yc6 bo arr)c k(conj eq_refl eq_refl)Seg).
Qed.
 
Theorem YjGO {F}(start first m alloc:state 64 F)lower bo arr rcs hp:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->caller_path mark YC8 alloc(Ydg false)m ->lower<=clock m ->mapped first ->YnC start first bo arr ->FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo) ->Yj m bo 24=Yj first bo 24 ->Yj first bo 32=Word rcs ->Yo m hp ->w2n bo+88<=w2n hp ->forall a,(w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf(pub&count&txs&rcs' &Pub&Count&Fields&Lo&Sz&Hi)Bo Slot Rcs Heap Room.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st&Tail&St&Ms&BoName&After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_&Dom&W).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-.
destruct(After hp Heap)as(Older&_).
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yj st bo 24=Word txs).
{ unfold Yj;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia]. }
change Y9k with(Seq(YZg false)(Seq(YZg true)Ytr))in Tail.
destruct(YejK _ _ _ _ _ _ Tail eq_refl)as(mid&First&Rest).
destruct(YejK _ _ _ _ _ _ Rest eq_refl)as(v&Second&Last).
assert(Root:reached QG.entry_call start(YZg false)st)by(eapply reached_child;[exact St|apply seq_left_run]).
destruct(YejS false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeUS start st M B St))as(bytes&len&Enc).
assert(L:w2n(Yng txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(YzD txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(Yng txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(YzD txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Yng txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(YcjF st mid v bo txs j bytes len(eq_trans BoName Bo)DomS SlotS Index Ne Enc First Second)as(_&_&_&Keep).
assert(AtV:reached QG.entry_call start Ytr v).
{ eapply reached_child;[eapply reached_child;[exact St|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(Y6V _ _ _ _ _ Last chain_id_prefix_read_only(proj1 Mv))as Data.
intros a Region End;rewrite(f_equal fst Data:memory alloc=memory v).
etransitivity;[apply Keep;intro Eq;subst a;lia|exact(Older a End)].
Qed.
End QcrO.
Module QcrP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh Qjs QdW QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU QXD QcEO Q8J Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QSq QU Qav Qaj Qbj QcA QaM Qdp Qq9 Qmr QvV QD3 Qon QY Qad QeC Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca QaB Qda Qai QcEa QcEZ Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT Qcb QcFQ QgF Qlo QYj QPO QRc Qcj QcFW QcFi.
Import QcrN QcrO QcFz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Lemma YjGP(s:S)bs pl rows n bo arr tx log buf(A V:word 64->N->Prop):Ycy bs pl rows n bo arr tx log buf A s ->Ycy bs pl rows n bo arr tx log buf V s ->Ycy bs pl rows n bo arr tx log buf(fun b len=>A b len \/V b len)s.
Proof.
intros(G&B1&C1)(_&B2&C2);split;[exact G|split].
- intros hp H b len[O|O];[exact(B1 hp H b len O)|exact(B2 hp H b len O)].
- intros hp old fresh H Bl Tr Gr item I b len c k[O|O]Sg;
[exact(C1 hp old fresh H Bl Tr Gr item I b len c k O Sg)|exact(C2 hp old fresh H Bl Tr Gr item I b len c k O Sg)].
Qed.
Lemma YjGQ(s:S)bs pl rows n bo arr tx log buf(A V:word 64->N->Prop):
(forall b len,V b len ->A b len) ->Ycy bs pl rows n bo arr tx log buf A s ->Ycy bs pl rows n bo arr tx log buf V s.
Proof.
intros Sub(G&B1&C1);split;[exact G|split].
- intros hp H b len O;exact(B1 hp H b len(Sub b len O)).
- intros hp old fresh H Bl Tr Gr item I b len c k O Sg;exact(C1 hp old fresh H Bl Tr Gr item I b len c k(Sub b len O)Sg).
Qed.
 
Theorem YjGR(start pre m:S)lower bs pl rows n bo arr c tx log buf(V:word 64->N->Prop):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->Yuq pre bs(fun items=>forall r,List.In r items ->Yaw V r) ->
(forall hp b len,Yo pre hp ->V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yo pre tx/\Ycy bs pl rows n bo arr tx log buf V m.
Proof.
intros M B U P Cut At Run C Sep Room Group.
destruct(YekS start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_).
split;[exact Old|split;[exact Group|split]].
- intros hp H b bytes O;pose proof(Room tx b bytes Old O);unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len O Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I].
+exact(Sep tx old Bind Ready r I b bytes addr len O Seg).
+unfold YV;pose proof(Room tx b bytes Old O);pose proof(New r I addr len Seg);lia.
Qed.
Lemma YjGS(s t:S)top bs bo raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
Yo t top ->w2n top<=w2n Yz ->(forall b len,V b len ->w2n b+len<=w2n top) ->memaddrs t=memaddrs s ->
(forall off,List.In off[32;40;72] ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,header_word raw a \/header_word stable a ->memory t a=memory s a) ->Yuq t bs(fun items=>forall r,List.In r items ->Yaw V r) ->YjGH s bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjGH t bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V T Lim Fit Dom Fields Words Rows(h&P&SlotR&SlotS&FitR&FitS&Heads&Tail&Low&_&Rcs).
pose proof(Fit rdata(8*rcap)ltac:(right;left;auto))as Er;pose proof(Fit sdata(8*scap)ltac:(right;right;right;auto))as Es.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact(proj1 SlotR)|unfold Yj;rewrite Fields by(cbn;tauto);exact(proj2 SlotR)]|].
split;[split;[rewrite Dom;exact(proj1 SlotS)|unfold Yj;rewrite Fields by(cbn;tauto);exact(proj2 SlotS)]|].
split.
{ destruct FitR as((W1&W2&W3) &Pos&Sz&Hd&_);split;[|split;[exact Pos|split;[exact Sz|split;[exact Hd|split;[exact Er|exact Lim]]]]].
unfold Yfg,Yj in*;split;[|split];rewrite Words;try assumption;match goal with|-header_word raw(raw+n2w ?o)%w \/_=>left;exists o;auto end. }
split.
{ destruct FitS as((W1&W2&W3) &Pos&Sz&Hd&_);split;[|split;[exact Pos|split;[exact Sz|split;[exact Hd|split;[exact Es|exact Lim]]]]].
unfold Yfg,Yj in*;split;[|split];rewrite Words;try assumption;match goal with|-_ \/header_word stable(stable+n2w ?o)%w=>right;exists o;auto end. }
split;[exact Heads|split;[exact Tail|split;[exact Low|split;[exact Rows|unfold Yj;rewrite Fields by(cbn;tauto);exact Rcs]]]].
Qed.
 
Theorem YjGT input ctxt s0 k first en m e lower bs pl rows n bo arr c raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->Yj first bo 32=Word rcs ->w2n rcs<=w2n raw ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr<=w2n stable ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+52<=w2n bo ->YkJ bo arr pl rows n bs(fun x=>x=c)en ->Yj en bo 24=Yj first bo 24 ->Yo0 en bs bo arr ->
(exists u,Yo en u/\forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n u) ->YjGH en bs bo raw rdata rn rcap stable sdata sn scap rcs ->exists tx log buf,Yo en tx/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall b len,V b len ->w2n b+len<=w2n tx) /\
Ycy bs pl rows n bo arr tx log buf V e/\
YjGH e bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V D start U P At Fresh Path Time Mf Output Rcs RawLo Low Sponge Bo Arr StLo Code CodeBo Inv Word Rows(u&Hu&Room)HeldEn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
assert(RcsArr:w2n rcs<=w2n arr).
{ destruct Output as(pub&count&txs&rcs' &_&_&Fields&_&_&Hi).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-;lia. }
destruct(YVn start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YekT start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y3h start en m false lower bo arr pl rows n bs c
M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof HeldEn as(_&_&_&_&_&_&_&_&VLow&VRows&_).
destruct(YjGR start en m lower bs pl rows n bo arr c ts log buf V M B U P Te Site Fresh CatEn VRows
ltac:(intros hp b len Hp O;unfold Yo in Hu,Hp;rewrite Hu in Hp;injection Hp as<-;exact(Room b len O))G)as(HenTs&Lv).
assert(u=ts)by(unfold Yo in Hu,HenTs;rewrite Hu in HenTs;now injection HenTs);subst u.
assert(Early:forall b len,V b len ->w2n b+len<=w2n ts)by(intros b len O;exact(proj2(proj2(Room b len O)))).
pose proof(YjGP m bs pl rows n bo arr ts log buf _ V(Yeml m bs pl rows n bo arr ts log buf G)Lv)as Lm0.
pose proof(Yhnf m bs pl rows n bo arr ts log buf _ Lm0 Arr(Gap ts log buf G))as Lm.
destruct(YwK(Yfd "price")YeE _ _ _ _ _ Path(ltac:(vm_compute;reflexivity):first_before(Yfd "price")YeE(Ydg false)=Some YfS))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid ltac:(lia)Head)as(alloc&key&Hd&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf c dir floor
M B U P Mid Hd ltac:(lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&_&La).
pose proof(La _ Lm)as Lalloc.
destruct(Lift bs pl rows n bo arr ts log buf c dir floor _ Sponge ltac:(lia)Lalloc Ca)as(Fit&Q&L&C&Recover).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor
D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yny Yai=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)FromPre));exact J).
pose proof(Yn _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(reg:=YmS(Yhne(fun b len=>Ype bs pl rows n bo arr ts log buf b len \/V b len)bo arr)key)in*.
pose proof(proj1(proj1(proj2 Inv c eq_refl)))as BsEn.
pose proof(proj2 Lm)as(Bounds&_).
assert(InV:forall b len,V b len ->reg b len)by(intros b len O;left;left;right;exact O).
assert(InO:reg bo(Yc6 bo arr))by(left;right;split;reflexivity).
destruct(Yhoy input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Ro SiteOut Tail Time BoP Jp Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender
ltac:(intros b len[[[(_&O)|O]|(-> &_)]|(-> &_)];[exact O|pose proof(VLow b len O);lia|lia|lia])ltac:(intro Lo;left;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(Le&WordsE).
exists ts,log,buf.
pose proof Le as(Ge&BoundE&_).
pose proof Ge as(he&_&_&He&_&LimE&_&_&_&TsE&_).
split;[exact HenTs|split;[exact TsE|split;[exact Early|]]].
assert(Lve:Ycy bs pl rows n bo arr ts log buf V e)by exact(YjGQ e bs pl rows n bo arr ts log buf reg V InV Le).
split;[exact Lve|].
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
pose proof(proj1(proj2 Lalloc)key Heap)as BoundA.
pose proof(VLow raw 24 ltac:(left;auto))as Lr;pose proof(VLow stable 24 ltac:(right;right;left;auto))as Ls.
pose proof(Early raw 24 ltac:(left;auto))as Er;pose proof(Early stable 24 ltac:(right;right;left;auto))as Es.
pose proof(BoundA raw 24 ltac:(left;right;left;auto))as Ar;pose proof(BoundA stable 24 ltac:(left;right;right;right;left;auto))as As.
pose proof(w2n_lt ts)as Small.
assert(Held:YjGH m bs bo raw rdata rn rcap stable sdata sn scap rcs).
{ destruct(YtW start en m lower M B Site U P Te Fresh)as(top&Htop&_&_&_&_&FreshWords).
assert(top=ts)by(unfold Yo in Htop,HenTs;rewrite HenTs in Htop;now injection Htop);subst top.
assert(SpLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
refine(YjGS en m hm bs bo raw rdata rn rcap stable sdata sn scap rcs Hm LimM _ _ _ _ _ HeldEn).
- intros b len O;pose proof(Early b len O);lia.
- rewrite(proj2(path_mapped _ _ _ _ M Mid)),(proj2(path_mapped _ _ _ _ M At));reflexivity.
- intros off In.
assert(O:32<=off/\off+8<=88)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];lia).
assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;lia).
apply FreshWords;lia.
- intros a[W|W].
+pose proof(YjGM raw a ts(w2n ts)W Er(N.le_refl _));apply FreshWords;lia.
+pose proof(YjGM stable a ts(w2n ts)W Es(N.le_refl _));apply FreshWords;lia.
- exact(YjGK m m bs pl rows n bo arr ts log buf V hm Lv Hm eq_refl eq_refl(fun a _ _=>eq_refl)). }
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjGO start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
assert(Keep:forall b len a,reg b len ->YB b len a ->w2n bo<=w2n a ->w2n(YE bs)+52<=w2n a ->
(w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n ts ->w2n a+8<=w2n key ->memory e a=memory m a).
{ intros b len a O A L1 L2 L3 L4 L5.
rewrite(WordsE b len a O A ltac:(lia) (or_introl L1)L2),(Recover a ltac:(lia)L5);exact(WordsA a L3 ltac:(lia)). }
refine(YjGS m e he bs bo raw rdata rn rcap stable sdata sn scap rcs He LimE(fun b len O=>proj2(proj2(BoundE he He b len(InV b len O))))_ _ _ _ Held).
- rewrite(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path)))),
(proj2(path_mapped _ _ _ _ M Mid));reflexivity.
- intros off In.
assert(O:32<=off/\off+8<=88)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];lia).
assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;lia).
apply(Keep bo _ _ InO);try(unfold YB,Yc6);lia.
- intros a[W|W].
+pose proof(YjGM raw a ts(w2n ts)W Er(N.le_refl _)).
apply(Keep raw 24 a(InV raw 24 ltac:(left;auto)));try(unfold YB);lia.
+pose proof(YjGM stable a ts(w2n ts)W Es(N.le_refl _)).
apply(Keep stable 24 a(InV stable 24 ltac:(right;right;left;auto)));try(unfold YB);lia.
- exact(YjGK e e bs pl rows n bo arr ts log buf V he Lve He eq_refl eq_refl(fun a _ _=>eq_refl)).
Qed.
End QcrP.
Module QcrQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw Qaa.
Import extra.
Import finite_map alist.
Import panSem.
Import QN QT QJ Qaf.
Import QbC QIW QG Qdw Qb2 Qbi QOt Qdj QaK QxT QSX Qam.
Import QWI QJP QVE QAm QbW QaV QoO Qa1 Qav QJz Qax QaT Qa4.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition paying(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Local Definition block_loop_mark(p:prog 64):bool:=YahZ p&&negb(excludes_site paying(fun _=>true)p).
Local Example loop_entry_once:forallb(YaG block_loop_mark YYg)(functions guestAst)=true/\
YeY(fun p=>negb(separated block_loop_mark YYg p))QG.entry_call=[] /\block_loop_mark(Seq Yek Yfu)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YjGU p:=negb(separated Yvl YxP p).
Local Definition YjGV f:=YxP f||bool_decide(f=strlit "process_transaction").
Local Example iteration_body_once:forallb(YaG Yvl YxP)(functions guestAst)=true/\
forallb(YaG YjGU YjGV)(functions guestAst)=true/\
excludes_site YjGU YjGV YdB=true/\Yvl Yai=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjGW {F}(iter s t:state 64 F):code iter=Yh ->reached YdB iter Yai s ->reached YdB iter Yai t ->s=t.
Proof.
intros C A B;destruct iteration_body_once as(Closed&Inv&Body&Mk).
assert(Safe:forall q u,reached YdB iter q u ->separated Yvl YxP q=true).
{ intros q u At;pose proof(YaU YjGU YjGV Inv YdB iter q u C Body At)as No.
unfold YjGU in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
exact(proj2(YdbA Yvl YxP Closed YdB iter Yai s(YTU _ _ Closed YdB iter _ s C Safe A eq_refl)Mk C _ t(YTU _ _ Closed YdB iter _ t C Safe B eq_refl)Mk)).
Qed.
Lemma YjGX {F}(initial s t:state 64 F)i j:earlier_transactions initial s i ->earlier_transactions initial t j ->
(i=j ->s=t) /\((i<j)%nat ->exists u,evaluate(YdB,dec_clock s)=(None,u) /\clock t<=clock u).
Proof.
intros A B;revert s i A;induction B as[z|z prior t j Past IH _ Run];intros s i A.
- split;[intros ->;now inversion A|intros L;inversion L].
- split.
+intros ->;inversion A as[|z0 p0 s0 j0 P0 G0 R0];subst.
assert(p0=prior)by exact(proj1(IH _ _ P0)eq_refl);subst;congruence.
+intros L;assert(C:i=j \/(i<j)%nat)by lia;destruct C as[->|C].
*assert(s=prior)by exact(proj1(IH _ _ A)eq_refl);subst;exists t;split;[exact Run|reflexivity].
*destruct(proj2(IH _ _ A)C)as(u&R&Le);exists u;split;[exact R|].
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(dec_clock prior))with(clock prior-1)in T;lia.
Qed.
 
Theorem YjGY {F}(start en pre site:state 64 F):mapped start ->reached QG.entry_call start Yai en ->reached QG.entry_call start Yai pre ->reached Yai en YcP site ->reached Yai pre YcP site ->en=pre.
Proof.
intros M.
assert(One:forall x,reached QG.entry_call start Yai x ->exists initial head j,reached QG.entry_call start(Seq Yek Yfu)initial/\earlier_transactions initial head j/\
code(dec_clock head)=Yh/\reached YdB(dec_clock head)Yai x/\0<clock head).
{ intros x At.
destruct(Ycqf start x M At)as(u&U&Edge&_).
destruct(YcqZ start u M U)as(iter&ls&rv&last&Iter&IU&_).
destruct(Yko _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)Iter eq_refl)as(head&Loop&Edge2).
inversion Edge2;subst.
destruct(YcqX start head M Loop)as(initial&j&Init&Earlier).
exists initial,head,j;split;[exact Init|split;[exact Earlier|split;[exact(proj1(path_mapped _ _ _ _ M Iter))|split]]].
- exact(Yn _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
- lia. }
assert(No:forall x y,reached Yai x YcP site ->reached Yai y YcP site ->forall initial h k i j,earlier_transactions initial h i ->earlier_transactions initial k j ->reached YdB(dec_clock h)Yai x ->reached YdB(dec_clock k)Yai y ->0<clock k ->~(i<j)%nat).
{ intros x y X Y initial h k i j A B Ax By Pos L.
destruct(proj2(YjGX _ _ _ _ _ A B)L)as(u&R&Le).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Ax X))as T1;rewrite R in T1;cbn[snd]in T1.
pose proof(evaluate_clock YcP site _ _(surjective_pairing _))as T2.
pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ By Y))as T3;change(clock(dec_clock k))with(clock k-1)in T3;lia. }
intros A B X Y.
destruct(One en A)as(i1&h1&j1&I1&E1&C1&R1&P1).
destruct(One pre B)as(i2&h2&j2&I2&E2&C2&R2&P2).
destruct loop_entry_once as(Closed&Static&Mk).
assert(i1=i2)by exact(YdbB _ _ Closed QG.entry_call start _ i1 i2(proj1 M)Static Mk I1 I2);subst i2.
assert(j1=j2).
{ pose proof(No en pre X Y _ _ _ _ _ E1 E2 R1 R2 P2);pose proof(No pre en Y X _ _ _ _ _ E2 E1 R2 R1 P1);lia. }
subst j2;assert(h1=h2)by exact(proj1(YjGX _ _ _ _ _ E1 E2)eq_refl);subst h2.
exact(YjGW _ _ _ C1 R1 R2).
Qed.
End QcrQ.
Module QcrR.
Import QcJS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QbJ2 QcV QaVz QbI QaT.
Import QtE QcJL QbJ3 QcJJ QcJN QahF QFx QjC QdK QCl QSY Q3B Qvh Qb0t QeA QlQ QiA QuX QcJO QcJM Qxk QdD QVE.
Local Example transaction_digit_check:Ydun Yvl=true.
Proof. vm_compute;reflexivity. Qed.
End QcrR.
Module QcrS.
Import Qag.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp.
Local Abbreviation price:= (Yfd "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydg false)=Some YC8/\
spine_slot price(strlit "sender")sender_body=true/\
YlJ validation(before_mark price YehV)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QdK QjC Qxk QVE QcrR Q3B QuA Qc2.
 
Theorem YjGZ input ctxt s0 k en m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->reached Yai en(Ydg false)m ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->exists alloc key,caller_path mark YC8 alloc(Ydg false)m/\
Yo alloc key/\Ya p(strlit "sender")key/\
forall a,YdN start a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Seen Cut Path.
pose proof(Yn _ _ _ _ _ _ Root Seen)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(YwK mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YPw price YfS p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yemw _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>YejI start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(YxA _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YejK _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start YehV post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfJ _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact Yadx).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf7 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros a(Sponge&_&_&Dig)EndA.
destruct(Ydup start en Yvl Yai M Base(YGW _ _ D)QcrR.transaction_digit_check eq_refl Root)as(digits&Dw&Ws&_).
match type of Rb with reached _ _ _ ?s=>assert(Stable:forall q y,reached sender_body s q y ->FLOOKUP(globals y)Yhy=Some(ValWord digits))end.
{ intros q y T.
rewrite(proj2(Yal _ _ workspace_table_checked Yai en q y(YP _ _(proj1 M)_ _ Root)eq_refl(Yn _ _ _ _ _ _ Seen(Yn _ _ _ _ _ _ A(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)T)))));exact Ws. }
destruct(YejD start _ post lower hp key a digits
M Base U P Rb Run ltac:(pose proof(YaE _ _ _ _ E);lia)Sender Hptr ltac:(lia)Sponge EndA(Dig digits Dw)Stable)as(_&Same).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post),Same,Mem;reflexivity.
Qed.
End QcrS.
Module QcrT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh Qjs QdW QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU QXD QcEO Q8J Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QSq QU Qav Qaj Qbj QcA QaM Qdp Qq9 Qmr QvV QD3 Qon QY Qad QeC Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca QaB Qda Qai QcEa QcEZ Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT Qcb QcFQ QgF Qlo QYj QPO QRc Qcj QcFW QcFi.
Import QcrO QcFz QcrP QcrQ QcrN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import QcrS QuA.
Theorem YjGa input ctxt s0 k first en m p lower bs pl rows n bo arr c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path(Yfd "price")YfS p(Ydg false)m ->lower<=clock p ->mapped first ->YnC start first bo arr ->Yj first bo 32=Word rcs ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->Yga first bo arr pl rows n bs c en ->forall a,YdN start a ->w2n a+8<=w2n bs ->memory p a=memory en a.
Proof.
intros D start U P At Fresh Path Time Mf Output Rcs Low Bo Arr(_&Inv&Word&Rows)a Spot Early.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YVn start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YekT start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y3h start en m false lower bo arr pl rows n bs c
M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(YjGZ input ctxt s0 k en m p lower D U P At Seen Time Path)as(alloc&key&Hd&Heap&Sender&Recover).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf c dir floor
M B U P Mid Hd ltac:(lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&_).
pose proof Ga as(ha&_&_&Ha&_&_&BsTs&TsKey&_).
unfold Yo in Ha,Heap;rewrite Heap in Ha;injection Ha as<-.
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjGO start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
rewrite(Recover a Spot ltac:(lia)),(WordsA a ltac:(lia)ltac:(lia)).
destruct(YtW start en m lower M B Site U P Te Fresh)as(top&Htop&Ts&_&_&_&FreshWords).
pose proof G as(_&_&_&_&_&_&_&_&_&Ts0&_).
rewrite Ts in Ts0;injection Ts0 as<-.
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
apply FreshWords;unfold sourceBase;lia.
Qed.
End QcrT.
Module QcrU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh Qjs QdW QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU QXD QcEO Q8J Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QSq QU Qav Qaj Qbj QcA QaM Qdp Qq9 Qmr QvV QD3 Qon QY Qad QeC Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca QaB Qda Qai QcEa QcEZ Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT Qcb QcFQ QgF Qlo QYj QPO QRc Qcj QcFW QcFi.
Import QcrO QcFz QcrP QcrQ QcrN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import Qtt QcrT QAV QTf QuA.
 
Definition YjGb(start en site:S)lower pl bs:=forall mid p e,evaluate(Qc2.fresh_tx_call,en)=(None,mid) ->caller_path(Yfd "price")YfS p(Ydg false)mid ->caller_path YeE Yeb e YfS p ->Y4S start site e(lower+1) ->Y2I start p e pl bs.
Theorem YjGc input ctxt s0 k lower first en site bo arr pl rows n bs c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->mapped first ->YnC start first bo arr ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yai en ->Yga first bo arr pl rows n bs c en ->reached Yai en YcP site ->YLB start site(lower+1)bs ->YjGb start en site lower pl bs ->Y2I start en site pl bs.
Proof.
intros D start U P Low Bo Mf Seed Rcs At Guard Hit(e&pl0&rows0&n0&bo0&arr0&tx&log&buf&Route&_&_&world&item&_&_&_&_&Layout)Bridge.
pose proof(proj1 Layout)as(h&_&_&Hp&_&_&BsTx&TxH&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yai pre YcP site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjGY start en pre site M At PreAt Hit PreSite)as<-.
destruct(YwK(Yfd "price")YeE _ _ _ _ _ ToE(ltac:(vm_compute;reflexivity):first_before(Yfd "price")YeE(Ydg false)=Some YfS))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
pose proof(YjGa input ctxt s0 k first en mid p lower bs pl rows n bo arr c rcs
D U P At Fresh Head ltac:(lia)Mf Seed Rcs Low Bo ltac:(lia)Guard)as Pre.
intros b key a Rb K F Spot Pl Bs.
rewrite(Keep h a Hp(proj1 Spot)ltac:(lia)),(Bridge mid p e Fresh Head Tail Route b key a Rb K F Spot Pl Bs).
exact(Pre a Spot ltac:(lia)).
Qed.
End QcrU.
Module QcrV.
Import QuA QTm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QagP Qaai QbWo QuU Qbo Qb2e QcE5 QcE6 QcEB QbXD QaD QrH QcQ QcEC Qb2f QTl QvE Qd0 QcA QTe Qb2b QbWn.
Local Abbreviation cut:= (before_mark YeE Ypl).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YOF allowed cut=true/\
(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP Yh(edit_name balance)=Some(edit_params balance,(YqO balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yh ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YqO balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YjGd(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhJ tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS price ->reached YfS price Ypl s ->caller_path YeE Yeb e Ypl s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b \/YdN start b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached YfS price(YqO balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YqO balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached YfS price YrI u ->evaluate(YrI,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(Yz0 _ _ _ _ _ Path)as(last&Before&Last).
destruct(YBb _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YW0 start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(Ycy bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YhJ tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlF cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6Z YeE Ypl s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(YfF _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaO _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;destruct(FloorR b len O)as[Hhi|(Hsp&Hnib&_)];
[lia|split;[apply Hnib;exact(eq_trans(eq_sym(Yk5 input ctxt s0 k out en1 _ D Out At1))Nib)|exact Hsp]])SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrI,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yemt bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(YbV 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y2V _ s pair(proj1 Ms)YOF allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydti;exact(YcsU cut s pair p Sp).
Qed.
End QcrV.
Module QcrW.
Import Qb2f QTm QbT QuA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QuU.
Local Abbreviation mark:=(Yfd "acct").
Local Example shape_checks:first_before mark YeE YsR=Some second_account_site/\
arithmetic_prefix mark YsR=true/\spine_slot mark(strlit "sender")YsR=true/\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Ypl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb2e QTe QcQ.
Theorem YjGe input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YsR p ->caller_path YeE Yeb e YsR p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached YsR p Ypl bound/\
caller_path YeE Yeb e Ypl bound/\
Ya bound(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b \/YdN start b) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Ycy bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\
(forall b len a,regions b len ->YB b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage p ->YhJ tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(YwK mark YeE _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YPw YeE Yeb e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypl eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yi guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEv input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)];
[lia|split;[apply Hnib;exact(eq_trans(eq_sym(Yk5 input ctxt s0 k out en _ D Out Here))Nib)|exact Hsp]])Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:YhJ tx storage en).
{ change(YhJ tx storage s);unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)];
[lia|split;[apply Hnib;exact(eq_trans(eq_sym(Yk5 input ctxt s0 k out en _ D Out Here))Nib)|exact Hsp]])Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End QcrW.
Module QcrX.
Import Q9X QTm QbT QuA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Local Abbreviation acct:= (Yi guestFn_get_account).
Local Example YeAV:Y9R=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YenA:prefix_target(Yfd "acct")[strlit "sender"]check=Some Y9R/\
arithmetic_prefix(Yfd "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjGf input ctxt s0 k out s t lower key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b \/YdN start b) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Ycy bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\
forall b len a,regions b len ->YB b len a ->memory next a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YenA as(Prefix&Pure).
destruct(YgK _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjU _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemj input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite YeAV in Sub,Seen.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _(or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)];
[lia|split;[apply Hnib;exact(eq_trans(eq_sym(Yk5 input ctxt s0 k out seen _ D Out(Yn _ _ _ _ _ _ Site Seen)))Nib)|exact Hsp]])Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End QcrX.
Module QcrY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Import QcrX Q7B QuA.
Theorem YjGg input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,regions b len ->w2n bs<=w2n b \/YdN start b) ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->Ycy bs pl rows n bo arr tx log buf regions t/\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\
forall b len a,regions b len ->YB b len a ->YdN start a ->w2n a+8<=w2n(YE bs) ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(YjGf input ctxt s0 k out s t lower key rv D U P Out Site Run Cut Sender)as(next&last&Visit&Rest&Exit&Name&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia)High Q L C)as(Ln&Cn&First).
pose proof(Yn _ _ _ _ _ _ Site Visit)as ToNext.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YB b len a ->YdN start a ->w2n a+8<=w2n(YE bs) ->memory v a=memory next a).
assert(Kept:Ycy bs pl rows n bo arr tx log buf regions last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell dir floor/\watch last).
{ apply(ordinary_admission_suffix_regions watch input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out ToNext Fl Low Buf Key Tx Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_introl Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Keep W b len a O A Lo Hi.
rewrite(YfLe input ctxt s0 k u v a r D(proj2(proj2(proj2 Lo)))
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ ToNext R))Exec a(N.le_refl _)).
exact(W b len a O A Lo Hi).
- exact Rest.
- exact(conj Ln(conj Cn(fun _ _ _ _ _ _ _=>eq_refl))). }
destruct Kept as(Lt&Ct&Words).
split;[change(Ycy bs pl rows n bo arr tx log buf regions(Yl t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End QcrY.
Module QcrZ.
Import QuA QcrV QcrW QcrY Q7B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QbT Qkg Qez QU Qav QFg Qan Qaj QaM QaD QaN QQ QFl Q9D QcEK QcED Q3D QRc Qb2f QTe QFo Qai QJ Qac QcEy Qaa Qaq QbXD QG Qaz Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yh guestAst.
Theorem YjGh input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=YmS(Ype bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path YeE Yeb e YfS p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n bs<=w2n log ->w2n bs<=w2n(YE bs) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b \/YdN start b) ->
(w2n bs<=w2n(YE bs) ->reg(YE bs)64) ->query_owned reg key ->Ycy bs pl rows n bo arr ts log buf reg p ->query_owned small key ->Ycy bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->YhJ ts storage p ->Ycy bs pl rows n bo arr ts log buf reg e/\
forall b len a,reg b len ->YB b len a ->YdN start a ->w2n a+8<=w2n bs ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J LogLow KeyLow SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yenb input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycy bs pl rows n bo arr ts log buf reg en)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycy bs pl rows n bo arr ts log buf small en)by(change(Ycy bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YjGg input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YhJ ts storage en)by(change(YhJ ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:Ycy bs pl rows n bo arr ts log buf reg bound)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:YhJ ts storage bound)by(change(YhJ ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YjGe input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfS p)Edge)Seen)as Rq.
destruct(YW0 start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root YfS p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YB b len a ->YdN start a ->w2n a+8<=w2n bs ->memory v a=memory q a).
destruct(YjGd watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(YfLe input ctxt s0 k u v a r D(proj2(proj2(proj2 Lo)))
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site R))RunE a(N.le_refl _));exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A Lo ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcrZ.
Module Qcra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh Qjs QdW QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU QXD QcEO Q8J Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QSq QU Qav Qaj Qbj QcA QaM Qdp Qq9 Qmr QvV QD3 Qon QY Qad QeC Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca QaB Qda Qai QcEa QcEZ Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT Qcb QcFQ QgF Qlo QYj QPO QRc Qcj QcFW QcFi.
Import QcrO QcFz QcrP QcrQ QcrN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import QcrU QcrZ QuA Qcq.
Lemma YjGi(s:S)bs pl rows n bo arr tx log buf(a:word 64):88<=w2n a ->w2n a+24<=w2n bs ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(fun b len=>b=a/\len=24)s.
Proof.
intros Low End Active;split;[exact Active|split].
- destruct Active as(h&_&_&H&_&_&BT&Th&_).
intros hp P b len(-> & ->);unfold Yo in H,P;rewrite H in P;injection P as<-;lia.
- intros hp old fresh P Bl Tr G q I b len c k(-> & ->)Seg.
pose proof(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;right;right;right;right;right;split;reflexivity)Seg)as Away.
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in*;lia.
Qed.
Theorem YjGj input ctxt s0 k first en site lower bs pl rows n bo arr c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->mapped first ->YnC start first bo arr ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr+128 ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->Yga first bo arr pl rows n bs c en ->YjGb start en site lower pl bs.
Proof.
intros D start U P At Mf Output Low Sponge Bo Arr KeyLo Code Sk(_&Inv&Word&Rows)m p e Fresh Head Tail Route.
pose proof Route as(_&_&_&_&_&_&Time&_).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Head));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YVn start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YekT start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y3h start en m false lower bo arr pl rows n bs c
M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor
D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(key&storage&Sender&Fit&Qsmall&Lsmall&C&Sl&Rt&Order).
pose proof CatEn as(_& (idx&hh&sk0&log0&owner&tab&_&Sk0&J0&_&_&JLo&_) &_).
rewrite Sk in Sk0;injection Sk0 as<-;rewrite J in J0;injection J0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yny Yai=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)FromPre));exact J).
pose proof(Yn _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
intros be name a Reach Nm Addr Spot Pl Bs.
set(small:=YmS(Ype bs pl rows n bo arr ts log buf)key).
set(reg:=fun b len=>small b len \/ (b=a/\len=24)).
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
pose proof(YjGP p bs pl rows n bo arr ts log buf _ _ Lsmall(YjGi p bs pl rows n bo arr ts log buf a ltac:(lia)Bs(proj1 Lsmall)))as L.
assert(Q:query_owned reg key).
{ split;[exact(proj1 Qsmall)|]. intros v W;destruct(proj2 Qsmall v W)as(b&len&O&In).
exists b,len;exact(conj(or_introl O)In). }
destruct(YjGh input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Ro SiteOut Tail ltac:(lia)BoP Jp ltac:(lia)ltac:(lia)Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender
ltac:(intros b len[[(_&O)|(-> &_)]|(-> &_)];[now left|left;lia|now right])ltac:(intro Lo;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(_&WordsE).
exact(WordsE a 24 a(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia)Spot ltac:(lia)).
Qed.
End Qcra.
Module Qcrb.
Import QcqY Qn0 QAm Qb9 Qas Qcj Qd6.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg.
Import QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w.
Import QcqZ Qfm QdC Qea QlS.
Import Q82 QSb Q6D Qchg QFZ Qtz Q3c.
 
Definition YjGk(start caller:S)bs pl rows n bo arr tx log buf msg fence first(P:word 64->N->Prop) (Inner:table_instance->Prop):=exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Yba start ws/\
Yrm O ws item bs pl rows n bo arr tx log buf fence first/\
YRl O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller/\
You O ws item bs pl rows n bo arr tx log buf msg fence first caller/\
Yto bs tx msg item/\
(forall b len,Yhu bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx) /\
forall b len,P b len \/YI5 Inner b len ->forall a,YB b len a ->outside(Yhu bo rcs j raw rd stb sd rc sc)a.
Section Receipt.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yeu caller.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis Pairs:YC QG.entry_call start lower.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yl cut=Yl u.
Theorem YjGl(sys:S)bs pl rows n bo arr tx log buf msg fence first
v prev Inner hp0 registry oldRegions private owns:Yix8 sys bs arr buf v prev Inner hp0 registry oldRegions private ->Yo sys tx ->YjGk start caller bs pl rows n bo arr tx log buf msg fence first private Inner ->Y7 caller bs tx msg fence first(YBV sys bs tx arr owns) ->payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\
Y7 u bs tx msg fence first(YBV sys bs tx arr owns) /\
Yb9 private caller u/\Yb9(YI5 Inner)caller u.
Proof.
intros(_&_& (last&dir&origin&base&records&zones&X&Saved& -> &Clear) &_&_&Installed&_)Ptr(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out&del&World&Layout&Storage&P&Gaps&Older&Outside)Group.
split.
{ exists O,ws,item,be0,rcs,skey,fee,j,raw,rd,stb,sd,rn,rc,sn,sc,out,del.
exact(conj World(conj Layout(conj Storage(conj P(conj Gaps Older))))). }
pose proof(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame)as Extra.
destruct(Extra _ Group)as((_&Next&_) &Keep).
split;[exact Next|].
destruct Layout as((Lo&_) &Key&_&_&Log&_).
specialize(Clear tx Ptr).
pose proof(proj1 Clear)as Span.
destruct(Extra _(YirI sys caller bs tx arr _ msg fence first owns
ltac:(lia)ltac:(lia)Clear Group))as(_&Words).
split.
- intros b len a Part W.
pose proof(Span b len(or_introl Part))as(L&_).
apply Words;split;[exists b,len;split;[now left|split;[lia|split;[lia|exact W]]]|exact(Outside b len(or_introl Part)a W)].
- intros b len a(q&I&Seg)W.
destruct(Installed q I)as((Bounds&_) &Good).
pose proof(proj1(Bounds b len Seg))as L.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
apply Keep;split.
+exists b,len;split;[right;exists q;exact(conj(Good tx Limit)Seg)|].
split;[lia|split;[lia|exact W]].
+exact(Outside b len(or_intror(ex_intro _ q(conj I Seg)))a W).
Qed.
End Receipt.
End Qcrb.
Module QKD.
Import QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij Qag Qaf QWz Qaa QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QaR QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD.
Open Scope N_scope.
 
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR.
Import QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c.
Import QRS Qcrb QdC QgT QeI QcpL Qac QJM.
Definition YjGm(start sys caller b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,Yj5o sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first initialX,let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
w2n arr+128<=floor/\
Yby b msg/\
YjGk start caller bs pl rows n bo arr tx log buf msg fence first private Inner/\
Yb9(YixC sys dir)sys b/\
96<=w2n stop-w2n packet/\
Ys9(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first/\
Ywy sys sys caller bs tx arr/\
Yj5a sys caller packet/\
(forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRH sys b p) /\
named_storage_index_covered b initialX/\
Ydn b bs tx buf arr msg owns initialX/\
YdP b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYC(YBE private)initialX hp0 hp packet/\
Yk7 registry oldRegions records zones/\
exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yx ix)) /\
Yau ix=60/\YrD b hp parts records zones ix) /\
w2n msg+176<=w2n packet/\
Y7 caller bs tx msg fence first(YBV sys bs tx arr owns) /\
account_snapshot sys b bs tx/\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Theorem YjGn input ctxt s0 k lower(sys caller cut u:S)bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yai sys ->reached Yai sys Yeu caller ->reached Yeu caller Ybm u ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->YjGm start sys caller u bs pl rows n bo arr ->YjDl start sys caller u bs pl rows n bo arr.
Proof.
intros D start M Base Root At Reach U P Run Time Frame Work buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&ArrFloor&Warm&Data&DirKeep&Size&Iter&Kept&OldMotion&Header&Index&Workspace&Input&FitPacket&Protected&Snap&WSName&LogName).
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yj5q start sys u tx M Base Root(Yn _ _ _ _ _ _ At Reach)Ts)as Ptr.
destruct(YjGl input ctxt s0 k lower caller cut D M Base(Yn _ _ _ _ _ _ Root At)U P Run Time u Frame sys bs pl rows n bo arr tx log buf msg fence first v prev Inner hp0 registry oldRegions private _(proj1 Archive)Ptr Data Protected)as(Packet&Next&PV&QV).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,initialX.
do 18(split;[assumption|]);exact LogName.
Qed.
End QKD.
Module Qcrc.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QaA QbA Qb3 QbI QcX Qdr Qkg Qzj QY QT Qag QU Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qh3 Qds Qcd QaH QaN QQ Qaw Q5h Qa9 Qeu Qab QaC QdB Qv6 QnD Qa0 QbJ QJ QbQ Qgh Qa4 Qaa QN Qdd Qfp Qc1 Qae Qam QiB Qrj Qb1o QFE QiY Qamr Qad Qjn Qb2v Qcp QeQ Qay QaI Qas Qac Qfh Qa3 Qiv QcQ Qo0 Qaq Qdy Ql7 Qbh QarY QiK QmA.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=exists hp r,Yo s hp/\Yx r=tab/\Yau r=size/\table_lanes r=lanes/\
YaP s hp r/\Yaw(YsS lo tab)r.
Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Hypothesis State:YOi u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.
Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp&r&H&At&Bt&Lt&Tr&Ap).
destruct State as(hp' &a&H' &Al&Lim&Contents&_).
assert(Eh:hp'=hp)by(unfold Yo in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,YsS lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(Yhi u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaP e hp r)by(apply(Yib u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:Yc1 e hp(YsS lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Ycz kv(Yau r)cell ->exists b n,Ym0(YsS lo tab)[]b n/\YB b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yau r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yx r))by(rewrite At;exact Ht).
destruct(YeoL e z hp(YsS lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&_).
exists stop,(YdD r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(Yib z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.
Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:Yl t=Yl s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp&r&H&A&B&L&T&Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yo;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(Yib s t hp r E T)|exact Ap]]]]].
Qed.
 
Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->Ycz(base+n2w(j*20))%w 20 a ->YB lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End PrecompilesL.
Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkF size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frameL(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\
FLOOKUP(globals s)YDA=FLOOKUP(globals s0)YDA.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\
forall a,Ycz kv size a ->YB lo(w2n tab-w2n lo)a.
Lemma warm_body_stepL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YOi s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frameL t/\YOi t lo tab size stride/\linked_companion t lo tab size lanes/\Yeke lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(Yekd s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yar _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybe u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem warm_loop_stateL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YOi s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frameL t/\YOi t lo tab size stride/\linked_companion t lo tab size lanes/\Yeke lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfT _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu&Fu&Tu&Lu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YQ _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At&Ft&Tt&Lt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(Yekf lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.
 
Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:sourceBase<=w2n tab ->YkF size ->8<=8*lanes ->YOi s lo tab size(8*lanes) ->Yd7 s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp&a&H&Al&Lim&Contents&Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YJz s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YZ,YJ8,YtA in Seg;cbn[Yx table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1&O2&O3&O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
 
Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->YxJ s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 ->
(exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) ->
(forall s3,YOi s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) ->
(forall a,YB lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result) ->reached root st0 YKI s1 ->caller_path Ym6 YcP site YKI s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(Yekd s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(YYp lo tab kv 20 Yekq At Kl Kh)
(created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base
ltac:(lia)Lo88 Gap ltac:(lia)(YYp lo tab kv 20 Yekq At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YQ _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Yeke lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1
ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yar _ _ protected_precompiles(Yeki,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(YcY _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite YgA by discriminate;rewrite Loc1;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YDA=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaS).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")Ybcq Ybct lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Cm4&Eff4).
- intros s j w _ I J Gd Nz;cbn[Ybct eval]in Gd;unfold YuX in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite Yekm in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yq by lia;reflexivity).
split;[cbn[Ybcq eval extra.OPT_MMAP];unfold YuX;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YQ _ _ _ _ E4 Mx3)as Mx4.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4
ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
 
assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite YgA by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YB lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold Yekk in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key Yekj lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Cm6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s Yekj=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply Yeko;[cbn[eval];exact I|exact(Ybe s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply YYp;[exact Yekq|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+exact Cm5.
+apply YaS.
+exact E6.
+pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof(Yekp m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6
ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
 
Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaP s hp r ->w2n hp<=w2n hq ->YaP s hq r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YlA s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):linked_companion s lo tab size lanes ->Yo s hs ->w2n hs<=w2n B ->Yo t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->linked_companion t lo tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yeq s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
destruct T as((Base&_&Wide&Rep) &_).
destruct(Ycw s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&_&Hi).
apply Keep;lia.
Qed.
 
Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YOi s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 ->
(exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) ->
(forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YOi s5(n2w 88)tab_ak 52 56 ->YAG s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->
(forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) ->
(forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YMA s5 ->caller_path Ym6 YcP site YMA s5 ->result) ->reached root st0 Yekl s3 ->caller_path Ym6 YcP site Yekl s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(Yhi s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(Yeku s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YDW bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YGU extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y2j ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yefg(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YQ _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YAG mid lo tab 20 24 hk).
{ apply(Yekv s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yo in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 Yeks(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
 
destruct(YvJ _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(YcY _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite YgA by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite YgA by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite YgA by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YAG x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:YxJ x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
 
destruct(YvJ _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry Yekt(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek
ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes
ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&CmK6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(Yeko s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s Yekt=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite Yekm in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yq by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply YYp;[exact Yekq|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt.
- apply YaS.
- exact E6.
- pose proof(YQ _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(Yhi x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(Yekp m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6
ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YAG x6 lo tab 20 24 hk).
{ apply(Yekv x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yo in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YB;rewrite W88;lia. }
destruct(YvJ _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YB;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia));
[rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6);
[| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YB;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
 
Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):linked_companion s(n2w 88)tab size lanes ->Yo s hs ->Yo t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yo in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yeq s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
pose proof T as((Base&_&Wide&Rep) &_).
destruct(Ycw s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&L24&Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YV in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.
 
Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->Yo u hp ->aligned 3 hp=true ->w2n hp<=w2n Yz ->YaP u hp r ->Yx r=tab ->Yaw owns r ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycz kv(Yau r)cell ->exists b n,owns b n/\YB b n cell) ->w2n kv+Yau r<=dimword 64 ->exists stop new,Yo t stop/\w2n hp<=w2n stop/\YaP t stop(YdD r new) /\Yaw owns(YdD r new) /\
forall b n a,owns b n ->YB b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yx r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaP e hp r)by(apply(Yib u e hp r);[reflexivity|exact Tr]).
assert(He:Yo e hp)by exact H.
assert(G:Yc1 e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,Ycz kv(Yau r)cell ->exists b n,Ym0 owns[]b n/\YB b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b&n&O&C);exists b,n;split;[left;exact O|exact C]. }
destruct(YeoL e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(Yib z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.
 
Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YAG s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YKF 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelF m h0 bo arr pl rows n bs cells u(clock site)) ->
(exists st pad,Yb5 s5 st pad YG) ->caller_path Ym6 YcP site YMA s5 ->(YOi s5(n2w 88)tab_ak 52 56 ->
(Yby site mv) /\Ya site(strlit "m")mv/\(YMk site mv h0 tab/\(eval s5(YKF 152)=Some(ValWord(n2w 0)) ->YelK site mv h0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YKF 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site/\
forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)R.
pose proof(Yekn m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Y9l s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yo s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite YgA by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YIa;apply(Yeg0 bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yel5 k In)). }
assert(Ti6:YAG s6(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yo in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ylx _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YKF 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb5 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
 
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(YelI s6(YKF 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yj s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj s7 mv field=Yj s6 mv field) /\(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\
FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\
FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
exists H7 kv,Yo s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yz/\
memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\
(r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YOB,s6)=(None,s7))in E7.
assert(A6:reached YMA s5 Yekz s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YMA s5 Yel0 s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YMA s5 YOB s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YelH m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh
Hs6 ltac:(exact(Ylx _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yel1,s6)=(None,s7))in E7.
destruct(YelC m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yo;rewrite G7;exact Hs6|split;[exact(Ylx _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&W7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YAG s7(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yo in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
 
destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Y7X s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yxq in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YAG s8(n2w 88)tab 20 24 tab_ak).
{ apply(YelB s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yo in*;rewrite G8;exact Hs'|unfold Yo in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yxq by lia;lia]).
assert(Hh8:Yo s8 H7)by(unfold Yo;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
 
destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yo in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(Yhi s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yel4 s8 _(mv+n2w 32)%w kv);[exact(Ybe s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yo s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yz/\YYS s8 hp tab 20 24 a/\
forall b len,owns b len ->YnJ b len tab(array_keys a)(array_nodes a)(array_order a)(YcX a)24/\
88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YnJ,YV.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,Ycz kv 20 c ->exists b len,owns b len/\YB b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(YYp(n2w 88)tab kv 20 Yekq At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(YYp tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yz)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yekx s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yo in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
destruct CmA8 as(ha&ra&Ha&Ara&Bra&Lra&Tra&Apa).
assert(Eh:ha=H7)by(unfold Yo in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_&_&_&RepA) &_);rewrite Ara in RepA.
pose proof(Ye6S s8 H7 H7 tab _ _ _ _ _ _ RepA(YJz s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yaw owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YV in*;rewrite W88 in*;lia.
- unfold YZ in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YV;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns
M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO
ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0&n0&O&C);exists b0,n0;exact(conj O C))ltac:(rewrite Bra;exact Fitk))as(stopA&newA&HA&LeA&TA&ApA&KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(YdD ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia)). }
pose proof(YQ _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yo in Q;rewrite Hh8 in Q;injection Q as<-.
apply YIa;apply(Yegq m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YB;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yefz bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
 
destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Y7X s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9
ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yxq in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Y7X s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YDW bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yxq in A by lia;lia. }
pose proof(YelJ _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yo s11 stopA)by(unfold Yo in*;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite Yxq in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:Yby s11 mv).
{ change(w2n mv+176<=w2n(theWord(Yj s11 mv 152)) /\w2n(theWord(Yj s11 mv 152))+88<=w2n(theWord(Yj s11 mv 160))).
assert(A:Yj s11 mv 152=Word tab).
{ unfold Yj;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as<-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !Yxq in E by lia;lia. }
assert(B:Yj s11 mv 160=Word tab_ak).
{ unfold Yj;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as<-;exact W160. }
rewrite A,B;cbn[theWord];split;[exact Mt|exact Gk]. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as<-;rewrite<-(IfCall Nz).
unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yj in*;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yxq;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as<-.
assert(H11:Yo s11 stop)by(unfold Yo;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(Yeku s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YAG s11(n2w 88)tab_ak 52 56 hp5).
{ apply(YelB s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as<-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YB;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk&knew&Hk&_&_&Ck&_&KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as<-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:YaB s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:YaB s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(YfL s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Yde s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in X by lia;lia);reflexivity. }
assert(K11r:YaB s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yan s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yj;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as<-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !Yxq in E by lia;lia. }
assert(S160:Yan s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as<-;exact W160. }
destruct(YekZ s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl
S152 S160 A11 K11r ltac:(apply(proj2(Yfk _ _));intros b l I;exact(Apart b l(or_intror I)))ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows&Both&Unique&Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey&KeyLow&KeyEnd).
split.
{ unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite Yxq by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yj;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88,Yxq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(YYp hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
*intros b len Seg.
assert(Away:YV tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(Yfk owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YV in*;lia.
*intros b len Seg;pose proof(KEnd b len Seg);unfold YV;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite Yxq in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.
 
Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop):
(forall x,watch x ->w2n YG<=w2n x/\w2n x+8<=w2n mv) ->mapped a ->Yo a mv ->w2n mv<=w2n Yz ->YkJ bo arr pl rows n bs cells a ->(exists c,cells c) ->
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) ->
(exists st pad,Yb5 a st pad YG) ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) ->
(exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\
w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) ->
(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(exists base,FLOOKUP(globals s1)YDA=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YB lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YKF 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) ->
(forall u,reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YelF a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YelG u(clock site)x) ->caller_path Ym6 YcP site YjI a ->(exists first,(Yby site mv) /\Ya site(strlit "m")mv/\YMk site mv mv first/\
(forall valid,(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->YelQ s1 mv valid) ->YelR site mv valid) /\YelS a site mv/\YelT a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA R.
pose proof(Yekn a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YIa;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached YjI a(DecCall(strlit "m")One(strlit "msg_new")[]YZV)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached YjI a YZV(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yefg(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yeg2 a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yaj _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YQ _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YelM mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YDW bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YIa;apply(Yeg0 bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YelO YelN YtD YjI a sm site mv Path Qm Msm Lmm
ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yz)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YDW bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YIa;apply(Yeg1 bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yo sn tab)by(unfold Yo;rewrite Gsn;exact Hmid).
pose proof(YDW bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yo in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YelP a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn
ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ylx _ _))ltac:(intros hp Hp;unfold Yo in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yo in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite YgA by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached YjI a YKI s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site YjI a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(Ylx _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site YjI a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelF a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YelG u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(Yn _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YOi s5(n2w 88)tab_ak 52 56 ->(Yby site mv) /\Ya site(strlit "m")mv/\(YMk site mv mv tab/\(eval s5(YKF 152)=Some(ValWord(n2w 0)) ->YelK site mv mv)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj site mv field=Yj s5 mv field) /\(forall recipient,eval s5(YKF 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yj site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site/\forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelG u(clock site)x) ->memory site x=memory s5 x).
{ destruct Result as(Tables&Fr&Kept);destruct(Tables Tk5)as(Links&Bind& (Pair&CreatedKey) &Field&Dest).
assert(Header:YelS a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yj.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yxq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YB;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:YelT a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YG)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(Yn _ _ _ _ _ _ Q5 AtU)).
+rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key&Target&Read&Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YKF 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as<-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yj in*.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yxq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YB;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor&Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ylx _ _)Atk Ti5 Gk CmA5 CmK5 Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia.
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yal _ _ Cs YjI a YMA s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yal _ _ Cp YjI a YMA s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End Qcrc.
Module Qcrd.
 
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
Import QG QJ Qax Qbj QQ Qqs QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qb1y Qae Qaq Qb2I Q4k Qb0h Qkg QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai Qb2J Qlo Qzj QOb Qb2K Qb2g QvJ Qag Qca QFE Qb2u Qb2t QY QRk Qcrc QiK QmA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells(watch:state 64 F->word 64->Prop):let inv:=YkJ bo arr pl rows n bs cells(F:=F)in(forall e h,caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->inv e ->Yo e h ->forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)mid ->lower<=clock site ->caller_path Ym6 YcP site(Ydg false)mid ->
(exists c,cells c) ->w2n YG<=w2n pl ->w2n bs<=w2n bo ->
(forall e,caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->inv e/\Yelr e bs(w2n YG)) ->
(forall e a mv,caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->(forall h,Yo e h ->w2n h<=w2n mv) ->warming_key_count a/\warming_row_inputs a) ->
(forall e a u mv,caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->Yo a mv ->(forall h,Yo e h ->w2n h<=w2n mv) ->reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\Yem9 u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->Yem9 u key(fun y=>y=x)) ->
(forall msg,Ya site(strlit "m")msg ->Yby site msg) /\inv site/\
((forall e,caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\
exists e,caller_path YeE Yeb e(Ydg false)mid/\lower<=clock e/\
YeoI e site/\YeoH e site/\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(YwK Ylp Ym6 _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YwK YeE Ylp _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(YaE _ _ _ _ Ras)as Ta;pose proof(YaE _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie&Fl).
pose proof(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yelx start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&Order).
pose proof(Yn _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeaL start mid lower M B U P Mid ltac:(pose proof(YaE _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm e a mv ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit Order)as((k&Nk&Bound) &Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(Yela mid a h mv(n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(YbxA start e Yeb M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n mv)by(intros x W;pose proof(WordRange e eh ToE ltac:(lia)Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(Yby site mv) /\Ya site(strlit "m")mv/\YMk site mv mv first/\
(forall valid,(forall sn s1 tab,reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->YelQ s1 mv valid) ->YelR site mv valid) /\YelS a site mv/\YelT a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site(watch e)WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists Yc9,Yc8;exact Lay)KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA&TX);split;[|exact(conj KA TX)].
destruct(Yemb start sn s1 tab M B(Yn _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L&R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia)EtoA ToA Ha Order R Sender Keep)as(key&Name&Pair&Words).
split;[exact(YemF a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name Pair)|].
intros x W;exact(YemG u key(clock site)x(path_mapped _ _ _ _ Ma R)Name(Words x W)).
- exact After. }
destruct Fr as((first&Links&Named&Tables&Target&Header&Older) &Fr&Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(Yelq start e a eh bo arr pl rows n bs cells Yc9 Yc8
M AtE EtoA He Le Cells Ie);[|exact(Yelw start e M B AtE)].
intros d x D Read;exact(Yelt e eh bs pl rows n bo arr d _ He(proj2 Ie d D)Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold Ya in Named,Hm0;rewrite Named in Hm0;injection Hm0 as<-;exact Links|].
split;[exact(Yefy bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras)Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(YDW bo arr pl rows n bs cells e eh a Ma(reached_byte_order _ _ _ _ Rea)Fa)as(_&_&_&_&K1).
destruct(YDW bo arr pl rows n bs cells a mv site Ms(reached_byte_order _ _ _ _ Ras)Fr)as(_&_& (top&Ht&Low&High) &_&K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(Yn _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Rea Ras))|]].
intros key[->|In].
+exact(proj2(Yal _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me)
(proj2(proj2 environment_sender_slots)) (Yn _ _ _ _ _ _ Rea Ras))).
+rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top&warm&Ptr&Al&Lim&Room&Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older(Yeo6 start a site mv(proj1 M)Ma Ha Limit AtA Header)))))))))].
apply(Target(YeoE e));intros sn s1 tab Q Edge Tab.
exact(proj2(YeoF start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia)Ie He x W)as(Floor&BoundX);exact(Yemh e a eh _ _ x Me He Le(Yelw start e M B AtE)EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c&C).
apply(Yemc a site mv bs pl rows n bo arr c cells Ma(path_mapped _ _ _ _ Ma Ras)
(reached_byte_order _ _ _ _ Ras)Ha C(proj2 Ia c C));[|exact Fr].
apply(Yemc e a eh bs pl rows n bo arr c cells Me Ma(reached_byte_order _ _ _ _ Rea)He C(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End Qcrd.
Module Qcre.
 
Import Qtn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QP9 QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEQ QcER QcES Qw1 QHT QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QcET Qb2u QPO QFE QHr QeE QaD QcEU QoY QcEV QcEW Qmi QcEY QM4 QaR QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QZ QaH Qcy QaP.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qc2 Qam QaV QbJ QaB QnD QcEQ QHT.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qca Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu Qcrd QiK QmA.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall pre m site,reached QG.entry_call start Yai pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Yo0 pre bs bo arr ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->caller_path Ym6 YcP site(Ydg false)m ->lower<=clock site ->inv m ->YeaT bo arr pl rows n bs cells m ->
(forall msg,Ya site(strlit "m")msg ->Yby site msg) /\
inv site/\ ((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\exists e,caller_path YeE Yeb e(Ydg false)m/\
lower<=clock e/\YeoI e site/\Yj site bo 24=Yj e bo 24/\
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\
(forall prop,Yuq e bs prop ->Yuq site bs prop) /\
(forall protected,88<=w2n protected ->w2n protected<=w2n arr ->
(Yhlz e bs pl rows n bo arr protected/\YTC e/\Yg5T e bs) ->Yhm1 e lower ->forall c,cells c ->YNj start site bo arr pl rows n bs c protected).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YCI input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqa input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc2.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekT start pre m lower bs pl rows n bo arr c M(Yae _ _ _ D)U P
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yq;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yo e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->Yo a mv ->
(forall h,Yo e h ->w2n h<=w2n mv) ->reached YjI a YOB u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,Yem9 u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yhma input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yend start e a u bs pl rows n bo arr tx log buf key mv _ M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YenO u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->Yby site msg) /\inv site/\((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\
exists e,caller_path YeE Yeb e(Ydg false)m/\lower<=clock e/\
inv e/\YeoI e site/\YeoH e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yo in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(Yhlv e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells
D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yai pre YcP site)by(eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YP _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(Yn _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)LocalSite));exact J.
+split.
*rewrite(proj2(Yal _ _(proj1 builder_key_checks)_ _ _ _ PreCode(eq_refl:keeps_key YbC Yhr Yai=true)LocalSite));exact B.
*split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg&Yhmc&Named&WarmTables&Value&Origin).
pose proof(Yhmb e site bo arr pl rows n bs d tx log buf dir floor fence msg Yhmc(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor WarmTables)as(SiteGroup&Bounded).
pose proof(YfpQ e site bs pl rows n bo arr tx log buf d dir floor fence(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor)as Registration.
assert(SenderRegion:YL0 site bs tx msg fence Yhmc).
{ pose proof Data as(_&_&Dom&Byte&Globals).
destruct(Yhm5 e site bs pl rows n bo arr tx log buf msg fence Yhmc _ key L Fence
SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In YhC];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
exists key;eexists;exact(conj SenderCell(conj Query(YAE site bs tx msg fence Yhmc _ Owned))). }
pose proof Origin as(a0&_&_&_&_&_&_&_&_&gas&bank&available&RegWord&BankWord&Free&Sum&Cap).
pose proof(Yg5U e site msg bs Value InBlock)as Range.
assert(EmptyEnv:Yj site msg 24=Word(n2w 0) ->Yg1 site msg fence).
{ intro Zero;apply(Yhm2 e site msg Yhmc fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(YemG u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ Yhmc(conj Named(conj WarmTables(conj(ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0&os&fs&Hp0&_&_&BT&TxEnd&_).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as<-.
pose proof Data as(_&_&Dom&Byte&Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(Yeog e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=Yhly e site bs pl rows n bo arr tx log buf h0 protected Group(GapE tx log buf Group)Hp0 LoProtected HiProtected ltac:(lia)Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In YhC];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmZ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->Yby site msg) /\inv site/\ ((forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yo0 e bs bo arr) ->Yo0 site bs bo arr) /\
exists e,caller_path YeE Yeb e(Ydg false)m/\ lower<=clock e/\
YeoI e site/\YeoH e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yae _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlu e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YeoG start e a sn s1 mv tab M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA
Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qcre.
Module Qcrf.
 
Import Qtn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QP9 QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEQ QcER QcES Qw1 QHT QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QcET Qb2u QPO QFE QHr QeE QaD QcEU QoY QcEV QcEW Qmi QcEY QM4 QaR QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QZ QaH Qcy QaP.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qc2 Qam QaV QbJ QaB QnD QcEQ QHT.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu Qcrd QiK QiB Qca Qcq.
Import words.
Import asm.
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf QeD Qao QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca Qcre QcEx Q6u QpE QcEa QmA.
Open Scope N_scope.
 
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->
(forall pre mid e,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->Yhlz e bs pl rows n bo arr bo/\YTC e/\Yg5T e bs/\Yhm1 e lower) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YNj start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->Yby sc msg).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexi start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YVn start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(Yhme en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End Qcrf.
Module Qcrg.
 
Import Qtn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QP9 QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEQ QcER QcES Qw1 QHT QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QcET Qb2u QPO QFE QHr QeE QaD QcEU QoY QcEV QcEW Qmi QcEY QM4 QaR QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QZ QaH Qcy QaP.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qc2 Qam QaV QbJ QaB QnD QcEQ QHT.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu Qcrd QiK QiB Qca Qcq.
Import words.
Import asm.
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf QeD Qao QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml QaY Qau QkR QPL QwB QaX Qbw QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM QMX Qw1 QiB QTk Qcre QcEx Q6u Qb2f QbXD QcEK QcEy QcED QcFS QcE4 QaT Qax Qkh Qbi QcFU QcFV QcFA QcFf QcFh QcFe QcFg QcFX QbXB QoI QoZ Qjn Qaw4 QgF QYj QPO QRc Qcj Q5D QcFP QcFO Qlo QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcF8.
Import QcFQ Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ.
Import Qb2u QcFW QpE QcFB QcFN QPI QJP Qmw QbW QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QHr QcFt QcFv QcEV QoY QSM QRx QcEW QcG0 QcFj QSS QcFi Qcrf QcG2 QmA.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YNj start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->Yby sc msg).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhp4 input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qcrg.
Module Qcrh.
 
Import Qc2z.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiB.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 Qcrg QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y QND QcHO QcC6 QbXK QcBt QaD Qa4 QHr QcHP QlA QBL QdX QY QmA.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import QHh QN6 Qu2 QwI Qca.
Local Abbreviation RState:=(state 64 HostMemory.HostMemory).
 
Theorem payment_history input ctxt s0 k lower(sc first entry:RState)bo0 arr0 pl0 rows0 n0 bsInput c0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->reached QG.entry_call start YcP sc ->lower+1<=clock sc ->reached QG.entry_call start YaV first ->YbR first bo0 arr0 pl0 rows0 n0 bsInput c0 ->reached QG.entry_call start Yai entry ->lower+1<=clock entry ->count_state start entry bo0 arr0 pl0 rows0 n0 bsInput c0 ->YilD start(clock entry) /\Yga first bo0 arr0 pl0 rows0 n0 bsInput c0 entry.
Proof.
intros D start U P Prior scAt scTime First FirstCat At Enough State.
assert(Res:YhsX(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{ intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Prior b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}
rename scAt into Site;rename scTime into Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yhs0 input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXx start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower+1<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower+1<=clock hret ->
(Yga b bo arr pl rows n bs ws h/\YjT h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws hret/\YjT hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjs h Ygx h).
{ change(reached(Seq Ygx YhQ)h Ygx h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y2u input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->lower+1<=clock init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(YhsG input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(clock entry)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(RetAt:Yey6 start(clock entry)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
split;[exact(conj KW RetAt)|].
pose proof(YfH start first b(proj1 M)First Rb)as Eb;subst first.
destruct(YiOI b bo arr pl rows n bs ws bo0 arr0 pl0 rows0 n0 bsInput c0 Cat FirstCat)as(Ebs&Earr).
subst bsInput arr0.
assert(Ebo:bo=bo0).
{ destruct Cat as(_& (i&h&key&j&owner&tab&_&_&_&_&_&_&_&_& (N1&_) &_) &_).
destruct FirstCat as(_& (i' &h' &key' &j' &owner' &tab' &_&_&_&_&_&_&_&_& (N2&_) &_) &_).
rewrite N1 in N2;now injection N2. }
subst bo0.
destruct(StateAt entry At Enough)as((Map&_&Value&Layout) &_).
destruct State as(((Current&_) &_) &Zero0).
split;[exact Map|split;[split|exact(conj Value Layout)]].
- exact(YQx entry bo arr pl0 rows0 n0 bs c0 _ Current Zero0).
- intros c ->;exact Current.
Qed.
End Qcrh.
Module Qcri.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QwL QaA QaI QPm QaW QbF Q0A Qv1 Qzs Qu3 QCN.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS QUD QSE Qcr7 QtL QiG Qm0 QrD QaR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YjGo(s:S)dir parts records zones index(b:word 64)(len:N):Prop:=exists hp,Yo s hp/\(Yen s hp dir parts records zones b len \/YZ index b len).
 
Theorem YjGp start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs(s:S)hp:let V:=YiH raw rdata rcap stable sdata scap in
Yo s hp ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->exists dir parts records zones index,YcM s hp dir parts records zones/\
(forall b len,V b len ->Ycx parts records zones b len) /\
FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) /\YaB s hp index/\Yaw V index/\
(forall b len,YjGo s dir parts records zones index b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\
Yuq s bs(fun items=>forall r,List.In r items ->Yaw(YjGo s dir parts records zones index)r).
Proof.
intros V H(_&h&_&At&_).
pose proof At as(Hh&Cat&_&_&_&_&_&_& (_&_&Ix& (dir&parts&records&zones&buf&floor&W&Prot)) &_).
assert(h=hp)by(unfold Yo in H,Hh;rewrite H in Hh;now injection Hh);subst h.
pose proof W as(Dir&Views&Addr& (Fl&_) &_).
pose proof Cat as(_&_& (h&log&buf0&items&r&H0&_&_&_&_&_&Bind& (Items&_) &_&_&Nm&_&Low&Ready&Peers&_) &_).
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h.
exists dir,parts,records,zones,r.
split;[exact Dir|split;[exact Prot|split;[exact Nm|split;[exact Ready|split;[exact(Ix r Nm Ready)|]]]]].
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Lists.
split.
- intros b len(h&H1&Pc);assert(h=hp)by(unfold Yo in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sg].
+pose proof(Yu2 s hp dir parts records zones floor Lists Addr b len Pc)as Lo.
split;[lia|split;[|exact(proj1(YeFY s hp dir parts records zones(w2n hp)Dir(N.le_refl _))b len Pc)]].
destruct Pc as[T|[(_& ->)|(ad&j&_&_& ->)]];[exact(YjFk _ _ _ _ _ _ T)|lia|lia].
+pose proof Ready as(Base&_&Wide&Content).
destruct(Yhi s hp _ _ _ _ Content Base Wide b len Sg)as(_&X2&X3).
pose proof(proj1(Yde s hp r b len Ready Sg));split;[lia|split;assumption].
- intros top xs Slots Rx.
assert(E:xs=items)by exact(YuK s top hp bs _ xs items Slots Bind Rx(fun q I=>proj1(Items q I))).
subst xs;intros q In b len k m(h&H1&Pc)Sg.
assert(h=hp)by(unfold Yo in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sr].
+destruct(proj1 Views items Bind(fun p I=>proj1(Items p I))q In k m Sg)as(C1&C2&C3).
exact(YCc s hp dir parts records zones k m Lists C1 C2 C3 b len Pc).
+pose proof(Peers k m b len(or_intror(or_intror(ex_intro _ q(conj In Sg))))Sr);unfold YV in*;lia.
Qed.
End Qcri.
Module Qcrj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QwL QaA QaI QPm QaW QbF Qjs Q0A Qv1 Qzs Qcr7 Qcri.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS QUD QSE Qcr7 QtL QiG Qm0 QrD QaR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YjGq(t:S)(bs arr tx msg:word 64)(V:word 64->N->Prop):Prop:=forall hp w item,Yo t hp ->YbX t hp w item ->forall b len,YZ item b len ->w2n arr+128<=w2n b ->
(forall p k,V p k ->YV p k b len) /\
forall r,YjFc t bs tx msg r ->forall q k,YZ r q k ->YV b len q k.
 
Theorem YjGr(en t:S)hp top bs pl rows n bo arr c tx msg fence first owns dir parts records zones index(V:word 64->N->Prop):mapped en ->memaddrs t=memaddrs en ->be t=be en ->Yo en hp ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals en)(Yag false) ->YcM en hp dir parts records zones ->
(forall b len,V b len ->Ycx parts records zones b len) ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx index)) ->YaB en hp index ->Yaw V index ->
(forall b len a,YjGo en dir parts records zones index b len ->YB b len a ->memory t a=memory en a) ->
(forall b len,V b len ->w2n bo+88<=w2n b) ->
(forall b len,V b len ->owns b len) ->owns bo(Yc6 bo arr) ->
(forall b len,YjGo en dir parts records zones index b len ->owns b len) ->Y7 t bs tx msg fence first owns ->YbR t bo arr pl rows n bs c ->YjGq t bs arr tx msg V ->YjFe t bs bo arr c V tx msg.
Proof.
intros Men Dom Byte Hen Htop Grow NameD NameI Den Prot NmE ReadyE IxV Words VLow VOwn RecOwn XOwn Own Cat Cache h Hh.
assert(h=top)by(unfold Yo in Hh,Htop;rewrite Hh in Htop;now injection Htop);subst h.
pose proof Own as(h0&old&fresh&warm&H0&Al&Lim&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&Pairs) &_&Fit).
assert(h0=top)by(unfold Yo in H0,Htop;rewrite H0 in Htop;now injection Htop);subst h0.
assert(InX:forall b len,Yen en hp dir parts records zones b len \/YZ index b len ->YjGo en dir parts records zones index b len)by(intros b len I;exists hp;exact(conj Hen I)).
assert(Dt:YcM t top dir parts records zones).
{ refine(Yps en t hp top dir parts parts records zones Den Men Dom Byte Htop Grow(or_introl eq_refl)NameD _).
intros b len Pc a A;exact(Words b len a(InX b len(or_introl Pc))A). }
assert(ReadyT:YaB t top index).
{ refine(Q2a.ready_frame en t hp top index ReadyE Grow Dom Byte _).
intros b len a Sg A;exact(Words b len a(InX b len(or_intror Sg))A). }
assert(NmT:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx index)))by(rewrite NameI;exact NmE).
assert(IxSame:forall r,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx r)) ->YaB t top r ->r=index).
{ intros r N1 Ready;apply(Ya8 t top top r index);[now apply YaQ|now apply YaQ|].
rewrite NmT in N1;now injection N1. }
assert(Old:forall h xs,List.Forall2(YaR t bs)(block_rows++[YaF])xs ->
(forall r,List.In r xs ->Ybd t h r) ->xs=old).
{ intros h xs Bind Ready;refine(Yvz t h top bs _ xs old Bind Ro Ready _).
intros q Q;exact(proj1(Items q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(Row:forall r,YjFc t bs tx msg r ->List.In r((old++fresh)++warm)).
{ intros r(h&xs&ys&zs&Hh1&Bx&By&Bz&Rr&In).
assert(xs=old)by(apply(Old h xs Bx);intros q Q;apply Rr;apply in_or_app;left;apply in_or_app;now left).
assert(ys=fresh).
{ refine(Yvz t h top tx _ ys fresh By Rf _ _);intros q Q;[apply Rr|refine(proj1(Items q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(zs=warm).
{ refine(Yvz t h top msg _ zs warm Bz Rw _ _);intros q Q;[apply Rr|refine(proj1(Items q _))];apply in_or_app;now right. }
subst xs ys zs;exact In. }
assert(FromOwn:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top/\
forall r,YjFc t bs tx msg r ->forall q k,YZ r q k ->YV b len q k).
{ intros b len O;destruct(Fit b len O)as(X1&X2&X3);split;[exact X1|split;[exact X2|split;[exact X3|]]].
intros r Rr q k Sq;exact(proj2(Items r(Row r Rr))b len q k O Sq). }
assert(Back:forall ps zs b len,Yen t top dir ps(Yte t top dir)zs b len ->owns b len).
{ intros ps zs b len Pc;apply XOwn,InX;left.
refine(YvX en t hp top dir parts parts records zones Den _ b len(YG6 _ _ _ _ _ _ _ _ _ _ Dt Pc)).
intros p k Pk a A;exact(Words p k a(InX p k(or_introl Pk))A). }
pose proof Cat as(_&_&_&hw&dw&pw&rw&zw&bufw&fw&DirW&Views&AddrW&RangeW&BufW&KeyEndW&Pr1&Pr2&Pr3&Pr4).
pose proof(proj1 DirW)as Hw;assert(hw=top)by(unfold Yo in Hw,Htop;rewrite Hw in Htop;now injection Htop);subst hw.
assert(dw=dir)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 Dt))as E2;rewrite E1 in E2;now injection E2);subst dw.
split;[|split].
- split;[exact VLow|split;[|split]].
+intros h xs Bind Ready r In b k q l Vb Sg.
rewrite(Old h xs Bind(fun q Q=>YaQ t h q(Ready q Q)))in In.
exact(proj2(Items r ltac:(apply in_or_app;left;apply in_or_app;now left))b k q l(VOwn b k Vb)Sg).
+intros r N1 Ready;rewrite(IxSame r N1 Ready);exact IxV.
+destruct(YjEq t top dir pw rw zw parts records zones V DirW Dt)as(J&JV&JP).
{ intros b len In;exact(Fit b len(VOwn b len In)). }
{ exact Prot. }
exists dir,(joined_parts pw V),(Yte t top dir),(YjEo zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
*intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
*intros r N1 Ready b len Sg;exact(JP b len(proj2 Views r N1 Ready b len Sg)).
*destruct AddrW as(Q1&Q2&Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A((q&r&J0&L&U) &_);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
*exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w item Lv b len Sg Hb;exact(proj1(Cache top w item Htop Lv b len Sg Hb)).
- intros b len[R|[(-> & ->)|[(d&ps&zs&N1&Pc)|[(r&N1&Ready&Sg)|(w&item&Lv&Sg&Hb)]]]].
+exact(FromOwn b len(VOwn b len R)).
+exact(FromOwn _ _ RecOwn).
+assert(d=dir)by(rewrite(proj1(proj2 Dt))in N1;now injection N1);subst d.
exact(FromOwn b len(Back ps zs b len Pc)).
+rewrite(IxSame r N1 Ready)in Sg;exact(FromOwn b len(XOwn b len(InX b len(or_intror Sg)))).
+pose proof Lv as(_&_&_&_& (Base&_&Wide&Content)).
destruct(Yhi t top _ _ _ _ Content Base Wide b len Sg)as(X1&X2&X3).
split;[exact X1|split;[exact X2|split;[exact X3|exact(proj2(Cache top w item Htop Lv b len Sg Hb))]]].
Qed.
End Qcrj.
Module QZO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QPm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import panLang.
Import QPw.
Open Scope N_scope.
Import Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU.
Import panLang.
Import Q6w Q5x.
Import panLang.
Import QvP Qcb Q39 QcI QTf QRk QLK QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcrN Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Definition YTT(bs pl rows n bo arr tx log buf fence first env key:word 64) (V:word 64->N->Prop) (b:word 64)(len:N):=
(((YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/(b=bo/\len=Yc6 bo arr)) \/V b len) \/
(b=(env+n2w 32)%w/\len=24)) \/(b=key/\len=24).
Definition fee_kept(env fee p:word 64)(v:word_lab 64):=p=(env+n2w 32)%w/\v=Word fee.
 
Theorem YjGs input ctxt s0 k lower en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->QuA.YdN start pl ->w2n(YE bs)+52<=w2n bo ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->YilF start en site bo arr pl rows n bs c ->Y2m site ->YIe site ->FLOOKUP(globals site)(strlit "be")=Some(ValWord env) ->Yj site env 32=Word fee ->3<=rcap ->3<=scap ->YjGH site bs bo raw rdata rn rcap stable sdata sn scap rcs ->
(forall tx,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->forall b len,V b len ->w2n b+len<=w2n tx) ->exists key tx log buf dir floor msg ptr fence first,YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(YTT bs pl rows n bo arr tx log buf fence first env key V) (fee_kept env fee).
Proof.
intros V D start U P PlLow CodeBo At Enter Run Cut(Inv& ((tx&log&buf&dir&floor&fence&e&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position) &_&_)Reserve FeeLinks Be Fee RCap SCap Held Early.
set(entry:=set_locals ls(dec_clock site))in*.
destruct(Install msg first Warm)as(Tables&Cold&Storage0).
destruct(Position env Be)as(EnvEnd&EnvKey&EnvLog);specialize(EnvLog log J).
pose proof Held as(hp&H&SlotR&SlotS&FitR&FitS&Heads&Tail&VLow&VRows&Rcs).
pose proof(proj2 Inv c eq_refl)as Cat.
pose proof Cat as((Bs&PlLo&PlBs&_) & (idx&Jn) &_).
pose proof Jn as(ho&key0&log0&hdr&tab0&_&_&Jl&Jcap&_&_&_&BoArr&_).
pose proof(Yhrw site bs tx msg fence first _(YE bs)bo arr ltac:(lia)ltac:(lia)Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L _]];auto).
assert(Fields:Yhru site bo arr pl rows n bs c msg ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yhrv input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)msg ptr tx log buf dir floor fence first D U P At Enter Run Cut Inv Fields)as Layout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yerv entry bo arr pl rows n bs c msg ptr tx log buf dir floor fence first(YeaU _ _ _ _ _ _ _ site entry(path_mapped _ _ _ _ M At)eq_refl Inv)Layout)as(Names&Bounds).
destruct Reserve as(bs0&tx0&msg0&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell& (KeyAl&X&RunX&KeyX)).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BsTx&TxFence&FenceMsg&MsgFirst&FirstTop&_&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
specialize(Early tx Ts).
pose proof Bounds as(G1&G2&G3&G4&G5).
assert(SpPl:w2n YG<=w2n pl)by exact(proj1 PlLow).
destruct(FeeLinks bs tx log Bs Ts J ltac:(lia)ltac:(lia))as(Links&_).
pose proof(proj1(Links bs tx Bs Ts))as After.
assert(VSize:forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len In;pose proof(VLow b len In);pose proof(Early b len In).
split;[lia|split;[|assumption]].
destruct In as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
 
pose proof(YjGG site bs tx msg fence first _ V Tables Warm After VRows VSize)as T1.
assert(EnvOff:w2n(env+n2w 32)%w+24<=w2n arr+128)by lia.
pose proof(YjGE site bs tx msg fence first _(YE bs) (Yc6(YE bs)arr) (env+n2w 32)%w 24 T1
ltac:(left;right;split;reflexivity)ltac:(lia)ltac:(unfold Yc6;lia)ltac:(lia))as T2.
pose proof(YjGF site bs tx msg fence first f0 ft0 _ X key 24 T2 RunX KeyX)as T3.
pose proof(YjGE site bs tx msg fence first _(YE bs) (Yc6(YE bs)arr)bo(Yc6 bo arr)T3
ltac:(left;left;left;right;split;reflexivity)ltac:(lia)ltac:(unfold Yc6;lia)ltac:(unfold Yc6;lia))as T4.
set(owns:=YTT bs pl rows n bo arr tx log buf fence first env key V).
assert(Full:YaT site bs tx msg fence first owns).
{ refine(YjGD site bs tx msg fence first _ owns T4 _).
intros b len[[[[O|O]|O]|O]|O].
- left;left;left;left;left;exact O.
- right;exact O.
- left;left;left;right;exact O.
- left;left;right;exact O.
- left;right;exact O. }
destruct(YAW entry ret(ValWord packet) (YP _ _(proj1 M)_ _ At)Run)as(out&Eout&Hout&_);injection Eout as<-.
change(Yo site packet)in Hout.
assert(hp=packet)by(unfold Yo in Hout,H;rewrite Hout in H;injection H as E;exact(eq_sym E));subst hp.
assert(ht=packet)by(unfold Yo in Hout,Hht;rewrite Hout in Hht;injection Hht as E;exact(eq_sym E));subst ht.
pose proof Layout as(_&_&_&_&Geo&_).
destruct Geo as[GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
assert(Raw:V raw 24)by(left;auto).
assert(Sta:V stable 24)by(right;right;left;auto).
exists key,tx,log,buf,dir,floor,msg,ptr,fence,first.
split;[exact Layout|].
split;[exact(conj Sender(conj SendCell(conj KeyAl(or_intror(conj eq_refl eq_refl)))))|].
split.
{ split;[intros b len O;do 4 left;exact O|].
split;[left;left;left;right;split;reflexivity|].
split;[intros b len In;split;[left;left;right;exact In|exact(VLow b len In)]|].
split;[pose proof(Early raw 24 Raw);lia|split;[pose proof(Early stable 24 Sta);lia|]].
intros p v(-> &_);lia. }
split.
{ split;[exact Full|split;[exact Cold|split;[exact Storage0|split;[exact Seed|split;[exact Warm|split;[exact SenderRegion|split;[exact Empty|split;[exact Dest|exact Safe]]]]]]]]. }
split;[exact(conj Links(conj Inv(conj Names B)))|].
split.
{ split;[exact SlotR|split;[exact SlotS|split;[exact Rcs|split;[exact FitR|split;[exact FitS|split;[exact Heads|split;[exact Tail|]]]]]]].
intros p v(-> & ->);exact Fee. }
split;[lia|split;[exact Bounds|split;[lia|split;[exact GOrder|split;[exact GBase|split;[exact GAlign|split;[exact GHigh|split;[exact PlLow|split;[lia|]]]]]]]]].
intros p v(-> &_);exists(env+n2w 32)%w,24;split;[left;right;split;reflexivity|split;[unfold YB;lia|split;[exact EnvLog|exact EnvKey]]].
Qed.
End QZO.
Module Qcrk.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.
Import panSem.
Import panProps.
Import list.
Import Qc6 QaB QbWe Qgo QY Qag Qbz Qav QGe QbWl Qaj QaM QbXG QQ Qai Qaf QJ QoO Qcdt Qqt QQP QR0 Qaa QN QG Qam Q4F QJi Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QAV QST Qdh Qjs QdW QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qaq Qak QY Qca QOp QS0.
Import Q0U QcV QL6 QiB QwI Qkj QA0.
Import Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QYW QWj QQS QtX Qf7 QRb QsU QVg.
Import QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag.
Import Q2S.
Import Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
Import QaA QZk Qb6 QXe Qar QFQ QFt QaD QQ2 QeI QME Q3q Q30 QXp Qwq QiI Qi5 Q0V QaI QTW QmR QaW Qcp Qah Q4V Q4q QMM QKZ QbI QaB QgK QbS Qvd Q5c QM7 Qfc Qbm Qbo QxJ Q1O QSa QZl Qmj Qd6 Qc5 QOQ Qgl QnS QaR Qqq QK9 QM6 Q5d Q4O QiA QQP Q5e Q3R Qa4 Q4W Q5f ReceiptHistoryRelocationStep Q3a ReceiptHistoryCoveredDestroy Qa6 QTX QEG QWp Qjh Qbh Qxn QHS Qa7 QwJ QkL Qdz QbF QaJ Qcr QaV Q3P QXE QYv Q2H QkN Q3Y QcN Qic QhQ QdX Qcu Qhe Qfo Qb3 QdB Qgf QCY Q2T QiL QZJ QCI QgJ QSL QdI QYS Q4p Qwh Q4A Q38 QYI Q2b Q4G Q4B Q4H QUD Q5G Qzs Qv1 QzA Q0Z QR0 QpD.
Import alignment.
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A Q7t Qcm Qb2 Qfx Q44 QMu QMt Qqt QPm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
Import alist.
Import Qd9 Qay Qda Qdp Qex Qne Qof QNx QRv QMy QoO.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU QXD QcEO Q8J Qag QeH Qa7 QN3 Qb2N QcEG QbWt QdX QhQ Qob Qb7 QSq QU Qav Qaj Qbj QcA QaM Qdp Qq9 Qmr QvV QD3 Qon QY Qad QeC Qac QGR QTk QGG QiB QP8 QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QbN QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca QaB Qda Qai QcEa QcEZ Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT Qcb QcFQ QgF Qlo QYj QPO QRc Qcj QcFW QcFi.
Import QcrO QcFz.
Import QcrN Qu3 QcrQ QCN QGm QZO QcrP Q4F QHh Qzw QtE QcJN QAV QB0 QR0 QQP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjGt start low high:low<=high ->YD(F:=HostMemory.HostMemory)QG.entry_call start low ->YC QG.entry_call start low ->YD QG.entry_call start high/\YC QG.entry_call start high.
Proof.
intros Le U P;split.
- unfold YD in*;intros;eapply U;eauto;lia.
- unfold YC in*;intros;eapply P;eauto;lia.
Qed.
 
Theorem YjGu input ctxt s0 k lower en q u key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->reached Yai en q u ->YilD start lower ->YilE en u ->
(forall env,FLOOKUP(globals u)(strlit "be")=Some(ValWord env) ->Yj u env 32=Word key) ->forall bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->w2n key+27<=w2n bs+80.
Proof.
intros D start U Pv En Cut Reach(KW&Ret)Keep Eval bs Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(Yey9 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(initial&Init&ToEn&_&Words).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQo input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdJ _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YXx start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXN input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&_).
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros here t R;rewrite(proj2(Yal _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yny YkM=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros here t R;rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yny YkM=true)R));exact BoB. }
destruct(YgPd input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&Rst&Raw&_&_&EnvName&RawKey&_).
pose proof(Yn _ _ _ _ _ _ ToInit ToEn)as ToEntry.
pose proof(Yn _ _ _ _ _ _ ToB ToEntry)as Exec.
pose proof(Yn _ _ _ _ _ _ ToEntry Reach)as FromFirst.
rewrite Be in EnvName;injection EnvName as<-.
pose proof(KeepBe _ _ FromFirst)as Name.
pose proof(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _)))as Kloop.
pose proof(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room)as Kentry.
pose proof(Eval be Name)as Cell.
rewrite(Keep be(KeepBe _ _ ToEntry))in Cell.
unfold Yj in Cell;rewrite Kentry,Kloop,Mfirst,RawKey in Cell;injection Cell as<-.
pose proof(Yil8 input ctxt s0 k before st raw q u bs D Rbefore Rst Raw(Yn _ _ _ _ _ _ Exec Reach)Bs)as End;lia.
Qed.
 
Theorem YjGv input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->YilD start(clock en) ->exists env fee,memory en(env+n2w 32)%w=Word fee/\
(forall q t,reached Yai en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord env)) /\
forall q u bs,reached Yai en q u ->YilE en u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->forall owns,credited bs owns fee.
Proof.
intros D start U P At Time Hist.
destruct(YjGt start lower(clock en)Time U P)as(U' &P').
destruct(Yhs3 input ctxt s0 k(clock en)en D U' P' (proj2 Hist) (proj1 Hist)At(N.le_refl _))as(env&bo&fee&Cell&Low&_&_&Names).
exists env,fee;split;[exact Cell|split;[intros q t R;exact(proj1(Names q t R))|]].
intros q u bs R Keep Bs owns;left.
split;[change(2701132496<=w2n fee)in Low;lia|].
refine(YjGu input ctxt s0 k(clock en)en q u fee D U' P' At(N.le_refl _)R Hist Keep _ bs Bs).
intros env' Name;pose proof(proj1(Names q u R))as N;rewrite Name in N;injection N as ->.
rewrite(Keep env(proj1(Names Yai en(reached_root _ _))));exact Cell.
Qed.
 
Theorem YjGw input ctxt s0 k lower b en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:let V:=YiH raw rdata rcap stable sdata scap in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->QuA.YdN start pl ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n c+8<=w2n bs ->mapped b ->YnC start b bo arr ->Yj b bo 32=Word rcs ->w2n rcs<=w2n raw ->w2n arr<=w2n stable ->reached QG.entry_call start Yai en ->Yga b bo arr pl rows n bs c en ->3<=rcap ->3<=scap ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->reached Yai en YcP site ->
(exists e,Y4S start site e(lower+1)) ->Y2m site ->YilF start en site bo arr pl rows n bs c ->YIe site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->FLOOKUP(globals site)(strlit "be")=Some(ValWord env) ->Yj site env 32=Word fee ->exists key tx log buf dir floor msg ptr fence first,YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(YTT bs pl rows n bo arr tx log buf fence first env key V) (fee_kept env fee).
Proof.
intros V D start U P LowPl CodeBo Bo Low Mb Seed Rcs RawLo StLo At(_&Inv&Word24&RowsEn)RCap SCap Ready Hit(e&Route)Reserve Fee FeeLinks Enter Body Tr Be FeeCell.
pose proof LowPl as(Sponge&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
pose proof Inv as((oh&sk&block&ref&_&_&_&BoArr&_) &Cats).
pose proof(proj1(Cats c eq_refl))as Front.
assert(PlBs:w2n pl<=w2n bs)by(destruct Front as(_&_&PB&_);lia).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yai pre YcP site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjGY start en pre site M At PreAt Hit PreSite)as<-.
pose proof Ready as(_&hp&Lim&Vat&_).
pose proof Vat as(Hp&_).
assert(Room:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n hp).
{ intros b0 len O;pose proof(YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 len Vat O).
destruct Vat as(_&_&_&_&_&_&_&_& (VLow&_) &_);pose proof(VLow b0 len O).
split;[lia|split;[|assumption]].
destruct O as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
destruct(YjGT input ctxt s0 k b en mid e lower bs pl rows n bo arr c raw rdata rn rcap stable sdata sn scap rcs
D U P At Fresh ToE ltac:(lia)Mb Seed Rcs RawLo Low ltac:(lia)Bo ltac:(lia)StLo ltac:(lia)CodeBo Inv Word24 RowsEn(ex_intro _ hp(conj Hp Room)) (YjGI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready))as(tx&log&buf&_&TsE&Early&Layout&HeldE).
pose proof(YjGN start site e(lower+1)bs pl rows n bo arr tx log buf raw rdata rn rcap stable sdata sn scap rcs
Route ltac:(lia)Bo Layout HeldE)as HeldS.
refine(YjGs input ctxt s0 k lower en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
D U P LowPl CodeBo Site Enter Body Tr Fee Reserve FeeLinks Be FeeCell RCap SCap HeldS _).
intros ts Ts b0 len O.
destruct Frame as(_&_&_&_&Keys).
rewrite(Keys(strlit "ts")(or_introl eq_refl)),TsE in Ts;injection Ts as<-;exact(Early b0 len O).
Qed.
 
End Qcrk.
