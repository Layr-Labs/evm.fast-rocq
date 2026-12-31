From Candidate Require Import ProofBatch0088 ProofBatch0039 ProofBatch0077 ProofBatch0130 ProofBatch0087 ProofBatch0046 ProofBatch0040 ProofBatch0136 ProofBatch0142 ProofBatch0054 ProofBatch0047 ProofBatch0056 ProofBatch0041 ProofBatch0034 ProofBatch0002 ProofBatch0065 ProofBatch0036 ProofBatch0055 ProofBatch0026 ProofBatch0013 ProofBatch0023 ProofBatch0025 ProofBatch0074 ProofBatch0007 ProofBatch0035 ProofBatch0128 ProofBatch0067 ProofBatch0076 ProofBatch0006 ProofBatch0000 ProofBatch0021 ProofBatch0001 ProofBatch0028 ProofBatch0024 ProofBatch0070 ProofBatch0080 ProofBatch0057 ProofBatch0011 ProofBatch0014 ProofBatch0126 ProofBatch0125 ProofBatch0141 ProofBatch0134 ProofBatch0068 ProofBatch0012 ProofBatch0085 ProofBatch0132 ProofBatch0090 ProofBatch0089 ProofBatch0091 ProofBatch0081 ProofBatch0119 ProofBatch0139 ProofBatch0051 ProofBatch0003 ProofBatch0143 ProofBatch0029 ProofBatch0061 ProofBatch0078 ProofBatch0052 ProofBatch0148 ProofBatch0149 ProofBatch0118 ProofBatch0049 ProofBatch0095 ProofBatch0104 ProofBatch0102 ProofBatch0120 ProofBatch0062 ProofBatch0075 ProofBatch0069 ProofBatch0097 ProofBatch0140 ProofBatch0032 ProofBatch0060 ProofBatch0059 ProofBatch0138 ProofBatch0004 ProofBatch0038 ProofBatch0045 ProofBatch0053 ProofBatch0018 ProofBatch0020 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0135 ProofBatch0037 ProofBatch0073 ProofBatch0106 ProofBatch0145 ProofBatch0010 ProofBatch0044 ProofBatch0022 ProofBatch0111 ProofBatch0082 ProofBatch0063 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0096 ProofBatch0092 ProofBatch0131 ProofBatch0129 ProofBatch0103 ProofBatch0072 ProofBatch0105 ProofBatch0112 ProofBatch0144 ProofBatch0146 ProofBatch0147 ProofBatch0150 ProofBatch0151 ProofBatch0160 ProofBatch0176 ProofBatch0079 ProofBatch0133 ProofBatch0043 ProofBatch0113 ProofBatch0071 ProofBatch0042 ProofBatch0050 ProofBatch0005 ProofBatch0152 ProofBatch0158 ProofBatch0156 ProofBatch0154 ProofBatch0017 ProofBatch0155 ProofBatch0031 ProofBatch0123 ProofBatch0116 ProofBatch0009 ProofBatch0153 ProofBatch0083 ProofBatch0066 ProofBatch0058 ProofBatch0030 ProofBatch0064 ProofBatch0019 ProofBatch0015 ProofBatch0157 ProofBatch0163 ProofBatch0166 ProofBatch0165 ProofBatch0161 ProofBatch0164 ProofBatch0008 ProofBatch0084 ProofBatch0099 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0159 ProofBatch0162 ProofBatch0167 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0117 ProofBatch0171 ProofBatch0172 ProofBatch0127 ProofBatch0124 ProofBatch0175 ProofBatch0173 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib Require Lia Logic.FunctionalExtensionality List Relations ZArith FunctionalExtensionality.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module Qdzh.
Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat Qay.
Import QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt QcU QV8.
Import Base Classical.
Import words.
Import alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaI Qfx Qyl Qai QJ Qab QOH QcF QjA Qfp QaQ QN QG Qae Qbs Qux Qi6 Q4x QR7 QzE QaE Qdi Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Import Qar QcC Qa4 Qrq Qfg QkH Qh6 Qau QaL QaT Qbt.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd7E Qd80 Qd7A QcxB QpU QcH2.
Import QjQ Qd6C.
Import Qcqy Qcqw Q8e Qcr0 Q9S Q6W Qcrc Qcrb QcC QvO Qcra Q6d Qd8y.
Import Q6d Qcso Qd8z Qd81.
Import Qd90 Qd92.
  Import Qd93 QpU Qdi QaQ QR1 QEe.
  Lemma YlrR {F}(s:state 64 F)bs tx msg fence first(owns E:word 64->N->Prop):YaV s bs tx msg fence first owns ->YZ s bs tx msg fence first E ->YaV s bs tx msg fence first(fun b n=>owns b n \/E b n).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds) (hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit).
assert(Rq:forall q,List.In q((old2++fresh2)++warm2) ->Ybj s hq q)by(intros q Iq;exact(YaQ _ _ _(proj1(proj1 G2 q Iq)))).
assert(Eo:old2=old).
{ apply(YhR s hq hp bs _ _ _ Bl2 BlT);intros q Iq;[apply Rq|apply(proj1 GT)];repeat(apply in_or_app;first[left;exact Iq|left]). }
assert(Ef:fresh2=fresh).
{ apply(YhR s hq hp tx _ _ _ Tr2 TrT);intros q Iq;[apply Rq|apply(proj1 GT)];apply in_or_app;left;apply in_or_app;right;exact Iq. }
assert(Ew:warm2=warm).
{ apply(YhR s hq hp msg _ _ _ Wa2 WaT);intros q Iq;[apply Rq|apply(proj1 GT)];apply in_or_app;right;exact Iq. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[Ow|Z]J;[exact(Ap b len c k Ow J)|exact(proj2(proj1 GT r I)b len c k Z J)].
- intros b len[Ow|Z];[exact(Bounds b len Ow)|].
unfold Yn in H,P;rewrite H in P;injection P as<-;exact(Fit b len Z).
Qed.
Lemma YlrS start site els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first owns held(E:word 64->N->Prop):YJh start site els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first owns held ->YZ site bs tx msg fence first E ->YJh start site els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first(fun b len=>owns b len \/E b len)held.
Proof.
intros(Layout& (S1&S2&S3&S4) & (O1&O2&O3&O4) & (Tabs&Rest) &Links&Vecs&Order)Apart.
split;[exact Layout|split;[exact(conj S1(conj S2(conj S3(or_introl S4))))|split;[|split;[|split;[exact Links|split;[exact Vecs|]]]]]].
- split;[intros b len I;left;exact(O1 b len I)|split;[left;exact O2|split;[|exact O4]]].
intros b len I;destruct(O3 b len I)as(Q1&Q2);exact(conj(or_introl Q1)Q2).
- split;[|exact Rest];refine(YlrR _ _ _ _ _ _ _ _ Tabs _).
exact(QbbH.YTu site(set_locals els(dec_clock site))_ _ _ _ _ _ eq_refl Apart).
- unfold YjKA in*;repeat match goal with H:_/\_|-_=>destruct H end;repeat(split;[assumption|]).
intros p v Hv;match goal with K:forall p v,held p v ->_|-_=>destruct(K p v Hv)as(b&len&Q1&Q2)end.
exists b,len;exact(conj(or_introl Q1)Q2).
Qed.
Arguments YlrS {start site els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first owns held} E _ _.
  Theorem YlrT input ctxt s0 k lower(sc ret:S)els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first owns held(E:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1+1) ->Yfx start(lower+1+1) ->Yg8 start(lower+1+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->evaluate(Ybe,set_locals els(dec_clock sc))=(Some(panSem.Return(ValWord packet)),ret) ->lower+1<=clock ret ->QEe.YJh start sc els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first owns held ->YkX start bo pl bs c ->YIf start sc(lower+1+1)bs ->YHc sc ->YZ sc bs tx msg fence first E -> (forall b len,E b len ->w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b/\w2n b+len<=w2n tx) -> (forall w i,Yaz sc w i ->forall b len,E b len ->forall q p,YV i q p ->YU b len q p) ->YZ ret bs tx msg fence first E/\forall b len a,E b len ->YA b len a ->memory ret a=memory sc a.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter Run Time Facts Places Packet FeeLinks Apart Room Clear.
destruct(Yjos input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first(fun b len=>owns b len \/E b len)held E D U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rc Enter Run Time(YlrS E Facts Apart)Places Packet FeeLinks)as(_& (stop&_&_&Own&_) &Words).
- intros b len I;destruct(Room b len I)as(R1&R2&R3);exact(conj(or_intror I)(conj R1(conj R2 R3))).
- exact Clear.
- split;[|exact Words].
refine(QjQ.YdZ _ _ _ _ _ _ _ _ _ Own).
intros b len I;left;right;exact I.
Qed.
End Qdzh.
Module Qdzi.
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
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp Qcb QqC Qa7 Qw9 QiG QzE Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QaJ QZz Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu Qbt Qak QbBM QahO ProtectedGlobal Qcrw Qcv Qcy QcC QcQ QZ QT Qah QQ QbO Qac Qai QJ QY QN Qar QG Qae Qa4 QcmM QcmK QaT Qay QaE Qat Qau Qha QnN QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qku Qcrc QjQ QaQ Q6e Qcrd Q6d Qd0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq4 QOJ Q8T Qdi QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qcsv Qd8w Qd8z Qd93 Qd0g.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT QU Qcb QqC QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa7 Qar QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm Qay QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq QZz Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY Q8T.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE Q9y QEe QVT Q7T Qrv Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qun QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBM QdBb QdT2 QdT1 Qd94 QdBc QdBA QdzP QdzQ QdzV QdzX QdzW QxR QcC Qau Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT QU Qcb QqC QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qau Qa7 Qar QZ QaP QaN QY QJ Qab Qa4 QQ Qac Qak Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q Qh6 Qtm Qay QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq QZz Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QOJ QSE Qcsn Qcsh Que QFD QzS QbV QaJ QY Q8T.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE Q9y QEe QVT Q7T Qrv Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qun QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd94.
Local Opaque evaluate Yi guestAst.
Import QcsZ Qd88 Qcsd QvH Qdzg Qdzh.
Lemma YlrU {F}{s:state 64 F}{bs tx msg fence first O}:YaV s bs tx msg fence first O ->YZ s bs tx msg fence first O.
Proof.
intros(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa& (G1&G2) &ND&Fit).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact G2]|split;[exact ND|exact Fit]].
intros r I;destruct(G1 r I)as(R&Ap);exact(conj(YaQ _ _ _ R)Ap).
Qed.
  Theorem YlrV(E:word 64->N->Prop)input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->forall b en bo arr pl rows n bs c raw stb rcs sc els ret packet tx0,YkX start bo pl bs c ->reached QG.entry_call start YaO b ->YbR b bo arr pl rows n bs c ->Yj b bo 40=Word raw ->Yj b bo 72=Word stb ->Yj b bo 32=Word rcs ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs c ->reached Yag en YcO sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybe els One ->evaluate(Ybe,set_locals els(dec_clock sc))=(Some(panSem.Return(ValWord packet)),ret) ->lower+13<=clock ret ->Yn en tx0 ->YD3 en tx0 bs bo arr c E ->YQ8 en tx0 arr E -> (forall b len,E b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx0) ->exists msg fence first,Ya(set_locals els(dec_clock sc))(strlit "msg")msg/\ YZ ret bs tx0 msg fence first E/\ (forall b len a,E b len ->YA b len a ->memory ret a=memory en a) /\ (forall w q,Yaz ret w q ->forall b len,E b len ->forall p i,YV q p i ->YU b len p i).
Proof.
intros D start(Transfers&Bank)U P Vectors Clears b en bo arr pl rows n bs c raw stb rcs sc els ret packet tx0 Places Rb Cat Praw Pstb Rcs At State Hit Enter Body Tfin Pt Region Clear Fit.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(Yay _ _ _ _ Rc)as Tst.
pose proof(Yay _ _ _ _ Hit)as Ten.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(Seeds1:YbO start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
destruct(QzS.YUj input ctxt s0 k(lower+1)b en bo arr pl rows n bs c D U1 P1 Seeds1 Rest(Y5x start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)Places Rb Cat At State sc Hit ltac:(lia))as((e&Indexed) &Pack&Reserve&Fee&FeeLinks).
pose proof(Yjoy _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Yjoy _ _ _(lower+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed1.
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
destruct(Pack(proj1 Ready))as(Cache&Admit).
assert(Admit2:YIf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(Yjox _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&Sponge&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
destruct(YMh input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
destruct(YjIM start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw1&stb1&Praw1&Pstb1&RawEnd&ArrStb).
assert(raw1=raw)by(unfold Yj in Praw,Praw1;rewrite Praw in Praw1;now injection Praw1);subst raw1.
assert(stb1=stb)by(unfold Yj in Pstb,Pstb1;rewrite Pstb in Pstb1;now injection Pstb1);subst stb1.
destruct(Q8T.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(Yx7 input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &CodeBo&_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
pose proof CatEn as(_&_&_&cw1&cw2&cw3&cw4&cw5&cw6&cw7&_&_&_&_&_&KeyEnd&_).
destruct(YjLN input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof Seed as(pub&count&txs&rcs0&Pub&Count&Fields&S1&S2&S3).
pose proof(RawEnd pub count Pub Count)as RawLo.
assert(BoArr:w2n bo+88<=w2n arr).
{ pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&BA&_) &_);lia. }
assert(RcsArr:w2n rcs<=w2n arr).
{ assert(rcs0=rcs).
{ destruct Fields as(_&_&_&Fd);destruct(Fd 32 rcs0 ltac:(cbn;tauto))as(_&_&F);unfold Yj in F,Rcs;rewrite Rcs in F;now injection F. }
subst rcs0;lia. }
destruct(YjLO input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_&_&Order).
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
pose proof Order as(MsgP& (BsLog&LogBo&_&ArrTx&_) &_).
pose proof Tabs as(_&_&_&_&_&_&_&_&_&_&_&_&BsG&TsG&_).
change(FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs))in BsG;change(FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))in TsG.
  pose proof(proj1 Indexed2)as Route9;pose proof Route9 as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&_&Frame9&_).
assert(PreSite:reached Yag pre YcO sc).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjL1 start en pre sc M At PreAt Hit PreSite)as<-.
destruct Guard as(_&Inv9&Word24&RowsEn).
pose proof LowPl as(SpongePl&_).
assert(Room:forall b0 len,E b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n tx0)by(intros b0 len I;destruct(Fit b0 len I)as(F1&F2&F3);lia).
assert(BoE:forall b0 len,E b0 len ->w2n bo+88<=w2n b0)by(intros b0 len I;destruct(Fit b0 len I)as(F1&_);lia).
assert(LowE:forall b0 len,E b0 len ->w2n bo+88<=w2n b0/\w2n rcs<=w2n b0)by(intros b0 len I;destruct(Fit b0 len I)as(F1&_);lia).
destruct(regions_at_environment input ctxt s0 k b en mid e(lower+1)bs pl rows n bo arr c rcs E D U P At Fresh ToE ltac:(lia)Mb Seed Rcs CBs ltac:(lia)BsBo ltac:(lia)KeyEnd CodeBo Inv9 Word24 RowsEn(ex_intro _ tx0(conj Pt Room))LowE(proj1(proj2 Region)))as(tx1&log1&buf1&he&Pt1&TsE&EarlyE&LayE&He&FitE&SameE).
assert(tx1=tx0)by(unfold Yn in Pt,Pt1;rewrite Pt in Pt1;now injection Pt1);subst tx1.
assert(tx=tx0).
{ destruct Frame9 as(_&_&_&_&Keys);pose proof(Keys(strlit "ts")(or_introl eq_refl))as Q;rewrite TsG,TsE in Q;now injection Q. }
subst tx.
destruct(regions_to_message start sc e en(lower+1+1)bs pl rows n bo arr tx0 log1 buf1 E he Route9 ltac:(lia)BsBo BoE LayE He FitE SameE)as(RowsS&WordsS).
pose proof(proj1(proj1(FeeLinks bs tx0 log BsG TsG Jl ltac:(lia)ltac:(lia))bs tx0 BsG TsG))as After.
assert(OwnS:YZ sc bs tx0 msg fence first E).
{ pose proof(YjKj sc bs tx0 msg fence first _ E(Tabs:YaV sc bs tx0 msg fence first _)Warm After RowsS Room)as Own.
refine(QjQ.YdZ _ _ _ _ _ _ _ _ _(YlrU Own)).
intros b0 len I;right;exact I. }
  assert(CacheS:forall w q,Yaz sc w q ->forall b0 len,E b0 len ->forall p i,YV q p i ->YU b0 len p i).
{ intros w q(h2&Hh2&_&_&_&Wq)b0 len I p i Sg.
destruct(YjmR input ctxt s0 k(lower+1)en sc e bs pl rows n bo arr c D U P Indexed1 At Hit CatEn Linked(proj1 Ready)h2 w q Hh2 Wq)as(h0&H0&Wen).
pose proof(Yde en tx0 h0 Pt H0)as Eh;subst h0.
pose proof(proj1 Ready)as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(hp=tx0)by(unfold Yn in Hpc,Pt;rewrite Hpc in Pt;now injection Pt);subst hp.
assert(Q:q=item0).
{ destruct Wen as(N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yq q=Yq item0)by(rewrite A1 in A2;now injection A2).
exact(Ya8 en tx0 tx0 q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr). }
destruct(Split p i ltac:(rewrite<-Q;exact Sg))as[B|(B&_)].
- destruct(Fit b0 len I)as(F1&_);unfold YU;lia.
- exact(Clear w q Wen p i Sg B b0 len I). }
assert(Jb:w2n(YD bs)+64<=w2n arr+128)by lia.
assert(KeepE:forall b0 len,E b0 len ->w2n log+YP<=w2n b0/\w2n(YD bs)+64<=w2n b0/\w2n b0+len<=w2n tx0)by(intros b0 len I;destruct(Fit b0 len I)as(F1&_&F3);lia).
assert(ClearE:forall b0 len,E b0 len ->88<=w2n b0/\16<=len/\w2n b0+len<=w2n tx0+72)by(intros b0 len I;destruct(Room b0 len I)as(F1&F2&F3);lia).
destruct(YlrT input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx0 log buf dir floor msg ptr fence first _ _ E D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Facts Places Admit2 FeeLinks OwnS KeepE CacheS)as(OwnR&WordsR).
exists msg,fence,first;split;[exact Msg|split;[exact OwnR|split]].
- intros b0 len a I A;rewrite(WordsR b0 len a I A);exact(WordsS b0 len a I A).
- destruct(Clears bo arr pl rows n bs c en sc els ret packet tx0 msg E Places State At Hit Enter Body ltac:(lia)TsG Msg ClearE CacheS)as(fence2&first2&_&AfterC).
intros w q L;exact(proj2(AfterC w q L)).
Qed.
End Qdzi.
Module Qdzj.
Import QaQ Qae Qau QPr Qcso Q6d Qcs7 QdS QaT Qvp Qcs3 Qcs6 Qkg Qa4 QX8 QTP Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOk QaW Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import QcC Qat QfA QT QJv Qai QJ Qab Qqx QeG QrH QQy QA8 QGZ QRy QBi QN Qau QG Qay QAj Qvp QbT Qae QdS QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QeY QXf QaT QYk QUE QPq Qtm Qh6 QrH Qaf QY QaQ QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qdm Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d Qcs3 Qcs6.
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
Import QcC QT Qcb Quo Qma QqC QQ Qai Qaf QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QaW QY QJ Qab Qa4 QbT Qkg QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QaN QQ QbO Qac QJ Qa4 QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm Qay QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QaN Qb2 Qcb Qpl QcU Qak Qa4 QJ Qab Qkg QbT QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Q81 Qd2b QHI Qd2c QFD QET QPr QX8 Qd2d.
Local Opaque evaluate Yi guestAst.
  Lemma YlrW {F}{t:state 64 F}{bs tx msg fence first X Y}:YZ t bs tx msg fence first X ->YZ t bs tx msg fence first Y ->YZ t bs tx msg fence first(fun b len=>X b len \/Y b len).
Proof.
intros A B;refine(YdZ t bs tx msg fence first _ _ _(YH8 t bs tx msg fence first X X Y(YdZ t bs tx msg fence first _ _ _ A)B)).
- intros b len[I|I];[left;exact I|right;right;exact I].
- intros b len[I|I];exact I.
Qed.
Theorem YlrX input ctxt s0 k lower(en caller cut u:S)bo arr pl rows n bs cell first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->YkX start bo pl bs cell ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->reached QG.entry_call start Yag en ->count_state start en bo arr pl rows n bs cell ->YNK en bo bs arr ->reached Yag en Yd0 caller ->reached Yd0 caller Yba u ->w2n bs+80<=w2n bo ->w2n(YD bs)+52<=w2n bo ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->YjLE start en caller u bs pl rows n bo arr -> (forall tx outer src,YjHi caller tx outer src) /\ (forall tx log buf msg fence first(packet:word 64),payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->directory_push_header caller tx/\ (forall hp outer src,Yn caller hp ->YhW caller tx hp outer src ->directory_store_clear caller tx outer) /\ Yb6 caller tx/\ Ykj u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ybw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz u w q ->Yaz caller w q) /\ YjFv(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros D start U P Seeds Places Rb Cat Root State Sel Visit Reach Order KeyBound Run Tcut Frame Scan.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
pose proof Places as Placed.
pose proof(evaluate_clock _ _ _ _ Run)as Bcut.
pose proof(Yay _ _ _ _ Visit)as Bv.
destruct(Yx7 input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(_&_&Sk).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(YjLF input ctxt s0 k lower en caller cut u bs pl rows n bo arr D M(Yab _ _ _ D)Root Visit Reach U P Run ltac:(lia)Frame Scan)as Paid.
pose proof(YjIA input ctxt s0 k lower caller cut D M(Yab _ _ _ D)Cont U P Run ltac:(lia)en bs pl rows n bo arr cell u Root State Sel Paid)as Steps.
assert(Exits:YjGg start caller lower bs pl rows n bo arr).
{ intros body K x y ret R E T. pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjGq input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E T(YjGt start en caller x body bo arr pl rows n bs cell C Placed State Sk Visit R(Steps body K x R))).
intros ->;exact(YjIJ start caller x(proj1 M)Cont R). }
assert(Leaves:forall tx outer src,YjHi caller tx outer src).
{ intros tx0 outer src body K x y ret R E.
pose proof(YaP _ _ _ _ R)as Cost;rewrite Run,E in Cost;cbn[snd]in Cost.
pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjHY input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E ltac:(lia) (YjGt start en caller x body bo arr pl rows n bs cell C Placed State Sk Visit R(Steps body K x R))tx0 outer src).
intros ->;exact(YjIJ start caller x(proj1 M)Cont R). }
split;[exact Leaves|].
exact(YjHM input ctxt s0 k lower caller cut D M(Yab _ _ _ D)Cont U P Run ltac:(lia)u Frame bs pl rows n bo arr).
Qed.
End Qdzj.
Module Qdzk.
Import QaQ Qae Qau QPr Qcso QcqZ Q6d Qcs7 QdS QaT Qvp Qcm Qan Qcs3 Qcs6 Qkg Qba Qa4 QX8 Qcmt Qciu Qcms Qcmu Qns Qmi Qbj Qak QDb QTu Q9G QQ QOy QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import QaC QcC Qew Qat QfA QT QbS Qan Qno Qai QJ Qab Qqx QeG QrH QQy QA8 QRy Qu0 QBi QN Qau QG Qay QAj Qvp QbT Qae QdS QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QUE QPq Qtm QrH QY QaQ QI2 QS1 Q4U QDb Qtf Qsf Q1U Qdm Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QI2 QFD Qcso.
  Import Qd2b Qd9C QdzZ.
  Theorem YlrY packet msg fence first E input ctxt s0 k lower(sys caller u:S)bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yag sys ->count_state start sys bo arr pl rows n bs cell ->reached Yag sys Yd0 caller ->reached Yag sys Yba u ->w2n bs+80<=w2n bo ->w2n(YD bs)+52<=w2n bo ->reached Yd0 caller Yba u ->w2n YG<=w2n bs ->Yb5 caller Yc2 Yc1 YG ->mapped caller ->forall cut,evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u -> (forall tx outer src,YjHi caller tx outer src) -> (forall tx log buf msg fence first(packet:word 64),payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->directory_push_header caller tx/\ (forall hp outer src,Yn caller hp ->YhW caller tx hp outer src ->directory_store_clear caller tx outer) /\ Yb6 caller tx/\ Ykj u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ybw u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz u w q ->Yaz caller w q) /\ YjFv(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first) -> (forall buf Inner private tx log cell dir floor stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->Yn sys tx ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first private Inner ->YbD u msg ->w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->YZ caller bs tx msg fence first(YyZ sys bs tx arr owns) ->YpC(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first ->YVm caller u tx ->(forall h top,Yn caller h ->Yn u top ->w2n h<=w2n top) -> (forall w q,Yaz u w q ->Yaz caller w q) ->YjFv(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first ->E u u u buf tx log cell dir floor packet stop msg fence first) ->YlrE packet msg fence first start sys caller u bs pl rows n bo arr ->YjiN E sys u u bs pl rows n bo bo arr.
Proof.
intros D start U P M Base Root State At Route Low Key Reach Front Scratch MC cut Run Time Frame Leaves Packets Extra Work.
pose proof(Qba.YbJ _ _ _ _ Reach)as Dom.
pose proof(Qbj.reached_byte_order _ _ _ _ Reach)as Byte.
intros buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&stop&initialX&ArrFloor&Warm&Arch&DirKeep&Size&Iter&Kept&OldMotion&Header&Index&Workspace&Input&FitPacket&Protected&Snap&WSName&LogName).
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsU&_).
pose proof(Y7c start sys u tx M Base Root Route TsU)as PtrS.
destruct(YjLD input ctxt s0 k lower caller cut D M Base(reached_trans _ _ _ _ _ _ Root At)U P Run Time u Frame sys bs pl rows n bo arr tx log buf msg fence first v prev Inner hp0 registry oldRegions private _(proj1 Archive)PtrS Arch Protected)as(Data&Next&PV&QV).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(Push&Clear&Ordered&Owner& (RM&Reads&Name&Fields) &Live&Move).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Y7c start sys u tx M Base Root Route Ts)as Ptr.
pose proof State as((((_& (idx&hh&key&j&b&tab&_&_&_&_&_&_&_&Gap&_) &_) &_) &_) &_).
destruct(YjI7 sys caller u bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first _(proj1 Archive)Ptr ltac:(lia)ltac:(lia)Kept PV QV Next)as(Private&Keep&Watch).
assert(SourcePub:YlD u u bs pl rows n bo arr tx log buf msg fence first packet stop).
{ split;[exact(proj1 Input)|split;[reflexivity|split;[reflexivity|split;intros;reflexivity]]]. }
assert(Dirs:YVm caller u tx).
{ intros hp top outer src H T Dir.
pose proof Iter as(_&_&_&h&_&_&_&_&_&_&_&_&_& (Pq&_&Max&BsLow&Tx&Fence&Msg&First&_) &_).
unfold Yn in H,Pq;rewrite H in Pq;injection Pq as<-.
assert(Initial:YZi tx outer src caller)by(exists hp;exact(conj H(conj Max(conj(ltac:(lia):w2n tx+72<=w2n hp)Dir)))).
assert(Outer:w2n tx+72<=w2n(Yq outer)).
{ exact(Ordered(Build_record_table 32 20 24 8)_ ltac:(right;right;right;left;reflexivity) (proj2(proj1(proj2 Dir)))). }
pose proof(YjHo caller tx outer src MC Scratch ltac:(lia)Outer(Clear hp outer src H Dir)Push)as Writes.
destruct(Y7b cut u tx outer src(eq_sym Frame) (YjHk caller cut tx outer src MC Run(Leaves tx outer src)Writes Initial))as(last&End&_&_&Final).
unfold Yn in End,T;rewrite T in End;injection End as<-;exact Final. }
assert(Grow:forall h top,Yn caller h ->Yn u top ->w2n h<=w2n top).
{ intros h top H T.
destruct Iter as(_&_&_&oldhp&_&_&_&_&_&_&_&_&_& (Pq&_&Limit&_) &_).
unfold Yn in H,Pq;rewrite H in Pq;injection Pq as<-.
exact(Yj9y caller cut u(proj1 MC)Run Frame h top H Limit T). }
pose proof(YjFw caller u(w2n packet+96)bs pl rows n bo arr tx log buf msg fence first Iter Dirs Dom Byte Grow Live Move)as Iterator.
assert(Motion:Y9n sys u packet).
{ destruct OldMotion as(bound&Size0&Steps);exists bound;split;[exact Size0|].
intros w q A w' q' B;exact(Steps w q A w' q' (Live w' q' B)). }
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,u,initialX.
split;[|exact(Extra buf Inner private tx log name dir floor stop(proj1(proj1 Archive))PtrS Arch Warm FitPacket Size Protected Iter Dirs Grow Live Move)].
unfold scan_body;cbn zeta;do 19(split;[assumption|]);exact LogName.
Qed.
End Qdzk.
Module Qdzl.
Import Qcra Qau.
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
Import QZ QT QU Qah QQ QbO Qai QJ QaQ QN Qar QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qay QaE Qat Qau Qha QjQ QccS Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH QaQ Qab Qd2f Qd2g Qaw Qcso QvO Qzg Qzh Que QTR QHI QET QcF Qno Qbv QN.
  Import Qd2n Qd2h Q9S Qcr0 QeY QjQ.
  Theorem YlrZ(Kept:word 64->N->Prop)input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbD u msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet stop owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx -> (exists mE fE iE,YZ caller bs tx mE fE iE Kept) -> (forall b len,Kept b len ->w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b/\w2n bo+88<=w2n b/\w2n b+len<=w2n tx) -> (forall b len l m,Kept b len ->YhX raw rdata rcap stable sdata scap l m ->YU b len l m) -> (forall rcs0 j,Yj caller bo 32=Word rcs0 ->Ya caller(strlit "index")(n2w j) ->forall(h:bool)b len,Kept b len ->YU b len(rcs0+n2w(16*j+(if h then 8 else 0)))%w 8) ->forall b len a,Kept b len ->YA b len a ->memory u a=memory caller a.
Proof.
intros D start Root U P Run Time Frame(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)Warm((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx(mE&fE&iE&RtE)Room Lists Slot.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhx bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World Lay Stor Pk Run Time u Frame O Own)as(_&Same).
pose proof Lay as((_&KeyEnd) &_&_&LogEnd&_&_&_&Sub).
assert(Fr:O fence(w2n first-w2n fence)).
{ apply Sub;left;right;split;reflexivity. }
assert(Field:forall o,o+8<=176 ->memory caller(msg+n2w o)%w=memory u(msg+n2w o)%w).
{ intros o Lt;symmetry;apply Same;assert(Eo:w2n(msg+n2w o)%w=w2n msg+o)by(apply Yo;pose proof(w2n_lt first);lia).
split;[exists fence,(w2n first-w2n fence);split;[exact Fr|split;[lia|split;[lia|unfold YA;lia]]]|].
intros b len I;right;pose proof(Older b len I);lia. }
assert(WarmC:YbD caller msg).
{ unfold YbD,Y8 in*;rewrite !Field by lia;exact Warm. }
assert(prefix_apart:forall b len l m,Kept b len ->Yhx bo rcs0 j raw rdata stable sdata rcap scap l m ->YU b len l m).
{ pose proof Stor as(_&_& (_&_&_&Ix& (Cell32&_) &_) &_).
intros b len l m I[(-> & [(cc&Ic& ->)|(h& ->)])|[W|W]].
- pose proof(proj1(proj2(proj2(Room b len I))));assert(cc<=48)by(cbn in Ic;intuition lia).
assert(E1:w2n(bo+n2w cc)%w=w2n bo+cc)by(apply Yo;pose proof(w2n_lt arr);lia).
unfold YU;rewrite E1;lia.
- exact(Slot rcs0 j Cell32 Ix h b len I).
- apply(Lists b len l m I);unfold V,YhX;tauto.
- apply(Lists b len l m I);unfold V,YhX;tauto. }
pose proof(runtime_low caller bs tx msg fence first mE fE iE O Kept Own WarmC RtE(fun b len I=>proj2(proj2(proj2(Room b len I)))))as OwnE.
set(O1:=fun b len=>O b len \/Kept b len)in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjG2 O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
destruct(count_extra O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)Stor1(conj(proj1 Pk)(conj OwnE(proj2(proj2 Pk))))Run Time u Frame O1 OwnE)as(_&SameE).
pose proof Stor as(_&_& (_&_&_&Ix& (Cell32&_) &_) &_).
intros b len a I A;apply SameE;destruct(Room b len I)as(R1&R2&R3&R4).
split;[exists b,len;exact(conj(or_intror I)(conj R1(conj R2 A)))|].
intros l m W;pose proof(prefix_apart b len l m I W)as Ap;destruct A as(A1&A2);unfold YU in Ap;lia.
Qed.
  Theorem Ylra(Kept:word 64->N->Prop)input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbD u msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet stop owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YZ caller bs tx msg fence first Kept -> (forall b len,Kept b len ->w2n tx<=w2n b) ->forall b len a,Kept b len ->YA b len a ->memory u a=memory caller a.
Proof.
intros D start Root U P Run Time Frame(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)Warm((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtE Room.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhx bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World Lay Stor Pk Run Time u Frame O Own)as(_&Same).
pose proof Lay as((_&KeyEnd) &_&_&LogEnd&_&_&_&Sub).
assert(Fr:O fence(w2n first-w2n fence)).
{ apply Sub;left;right;split;reflexivity. }
assert(Field:forall o,o+8<=176 ->memory caller(msg+n2w o)%w=memory u(msg+n2w o)%w).
{ intros o Lt;symmetry;apply Same;assert(Eo:w2n(msg+n2w o)%w=w2n msg+o)by(apply Yo;pose proof(w2n_lt first);lia).
split;[exists fence,(w2n first-w2n fence);split;[exact Fr|split;[lia|split;[lia|unfold YA;lia]]]|].
intros b len I;right;pose proof(Older b len I);lia. }
assert(WarmC:YbD caller msg).
{ unfold YbD,Y8 in*;rewrite !Field by lia;exact Warm. }
assert(prefix_apart:forall b len l m,Kept b len ->Yhx bo rcs0 j raw rdata stable sdata rcap scap l m ->YU b len l m)by(intros b len l m I Z;pose proof(Room b len I);pose proof(Older l m Z);unfold YU;lia).
pose proof(YH8 caller bs tx msg fence first O(fun _ _=>False)Kept(YdZ caller bs tx msg fence first _ _(fun b len I=>match I with or_introl J=>J|or_intror J=>False_ind _ J end)Own)RtE)as OwnE.
set(O1:=fun b len=>O b len \/(False \/Kept b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjG2 O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
destruct(count_extra O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del input ctxt s0 k lower caller cut D M0 Base Root U P World(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)Stor1(conj(proj1 Pk)(conj OwnE(proj2(proj2 Pk))))Run Time u Frame O1 OwnE)as(_&SameE).
pose proof Stor as(_&_& (_&_&_&Ix& (Cell32&_) &_) &_).
intros b len a I A;apply SameE;pose proof(Room b len I)as R0;pose proof Lay as(_&KeyArr&_&LogTx&_).
assert(R1:w2n log+YP<=w2n b)by exact(N.le_trans _ _ _ LogTx R0).
assert(R2:w2n(YD bs)+64<=w2n b)by(clear - KeyArr ArrTx R0;lia).
split;[exists b,len;exact(conj(or_intror(or_intror I))(conj R1(conj R2 A)))|].
intros l m W;pose proof(prefix_apart b len l m I W)as Ap;destruct A as(A1&A2);unfold YU in Ap;lia.
Qed.
End Qdzl.
Module Qdzm.
Import QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import QaQ Qqx QrH QQy QA8 QRy Qu0 QBi QAj Q6M QS1 Q2Q Q2P QuX QZa Qci0 Qtf QN3 Q9x QcnW Qcnh QUD Qsf Q3J Qcj1 Qciz QTu QXg Q29 QL9 Q3w.
Import QfA Qeg QaN Qc4 Qbt ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import Qah Qaw.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qan Qma QQ Qc0 QJ QN QEx Qau Qar Qiq QZ Qaa Qat QG QY Qae Qai QaT Qad Quo QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QcC Qa7 QqC QQ1 Qc3I Qcb Qpb Qcni Q1U.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcpi Q4H Qd2k QdBm QdBv QdBz QdC0 QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import QaQ Qqx QrH QQy QA8 QRy Qu0 QBi QAj Q6M QS1 Q2Q Q2P QZa Qci0 Qtf QN3 Q9x QcnW Qcnh Q3J Qciz QTu QXg Q29 Q3w.
Import QfA Qeg QaN Qc4 Qbt ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import Qah Qaw.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qan Qma QQ Qc0 QJ QN QEx Qau Qar Qiq QZ Qaa Qat QG QY Qae Qai QaT Qad Quo QPI QXl Qns QZD QWL Q1N QsG Q1T QcC Qa7.
Import Qc3I Qcb Qpb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Qcpp Q1U Qcj3 Qcpv Qcni Qcj1 QuX QL9 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qsf QQ1 QzZ QqC Qb2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qrv QET Q4H Qd2k Q8B QdBm QdBv QdBz QdC0 Qcra Qau.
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
Import QcC QZ QT Qag QU Qan Qah QQ QbO Qac Qai QJ QY QaQ QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qay Qat Qau Qha Qad QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb QcmS QaN Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Qew Q4U QFD Qu0 QHI QVT Qd2m QET Qd2n Q7A Qd2o Qd3E QaQ Qae Qau QbW QPr Qcso QcqZ Q6d Qcs7 QaT Qcm Qan Qcs3 Qcs6 Qkg Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Qaa Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import QcC QbW Qew Qat QfA QT QU Qan Qai QJ Qab Qqx QrH QQy QA8 QRy Qu0 QBi QN Qau QG Qay QAj Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QUE QPq Qtm Qh6 QrH Qun Qayc Qol Qag QY QaQ QI2 QS1 Q4U QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QcqZ QUE QDb Qae Qcs8 Q6d QEB Qan Qcm Qcs3 Qcs6.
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
Import QcC QZ QT Qag QU Qcb Qan Quo Qma QqC QQ Qai Qc0 QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qlj Qau Qa7 Qar QZ QaP Qgl QaN QY QJ Qab Qa4 Qkg QQ Qac Qak Qad Qw9 QiG QzE.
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
Import Parameters.
Import SourceSemantics.
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qmi QrH QcC Qrv QzZ Qsf Qew Qol Qaw Qah QuX Qm9 QI2 QXZ QMq Qag Qb2 Qcri QIC QVG Qcrg QDa Qaa QOk QPr Qcrt QcsA Qcrs QOJ QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab Qkg QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QVG QDa Qd2c QPr Qu0 Qd2d Qd3F Qd3E Q7A Qd2o Q4H Q8B Q81 Qd3G Qd3I QHI QBQ Que QvO Qzg Qzh Qc0 QET Qlj Qun QFD Qpb Qd3a QdBm QdBv QdBz QdC0 QdC1 QdFV QdFd QdFY Qd2b Qd9D Qd3H Qd2n Qd3d.
Local Opaque evaluate Yi guestAst.
Import QdTA Qdzj QdzZ Qdzk Qdzl Qdzf.
Local Opaque evaluate Yi guestAst.
  Local Example tail_keeps_ts:keeps_key(strlit "ts")Yiot Yd0=true.
Proof. vm_compute;reflexivity. Qed.
Local Example body_keeps_buffer:keeps_key Ybt YhK Yag=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ylrb(E Nw:word 64->N->Prop)(start:S)(lower:N)(en caller u fin:S)bo arr pl rows n bs c raw stable rcs:=exists tx rdata rn rcap sdata sn scap log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1(cut:S)(top:word 64),Yn en tx/\(3<=rcap/\3<=scap) /\YQ6 en bo raw rdata rn rcap stable sdata sn scap/\ settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held caller/\ Yl3Z bo raw stable arr tx log1 bs/\ (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) /\ evaluate(Yb3,caller)=(None,cut) /\Yl cut=Yl u/\lower<=clock cut/\ YQ6 u bo raw rdata1 rn1 rcap1 stable sdata1 sn1 scap1/\Yn fin top/\w2n top<=w2n Yy/\ (forall h,Yn u h ->w2n h<=w2n top) /\ (forall b len a,YhX raw rdata1 rcap1 stable sdata1 scap1 b len ->YA b len a ->memory fin a=memory u a) /\ let V1:=YhX raw rdata1 rcap1 stable sdata1 scap1 in let W:=fun b len=>((YhX raw rdata rcap stable sdata scap b len \/(E b len \/Nw b len)) \/V1 b len) /\w2n arr+128<=w2n b in YO9 W fin bs arr/\YD3 fin top bs bo arr c W/\YQ8 fin top arr W/\w2n tx<=w2n top/\ FLOOKUP(globals en)Ybt=Some(ValWord buf) /\w2n buf+64<=w2n tx/\ (forall b len,Nw b len ->w2n tx<=w2n b/\w2n b+len<=w2n top) /\ (forall b len a,E b len ->YA b len a ->memory fin a=memory en a) /\ (forall b len a,Nw b len ->YA b len a ->memory fin a=memory caller a) /\ (forall b len l k,E b len \/Nw b len ->V1 l k ->YU b len l k).
Theorem Ylrc(E Nw:word 64->N->Prop)(packet msg0 fenceN firstN:word 64)input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->Yg8 start lower ->Yfx start(lower+1) ->YkX start bo pl bs cell ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->count_state start fin bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs en ->YjiK en fin rv lower site ls mid val caller z u mark ->reached QG.entry_call start YDc mark ->evaluate(YDc,mark)=(Some(panSem.Return rv),last) ->Yl fin=Yl last -> (YNK en bo bs arr ->YjLE start en caller u bs pl rows n bo arr) ->loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs ->val=ValWord packet ->YlrE packet msg0 fenceN firstN start en caller u bs pl rows n bo arr -> (forall buf0 tx,FLOOKUP(globals en)Ybt=Some(ValWord buf0) ->Yn en tx ->forall b len,E b len ->w2n arr+128<=w2n b/\24<=len/\w2n buf0+64<=w2n b/\w2n b+len<=w2n tx) -> (forall b len l k,E b len ->YpN en bo l k ->YU b len l k) ->Yjyi(fun b len=>Y0E(YpN en bo)arr b len \/E b len)en bs arr -> (forall tx,Yn en tx ->exists mE fE iE,YZ caller bs tx mE fE iE E) -> (forall b len a,E b len ->YA b len a ->memory caller a=memory en a) -> (forall b len,Nw b len ->w2n packet+96<=w2n b) -> (forall w q,Yaz caller w q ->forall b len,Nw b len ->forall p k0,YV q p k0 ->YU b len p k0) -> (forall tx log buf0 fence1 first1 Y,YZ caller bs tx msg0 fence1 first1 Y ->YpC(w2n packet+96)caller caller bs pl rows n bo arr tx log buf0 msg0 fence1 first1 ->Yjix Nw(w2n packet+96)caller caller bs pl rows n bo arr tx log buf0 msg0 fence1 first1/\ YZ caller bs tx msg0 fence1 first1 Nw) -> (exists jn,Ya caller(strlit "index")(n2w jn) /\w2n rcs+16*jn+24<=w2n raw) ->Ylrb E Nw start lower en caller u fin bo arr pl rows n bs cell raw stable rcs.
Proof.
intros D start lower U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State StateF(Entry0&Clear0&buf&Kb&Sides)Path ToAfter After Same Scans Writes ValP NamedScan EFit0 EVec0 ClearE0 OwnE0 MemE NwLo NwCache NwScan(jn&IxC&RowRaw);subst val.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
assert(Fresh:reached QG.entry_call start fresh_tx_call en).
{ change Yag with(Seq fresh_tx_call(Ydm false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en fresh_tx_call M Base eq_refl Fresh)as(tx&Pt&_&_&Al).
change(Yn en tx)in Pt.
assert(Sides0:Yjin(YpN en bo)arr)by(intros c l J;exact(proj1(Sides c l J))).
pose proof(Yjip _ en bo bs arr(ex_intro _ tx(conj Pt Al))Sides0(fun c l J=>J) (Yjyj _ _ _ _ Clear0))as Sel.
destruct(YjiU input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid(ValWord packet)caller z u mark D U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State Entry0 Sel Path(Scans Sel)Writes)as((PlSpot&KeyBo&Order) & (rdata&rn&rcap&sdata&sn&scap&tx1&log1&buf1&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&RCap&SCap&Ready&Ord&World) &CacheU&Watch).
pose proof Path as Path0.
destruct Path as(Trail&Seen&Enter&Body&Time&Name&Visit&End&Tz&Reach&Inc&Tmark&cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound0.
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecE.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
pose proof(path_mapped _ _ _ _ M Root)as Men.
  destruct(YMh input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(_&Vectors&_).
assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ destruct Vectors as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yj first bo 40=Word logs)in F1;change(Yj first bo 72=Word st)in F2.
rewrite Raw in F1;injection F1 as<-;rewrite St in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
pose proof VecE as(hE&PE&_&_& (_&_&_&HdR& (EdR&CapE)) & (_&_&_&HdS& (EdS&_))).
assert(hE=tx)by(unfold Yn in PE,Pt;rewrite PE in Pt;now injection Pt);subst hE.
assert(Vtx:forall b len,V b len ->w2n b+len<=w2n tx)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
pose proof World as(ReadyC& (RtC&_) &_&_&_&KbC&_).
pose proof RtC as(topC&_&_&_&_&_&_&_&_&_&_&_&_&TsC&_).
assert(tx1=tx).
{ assert(TsU:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx1)).
{ rewrite(proj2(Yaj _ _(proj1 edit_room_checks)_ _ _ _(proj1 Mc)tail_keeps_ts Reach));exact TsC. }
pose proof(Y7c start en u tx1 M Base Root Route TsU)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx1.
assert(buf1=buf).
{ pose proof(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _(proj1 Men)body_keeps_buffer Visit))as K1.
change Ybt with(strlit "bal_key_buf")in K1,Kb;rewrite KbC,Kb in K1;now injection K1. }
subst buf1.
pose proof Ord as(_&_&_&_&_&ArrBuf&_&BufTx&_).
assert(Heads0:w2n raw+24<=w2n stable)by lia.
assert(BoArr:w2n bo+88<=w2n arr)by lia.
assert(ArrTx:w2n arr+128<=w2n tx)by lia.
  destruct(Sel buf Kb)as(v&prev&Inner&hp0&registry&oldRegions&private&Arch).
destruct(NamedScan buf v prev Inner hp0 registry oldRegions private Arch)as(tx2&log2&name2&dir2&floor2&stop2&X2&_&Warm2&Data2&_&_&Hist2&_&_&_&_&_&Input2&MsgPk&Rt2&_).
pose proof(proj1 Input2)as(top2&_&_&_&_&_&_&BsTx2&TxF2&FM2&MF2&_&_&Ts2&_).
assert(tx2=tx).
{ pose proof(Y7c start en u tx2 M Base Root Route Ts2)as P1.
unfold Yn in P1,Pt;rewrite P1 in Pt;now injection Pt. }
subst tx2.
pose proof(proj2(NwScan _ _ _ _ _ _ Rt2 Hist2))as RtN.
pose proof Rt2 as(_&_&_&_&_&_&_&_&TxF9&FM9&MF9&_).
assert(TxPk:w2n tx<=w2n packet)by(clear - MsgPk TxF9 FM9;lia).
assert(NwTx:forall b len,Nw b len ->w2n tx<=w2n b)by(intros b len I;pose proof(NwLo b len I);clear - H TxPk;lia).
pose proof(EFit0 buf tx Kb Pt)as EFit.
pose proof(OwnE0 tx Pt)as OwnE.
destruct(vectors_after_prefix input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg0 fenceN firstN private Inner cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx(YlrW Rt2 RtN))as(rdata1&rn1&rcap1&sdata1&sn1&scap1&lo&RGrow&SGrow&Cell32&PlR&PlS&New&XLo&FLo&VLo&_&_).
fold V in VLo;set(V1:=YhX raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(TxLo:w2n tx<=w2n lo)by lia.
set(W:=fun b len=>((V b len \/(E b len \/Nw b len)) \/V1 b len) /\w2n arr+128<=w2n b).
assert(NwLast:forall b len,Nw b len ->w2n b+len<=w2n lo)by(intros b len I;exact(XLo b len(or_intror I))).
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt arr);lia).
assert(SidesV:Yjji V arr buf)by(intros b len J;exact(Sides b len(proj2(Ypb _ _ _ _ _ _ _ _ _ _ b len VecE)J))).
assert(Watched:YjiN(Yjjj W bs pl rows n bo bx arr)en u u bs pl rows n bo bo arr).
{ assert(Tp:lower<=clock cut)by lia.
assert(SpongeBs:w2n YG<=w2n bs)by(destruct Places as(b9&_&_&_&_&F1&F2&_);clear - F1 F2;lia).
assert(MsgR:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root Seen)|eapply bound_run;exact Enter]).
assert(Scratch:Yb5 caller Yc2 Yc1 YG).
{ rewrite Name;exact(proj2(YdTv start _ mid packet M Base MsgR Body)). }
assert(ClkE:clock cut=clock u)by exact Clock.
destruct(YlrX input ctxt s0 k lower en caller cut u bo arr pl rows n bs cell first D U P Seeds Places Rb Cat Root State Sel Visit Reach Order KeyBo Run Tp Frame(Scans Sel))as(Leaves&Facts9).
refine(YlrY packet msg0 fenceN firstN _ input ctxt s0 k lower en caller u bo arr pl rows n bs cell D U P M Base Root State Visit Route Order KeyBo Reach SpongeBs Scratch Mc cut Run Tp Frame Leaves Facts9 _ NamedScan).
intros buf9 Inner9 private9 tx9 log9 cell9 dir9 floor9 stop9 owns9 Kb9 Pt9 Arch9 Warm9 FitP9 SizeP9 Rt9 Hist9 Dirs9 Grow9 Live9 Move9.
assert(tx9=tx)by(unfold Yn in Pt9,Pt;rewrite Pt in Pt9;now injection Pt9);subst tx9.
destruct(NwScan tx log9 buf9 fenceN firstN _ Rt9 Hist9)as(DirN9&OwnN9).
refine(YlrN E Nw packet input ctxt s0 k lower en caller cut u bs pl rows n bo bx arr cell raw rdata rn rcap stable sdata sn scap rcs tx log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held rdata1 rn1 rcap1 sdata1 sn1 scap1 buf D Cont U P Run Tp Frame Pt World RCap SCap Heads0 Vtx BoArr ArrTx BufTx Kb SidesV New ltac:(lia)ltac:(lia)OwnE(fun b len I=>proj2(proj2(proj2(EFit b len I)))) (fun b len I=>conj(or_intror(proj1(EFit b len I)))(or_intror(proj1(proj2(proj2(EFit b len I))))))NwLo NwCache buf9 Inner9 private9 tx log9 cell9 dir9 floor9 packet stop9 msg0 fenceN firstN Kb9 Pt9 Arch9 Warm9 FitP9 SizeP9 eq_refl DirN9 OwnN9 Rt9 Hist9 Dirs9 Grow9 Live9 Move9). }
assert(ClearW:YO9 W en bs arr).
{ refine(Yjyk _ W en bs arr tx Pt _ _(ClearE0 tx Pt Al)).
- intros c l([[J|[J|J]]|J] &Hi).
+left;left;split;[exact(proj2(Ypb _ _ _ _ _ _ _ _ _ _ c l VecE)J)|exact Hi].
+left;right;exact J.
+right;exact(NwTx c l J).
+destruct(VLo c l J)as[J1|J1];[left;left;split;[exact(proj2(Ypb _ _ _ _ _ _ _ _ _ _ c l VecE)J1)|exact Hi]|right;lia].
- pose proof State as(((_&_&_&Reads&_) &_) &_);eexists;exact Reads. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&KeyLo&_).
pose proof State as(((((_&_&PlBs&_) &_) &_) &_) &_).
destruct(Yjjm start mark YDc M Base after_merge_marked ToAfter)as(top&Ptop&_&CapT&AlT).
change(Yn mark top)in Ptop.
assert(Lim:w2n top<=w2n Yy)by(change(w2n Yy)with scratchStart;exact CapT).
destruct(YjzV W input ctxt s0 k en u mark bs pl rows n bo bx arr cell lower D M Base U P Root Route Inc Tmark(proj1(proj2 PlSpot))Sponge PlBs KeyLo KeyBo Order BoArr ltac:(lia)ltac:(lia)ltac:(lia)State Places(fun b final _ Fr _=>Yjjw W en u b bs pl rows n bo bx arr ltac:(lia)ltac:(lia)Fr Watched)CacheU(ex_intro _ top(conj Ptop(conj AlT Lim)))ClearW Sides0(fun c l J=>conj(or_introl(or_introl(proj1(Ypb _ _ _ _ _ _ _ _ _ _ c l VecE)(proj1 J))))(proj2 J)))as(Low&RowsM&Later).
  pose proof(path_mapped _ _ _ _ M ToAfter)as Mm.
destruct(YjiM mark last _ Mm After)as(Keys&Dom&Byte&Mem).
assert(KeysF:forall key,List.In key(strlit "heap_ptr"::strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals fin)key=FLOOKUP(globals mark)key).
{ intros key I;rewrite<-(Keys key I);exact(f_equal(fun s=>FLOOKUP(globals s)key)Same). }
assert(DomF:memaddrs fin=memaddrs mark)by exact(eq_trans(f_equal memaddrs Same)Dom).
assert(ByteF:be fin=be mark)by exact(eq_trans(f_equal be Same)Byte).
assert(MemF:forall a,memory fin a=memory mark a)by(intro a;exact(eq_trans(f_equal(fun s=>memory s a)Same)(Mem a))).
assert(PtF:Yn fin top)by(unfold Yn;rewrite(KeysF _(or_introl eq_refl));exact Ptop).
assert(SameTop:forall h,Yn mark h ->w2n h<=w2n top).
{ intros h H;unfold Yn in H,Ptop;rewrite H in Ptop;injection Ptop as ->;exact(N.le_refl _). }
destruct(Later fin(ex_intro _ top(conj PtF(conj AlT(conj SameTop Lim))))DomF ByteF(fun key I=>KeysF key ltac:(cbn in I|- *;unfold Ybt in I;intuition))MemF)as(ClearF&KeptF&RegionF&CacheF).
pose proof New as New0.
destruct New as(topU&PU& (_&Slot40) & (_&Slot72) & ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Yjjn u mark mark(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Route)))Inc eq_refl topU top PU RCapU Ptop)as Rise.
destruct(evaluate_invariants _ _ _ _ Inc)as(DomI&_).
pose proof(w2n_lt arr)as SmallA;pose proof(w2n_lt top)as SmallT.
assert(LowF:forall a:word 64,w2n(YD bs)+52<=w2n a ->w2n a+8<=w2n bx ->memory fin a=memory u a)by(intros a A B;rewrite MemF;exact(Low a A B)).
assert(StF:forall o,o+8<=24 ->memory fin(stable+n2w o)%w=memory u(stable+n2w o)%w).
{ intros o Lo;refine(KeptF stable 24 _(conj(or_introl(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))HStable)_).
exact(head_contained stable sdata o HdS Lo). }
pose proof Ord as(_&_& (_&LogBo&_) &KeyLog&_).
  assert(Plain:YjI3 en u u bs pl rows n bo arr)by exact(YjiO _ en u u bs pl rows n bo arr Watched).
assert(LowGap:forall a:word 64,Yk9m bs arr a ->memory fin a=memory u a).
{ intros a Ga;rewrite MemF.
refine(Yk9p input ctxt s0 k lower en u mark bo arr pl rows n bs cell D U P(conj Places(ex_intro _ first(conj Rb Cat)))Root State(conj Sel _)Route Inc Tmark a Ga).
intros inc mark1 Inc1 _ _;pose proof(Yk9V en inc u(proj1 Men)Inc1 Route)as ->;exact Plain. }
assert(High88:forall b len,V1 b len ->w2n bo+88<=w2n b)by(intros b len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];clear - HRaw HdS RHd SHd Heads0;lia).
assert(DataF:forall b len a,V1 b len ->YA b len a ->memory fin a=memory u a).
{ intros b len a J(A1&A2).
assert(Sd:w2n b+len<=w2n arr+128 \/w2n arr+128<=w2n b).
{ destruct(VLo b len J)as[J1|J1];[exact(proj1(SidesV b len J1))|right;clear - J1 TxLo ArrTx;lia]. }
destruct Sd as[E1|E1].
- exact(LowGap a(low_region_word b a bo bs arr len E1(High88 b len J)KeyLog A1 A2)).
- exact(KeptF b len a(conj(or_intror J)E1)(conj A1 A2)). }
assert(ClkC:clock cut=clock u)by exact Clock.
exists tx,rdata,rn,rcap,sdata,sn,scap,log1,buf,dir1,floor1,msg1,fence1,first1,packet1,stop1,owns1,held,rdata1,rn1,rcap1,sdata1,sn1,scap1,cut,top.
assert(ReadyCaller9:Yj caller bo 32=Word rcs)by(destruct ReadyC as(_&h9&_&_&_&Q9);exact Q9).
assert(SlotE:forall rcs0 j,Yj caller bo 32=Word rcs0 ->Ya caller(strlit "index")(n2w j) ->forall(h:bool)b len,E b len ->YU b len(rcs0+n2w(16*j+(if h then 8 else 0)))%w 8).
{ intros rcs9 j R9 I9 h b len I.
assert(rcs9=rcs)by(pose proof ReadyCaller9 as Q9;unfold Yj in Q9,R9;rewrite Q9 in R9;now injection R9);subst rcs9.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in I9,IxC;rewrite IxC in I9.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in I9;exact(eq_sym I9). }
assert(Ea:(rcs+n2w(16*j+(if h then 8 else 0)))%w=(rcs+n2w(16*jn+(if h then 8 else 0)))%w).
{ rewrite<-!word_add_n2w,<-!word_mul_n2w,Ej;reflexivity. }
rewrite Ea;assert(Hv:(if h then 8 else 0)<=8)by(destruct h;clear;lia).
destruct(EFit b len I)as(F1&_);right;rewrite Yo by(pose proof(w2n_lt arr);clear - RowRaw HArr Hv H;lia);clear - F1 RowRaw HArr Hv;lia. }
split;[exact Pt|split;[exact(conj RCap SCap)|split;[exact VecE|split;[exact World|]]]].
split;[|split;[exact Vtx|split;[exact Run|split;[exact Frame|split;[clear - ClkC Tinc Tmark;lia|split;[exact New0|split;[exact PtF|split;[exact Lim|split;[|split;[exact DataF|]]]]]]]]]].
- pose proof Places as(b9&_&_&_&_&F1&F2&_&_&F3).
unfold Yl3Z;clear - LogBo Heads0 BoArr ArrTx KeyLog HRaw F1 F2 F3;repeat split;lia.
- intros h H;unfold Yn in H,PU;rewrite PU in H;injection H as<-;exact Rise.
- pose proof Rise as RiseU.
assert(LoTop:forall b len,Nw b len ->w2n b+len<=w2n top).
{ intros b len I;destruct RtN as(h9&_&_&_&H9&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit9).
destruct(Fit9 b len I)as(_&_&Fe).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_).
assert(h9=hC)by(unfold Yn in H9,HcC;rewrite H9 in HcC;now injection HcC);subst h9.
pose proof(Yj9y caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP;clear - Fe RiseP RiseU;lia. }
assert(TxTop:w2n tx<=w2n top).
{ pose proof ReadyC as(_&hC&LimC& (HcC&_) &_).
pose proof(Yj9y caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
pose proof Rt2 as(h9&_&_&_&H9&_&_&_&A1&A2&A3&A4&_).
assert(h9=hC)by(unfold Yn in H9,HcC;rewrite H9 in HcC;now injection HcC);subst h9.
clear - RiseP RiseU A1 A2 A3 A4;lia. }
split;[exact ClearF|split;[|split;[exact(CacheF top PtF)|split;[exact TxTop|split;[exact Kb|split;[exact BufTx|split;[|split;[|split]]]]]]]].
+refine(RegionF top bo cell PtF _ _).
*pose proof StateF as(((CatF&_) &_) &_);exact CatF.
*intros c l(_&Hi);clear - Hi BoArr;lia.
+intros b len I;exact(conj(NwTx b len I)(LoTop b len I)).
+intros b len a I A;destruct(EFit b len I)as(F1&F2&F3&F4).
rewrite(KeptF b len a(conj(or_introl(or_intror(or_introl I)))F1)A).
rewrite<-(MemE b len a I A).
pose proof Data2 as(O9&ws9&item9&a1&a2&a3&a4&a5&a6&a7&a8&a9&a10&a11&a12&a13&a14&a15&_&Lay9&_).
pose proof Lay9 as(_&KeyArr9&_&_&LogArr9&_).
refine(YlrZ E input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg0 fenceN firstN private Inner cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx OwnE _ _ SlotE b len a I A).
*intros b9 len9 I9;destruct(EFit b9 len9 I9)as(G1&_&_&G4);clear - G1 G4 KeyArr9 LogArr9 BoArr;lia.
*intros b9 len9 l9 m9 I9 J9;exact(EVec0 b9 len9 l9 m9 I9(proj2(Ypb _ _ _ _ _ _ _ _ _ _ l9 m9 VecE)J9)).
+intros b len a I A.
rewrite(KeptF b len a(conj(or_introl(or_intror(or_intror I)))(N.le_trans _ _ _ ArrTx(NwTx b len I)))A).
exact(Ylra Nw input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log2 buf msg0 fenceN firstN private Inner cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held D Cont U P Run ltac:(lia)Frame Data2 Warm2 World RCap SCap Heads0 Vtx BoArr ArrTx RtN NwTx b len a I A).
+intros b len l k9[I|I]J.
*destruct(VLo l k9 J)as[J1|J1];[exact(EVec0 b len l k9 I(proj2(Ypb _ _ _ _ _ _ _ _ _ _ l k9 VecE)J1))|].
destruct(EFit b len I)as(_&_&_&G4);unfold YU;clear - G4 J1 TxLo;lia.
*destruct(VLo l k9 J)as[J1|J1];[pose proof(Vtx l k9 J1);pose proof(NwTx b len I);unfold YU;clear - H H0;lia|].
pose proof(NwLast b len I);unfold YU;clear - H J1;lia.
Qed.
End Qdzm.
Module Qdzn.
Import QLt Qtf QZ Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import QaQ Qqx QrH QQy QA8 QRy Qu0 QBi QAj Q6M QS1 Q2Q Q2P QuX QZa Qci0 Qtf QN3 Q9x QcnW Qcnh QUD Qsf Q3J Qcj1 Qciz QTu QXg Q29 QL9 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qma QQ Qaf Qc0 QJ QN QEx Qau Qar Qiq QZ Qat QG QY Qae Qai QaT Quo QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qc3I Qcb Qpb Qcni Q1U.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcpi Q4H Qd2k QdBm QdBv QdBz QdC0 QLt Qtf QZ Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE QXq QLt.
Import QYk Q6v.
Import QaQ Qqx QrH QQy QA8 QRy Qu0 QBi QAj Q6M QS1 Q2Q Q2P QZa Qci0 Qtf QN3 Q9x QcnW Qcnh Q3J Qciz QTu QXg Q29 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX QgU Qiy Qid Qiu QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qma QQ Qaf Qc0 QJ QN QEx Qau Qar Qiq QZ Qat QG QY Qae Qai QaT Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb Qpb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Qcpp Q1U Qcj3 Qcpv Qcni Qcj1 QuX QL9 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qsf QQ1 QzZ QqC Qb2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qrv QET Q4H Qd2k Q8B QdBm QdBv QdBz QdC0 Qcra Qau.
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
Import QZ QT Qag QU Qah QQ QbO Qai Qaf QJ QnN QY QaQ QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb QcmS QaN Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Qew Q4U QFD Qu0 QHI QVT Qd2m QET Qd2n Q7A Qd2o Qd3E QaQ Qae Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak QDb QTu Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import Qew Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy Qu0 QBi QN Qau QG QAj Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 Qdr QE3 QVS QUD QXX QaT QYk QUE QPq Qtm Qh6 QrH Qun Qayc Qol Qag Qaf QY QaQ QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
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
Import QZ QT Qag QU Qcb Quo Qma QqC QQ Qai Qaf Qc0 QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qlj Qau Qa7 Qar QZ QaP Qgl QaN QY QJ Qab QQ Qak Qw9 QiG QzE Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QZ QaN QQ QbO Qbt QJ QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qew Qol Qaw Qah QuX Qm9 QI2 QXZ QMq QZz Qag Qb2 Qcri QIC QVG Qcrg QDa Qgs Qd1 QOk QPr Qcrt QcsA Qcrs QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qbt QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv Qaw Qah QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qu0 Qd2d Qd3F Qd3E Q7A Qd2o Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qc0 QET Qlj Qun QFD Qpb Qd3a QdBm QdBv QdBz QdC0 QdC1 QdFV QdFd QdFY Qd2b Qd9D Qd2n Qd3d.
Local Opaque evaluate Yi guestAst.
Import QDb Qd7x Qd8z QdT1 QdTB QdPD QdP7 QdT4 QdT5 QdTD QdTE QdT9 QdSh QdTA.
Local Opaque evaluate Yi guestAst.
Import Qcr7 Qcr5 Qq4 QdzP QdzY Qdzf QdzL Qdzi Qdzc Qdzm.
Local Opaque evaluate Yi guestAst.
  Local Example body_keeps_buffer:keeps_key Ybt YhK Yag=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ylrd(t:S)(packet b:word 64)(len:N):=Yj t packet 24<>Word(n2w 0) /\exists logs,Yj t packet 16=Word logs/\rows_of t logs b len.
Lemma Ylre {F}(V W:word 64->N->Prop)low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first: (forall b len,W b len ->V b len) ->Yjix V low t before bs pl rows n bo arr tx log buf msg fence first ->Yjix W low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Sub(hp0&outer&sources&hp&old&fresh&warm&A&R);exists hp0,outer,sources,hp,old,fresh,warm.
split;[intros p k I;exact(A p k(Sub p k I))|exact R].
Qed.
Lemma Ylrf(t t1:S):memory t1=memory t ->forall logs b len,rows_of t1 logs b len ->rows_of t logs b len.
Proof. intros Mem logs b len;unfold rows_of,Ylc,Yp3,Yl0;rewrite Mem;exact(fun x=>x). Qed.
Lemma Ylrg(t t1:S)logs msg packet:Yl t1=Yl t ->Ylqg t logs msg packet ->Ylqg t1 logs msg packet.
Proof.
intros E(s&bs&tx&fence&first& ((Dm&Bt&Wd&Out) &Ts&Keep) & ((Dm2&Bt2&Wd2&Out2) &Ts2&Keep2) &Own&Lo&Ca&Dir&Few).
pose proof(f_equal(@memory 64 _)E:memory t1=memory t)as Mem.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t1=memaddrs t)as Dom.
pose proof(f_equal(@be 64 _)E:be t1=be t)as Byte.
pose proof(f_equal(@globals 64 _)E:globals t1=globals t)as Gl.
pose proof(Ylrf t t1 Mem logs)as Sub.
exists s,bs,tx,fence,first.
split;[|split;[|split;[|split;[|split;[|split]]]]].
- split;[split;[rewrite Dom;exact Dm|split;[rewrite Byte;exact Bt|split;[unfold Yj in*;rewrite Mem;exact Wd|]]]|split;[exact Ts|]].
+intros hp src R G p l a I C;rewrite Mem;refine(Out hp src(QWX.Yzp t1 t hp src(eq_sym E)R)_ p l a I C).
unfold Yj in*;rewrite<-Mem;exact G.
+intros p l a A C;rewrite Mem;exact(Keep p l a A C).
- split;[split;[rewrite Dom;exact Dm2|split;[rewrite Byte;exact Bt2|split;[unfold Yj in*;rewrite Mem;exact Wd2|]]]|split;[rewrite Gl;exact Ts2|]].
+intros hp src R G p l a I C;rewrite Mem;exact(Out2 hp src R G p l a I C).
+intros p l a A C;rewrite Mem;exact(Keep2 p l a A C).
- exact(YdZ t1 bs tx msg fence first _ _ Sub(QbbH.YTu t t1 bs tx msg fence first _ E Own)).
- intros b len I;exact(Lo b len(Sub b len I)).
- intros w q L b len I;exact(Ca w q(QzZ.Yj6t t1 t w q(eq_sym E)L)b len(Sub b len I)).
- intros b len I;exact(Dir b len(Sub b len I)).
- unfold Ylc,Yp3,Yl0 in*;rewrite Mem;exact Few.
Qed.
Theorem Ylrh(t:S)packet msg bs pl rows n bo arr tx log buf fence first Y: (Yj t packet 24<>Word(n2w 0) ->forall logs,Yj t packet 16=Word logs ->Ylqg t logs msg packet) ->YZ t bs tx msg fence first Y ->YpC(w2n packet+96)t t bs pl rows n bo arr tx log buf msg fence first ->Yjix(Ylrd t packet)(w2n packet+96)t t bs pl rows n bo arr tx log buf msg fence first/\ YZ t bs tx msg fence first(Ylrd t packet).
Proof.
intros Rec Rt Hist.
destruct(classic(Yj t packet 24=Word(n2w 0)))as[Z|Nz].
- split.
+exact(Ylre(fun _ _=>False)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(fun b len I=>proj1 I Z)(YlrP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hist)).
+exact(YdZ t bs tx msg fence first _ _(fun b len I=>False_ind _(proj1 I Z))Rt).
- assert(Lg:exists logs,Yj t packet 16=Word logs)by(destruct(Yj t packet 16)as[w];exists w;reflexivity).
destruct Lg as(logs&Slot).
destruct(YlrQ t logs msg packet bs pl rows n bo arr tx log buf fence first Y(Rec Nz logs Slot)Rt Hist)as(I1&R1).
assert(Sub:forall b len,Ylrd t packet b len ->rows_of t logs b len).
{ intros b len(_&l9&S9&J);rewrite Slot in S9.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in S9;subst l9;exact J. }
split;[exact(Ylre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sub I1)|exact(YdZ t bs tx msg fence first _ _ Sub R1)].
Qed.
Theorem Ylri input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark d m cp buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkX start bo pl bs cell ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs en ->YjiK en fin rv lower site ls mid val caller z u mark ->YbO start lower ->Yg8 start lower ->Yfx start(lower+1) ->Yot start ->vectors_at_entries start(low+1+1) ->cache_clear_returns start(low+1+1) ->YlrB start low ->YlrJ start(low+6) ->forall last,reached QG.entry_call start YDc mark ->evaluate(YDc,mark)=(Some(panSem.Return rv),last) ->Yl fin=Yl last ->count_state start fin bo arr pl rows n bs cell -> (YNK en bo bs arr ->YjLE start en caller u bs pl rows n bo arr) ->loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->Yl3f start low ->Ye4 en raw d m cp ->m<=cp ->w2n raw+24<=w2n d ->let Old:=YOi en d m in FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (forall hp,Yn en hp ->(forall b len,Old b len ->w2n arr+128<=w2n b/\w2n buf+64<=w2n b/\w2n b+len<=w2n hp/\few_topics en b) /\ YD3 en hp bs bo arr cell Old/\YQ8 en hp arr Old) -> (forall b len l k0,Old b len ->YpN en bo l k0 ->YU b len l k0) ->Yjyi(fun b len=>Y0E(YpN en bo)arr b len \/Old b len)en bs arr ->exists packet,val=ValWord packet/\ (Yj caller packet 24<>Word(n2w 0) ->forall logs,Yj caller packet 16=Word logs ->exists msg,Ylqg caller logs msg packet) /\ (forall b len a,Old b len ->YA b len a ->memory caller a=memory en a) /\ Ylrb Old(Ylrd caller packet)start lower en caller u fin bo arr pl rows n bs cell raw stable rcs.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Seeds Prior Returns Meter Vectors Clears Records Named last ToAfter After Same StateF Scans Writes Ends Kept Words Fit Hd Old Kb Rows Apart Clear.
pose proof Path as Path0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&Tmid0&Name&Visit&_&_&Reach&Inc&_&cut&Run&Frame&Clock).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YyV _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
pose proof(Ends _ _ _ _(reached_trans _ _ _ _ _ _ Cont Reach)Inc)as Tmark.
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
assert(ClkE:clock cut=clock u)by exact Clock.
assert(Tcut:low+16<=clock cut)by lia.
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
pose proof Run as Run1;rewrite Name in Run1.
assert(Fresh:reached QG.entry_call start fresh_tx_call en).
{ change Yag with(Seq fresh_tx_call(Ydm false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start en fresh_tx_call M(Yab _ _ _ D)eq_refl Fresh)as(tx&Pt&_&_&Al).
change(Yn en tx)in Pt.
destruct(Rows tx Pt)as(Rows1&Region&Cache).
destruct(YlrV Old input ctxt s0 k low D Meter U P Vectors Clears first en bo arr pl rows n bs cell raw stable rcs site ls mid packet tx Places Rb Cat Raw St Cell Root State Seen Enter Body ltac:(lia)Pt Region Cache)as(msgR&fR&iR&_&OwnR&MemR&_).
{ intros b len I;destruct(Rows1 b len I)as(R1&_&R3&_);pose proof(proj1 I)as Le;rewrite Le in*;clear - R1 R3;lia. }
destruct(Named first en site mid cut u ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State(YjzY _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 Run1 ltac:(lia)Frame)as(msg&fence&first1&MsgN&Scan).
rewrite<-Name in Scan.
assert(Rec:Yj caller packet 24<>Word(n2w 0) ->forall logs,Yj caller packet 16=Word logs ->Ylqg caller logs msg packet).
{ rewrite Name;intros Nz logs Slot.
refine(Ylrg mid(set_var(strlit "out")(ValWord packet)(set_locals(locals site)mid))logs msg packet eq_refl _).
exact(Records first en bo arr pl rows n bs cell site ls mid packet msg Places Rb Cat Root State Seen Enter MsgN Body ltac:(lia)Nz logs Slot). }
  pose proof StateE as((rdata&rn&rcap&sdata&sn&scap&_&_&Ready) &_).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&_&_& (EdR1&LimR)) & (VWs&_&_&_& (EdS1&LimS))).
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YnT Yag=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))as(_&jn&Ix&RowRaw&BoRcs).
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[exfalso;revert Q;vm_compute;discriminate|exact Ix]. }
assert(MemC:forall b len a,Old b len ->YA b len a ->memory caller a=memory en a)by(rewrite Name;exact MemR).
exists packet;split;[reflexivity|split;[intros Nz logs Slot;exists msg;exact(Rec Nz logs Slot)|split;[exact MemC|]]].
refine(Ylrc Old(Ylrd caller packet)packet msg fence first1 input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid(ValWord packet)caller z u mark last D U P Seeds Prior Returns Places Rb Cat Raw St Cell Root Tx Cut State StateF StateE Path0 ToAfter After Same Scans Writes eq_refl Scan _ Apart Clear _ MemC _ _ _(ex_intro _ jn(conj IxC RowRaw))).
- intros buf9 tx9 K9 P9 b len I.
assert(buf9=buf)by(rewrite Kb in K9;now injection K9);subst buf9.
destruct(proj1(Rows tx9 P9)b len I)as(R1&R2&R3&_);split;[exact R1|split;[rewrite(proj1 I);clear;lia|split;[exact R2|exact R3]]].
- intros tx9 P9;assert(tx9=tx)by(unfold Yn in P9,Pt;rewrite Pt in P9;now injection P9);subst tx9.
exists msgR,fR,iR;rewrite Name;exact(QbbH.YTu mid(set_var(strlit "out")(ValWord packet)(set_locals(locals site)mid))_ _ _ _ _ _ eq_refl OwnR).
- intros b len(Nz&logs&Slot&I);destruct(Rec Nz logs Slot)as(s9&b9&t9&f9&i9&_&_&_&Lo9&_);exact(Lo9 b len I).
- intros w q Lv b len(Nz&logs&Slot&I);destruct(Rec Nz logs Slot)as(s9&b9&t9&f9&i9&_&_&_&_&Ca9&_);exact(Ca9 w q Lv b len I).
- intros tx9 log9' buf9 fence9 first9 Y9 Rt9 Hist9.
exact(Ylrh caller packet msg bs pl rows n bo arr tx9 log9' buf9 fence9 first9 Y9 Rec Rt9 Hist9).
Qed.
End Qdzn.
Module Qdzo.
Import Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag QU Qan QQ QbO Qac Qai QJ Qb0 QnN QaQ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa4 Qkg QaN QcmM QcmK QaT Qat Qau Qha Qad QnN QccS Qab QZQ Qaq Qgs.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qd4 Qab QAs QcHc QYu QeN Q0n QVt QaN Qku Qdn Qcr0 Qcr2 Qcr1 QEB QcrH QcrD QcrR QbD Qaq Qcra QcrN Qdu QacZ QcrO QcrP QcrL QcmS Qcrc.
Import Qcrw Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag QU Qan QQ QbO Qac Qai QJ Qb0 QnN QaQ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa4 Qkg QcmM QcmK QaT Qat Qau Qha Qad QnN QccS Qab QZQ.
Import Q8e Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qku.
Import Qcrc QaQ Qcrd Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag QU Qan QQ QbO Qac Qai QJ Qb0 QnN QaQ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qa4 Qkg QcmM QcmK QaT Qat Qau Qha Qad QnN QccS Qab QZQ.
Import Q8e Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qku.
Import Q6W Qcrc QaQ Qab.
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
Import QN QT QU QQ QaP Qad Qaa QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qdl Qms Qai QG Qhi Qgq QZ Qaec Qof.
Import alignment.
Import Qa4 QgU QaN QbD Qdu Qaq Qkg Qac Qgs Qbb.
Import Qdl Qc4 Qdn ProtectedGlobal Qd4 Qaed.
Import QEB QVt Qag Qan QaP QAs QcrK QcrL Qku Qb9J Qcr7 Qcr5 QcrA QcrH QcrD Qf1 QdOs Q6d Qcrd QcrN.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guestAst Yi.
Import QcHb QcrR QcrO QdPE QdT7 QdT1.
Local Opaque evaluate guestAst Yi.
Import QdT8.
  Section Source.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd0 caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Ya5 start ws.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Hypothesis Writes:forall b len,Yhx bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Hypothesis After:w2n tx<=w2n out.
Hypothesis Own:YZ caller bs tx msg fence first(fun p l=>p=out/\l=96).
Hypothesis Sponge:YdTu caller out.
Hypothesis Front:w2n YG<=w2n bo.
Hypothesis BoRcs:w2n bo+88<=w2n rcs.
Hypothesis RowEnd:w2n rcs+16*(j+1)+16<=w2n out.
Hypothesis Inputs:forall en,reached Yb3 caller(Yh guestFn_encode_receipt)en ->YjF9 en.
Hypothesis NoTable:del=n2w 0 ->Yj caller out 16=panSem.Word(n2w 0).
Hypothesis Table:del<>n2w 0 ->Yl3O caller out.
Variable Good:word 64->Prop.
Hypothesis More:del<>n2w 0 ->forall logs i,Yj caller out 16=panSem.Word logs ->i<Ylc caller logs ->Good(Yp3 caller(Yl0 caller logs)i).
Local Abbreviation Steady0:=(steady O bs log(YyI bo rcs j)).
Local Abbreviation Before:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Let Dst:=fun h:bool=>(rcs+n2w(16*j+(if h then 8 else 0)))%w.
Let Kp:=fun a:word 64=>forall h,a<>Dst h.
Lemma source_floor:Yj9(Ylb(w2n out+96))caller/\w2n out+96<=w2n Yy.
Proof.
pose proof Own as(h&_&_&_&Hh&_&Lh&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(proj2(proj2(Fit out 96(conj eq_refl eq_refl)))).
split;[exists h;split;[exact Hh|split;[assumption|exact Lh]]|lia].
Qed.
Lemma dst_value h:w2n(Dst h)=w2n rcs+16*j+(if h then 8 else 0).
Proof. pose proof(proj2 source_floor);pose proof(w2n_lt Yy);unfold Dst;rewrite Yo;destruct h;lia. Qed.
Lemma source_slots:Yl3V caller Kp.
Proof.
intros high u dst At Ad a A.
pose proof(path_mapped _ _ _ _ M0 Root)as M;pose proof(proj1 M)as C.
pose proof Storage as(_&_& (Bo&_&_&Id& (Init&St32) &_) &_).
destruct source_floor as(Floor&Fit).
pose proof(w2n_lt Yy)as Top.
assert(Create:forall p args,YN p(strlit "create_ether")args ->YcQ Yb3 caller(field_word bo rcs)p(strlit "create_ether")args).
{ intros p args Here w b ls rt r t Aw Same Enter E Finish;unfold field_word in*;rewrite<-Same.
pose proof Storage as(Scr&_&Early0&_).
exact(credit_memory O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends)be0 rcs skey fee j(YjFp O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends)P p args Here _(or_introl St32)w b ls rt r t Aw Enter E Finish). }
assert(Iw:Ya u(strlit "index")(n2w j))by(unfold Ya;rewrite(Q8Q.Yegw high caller u C At);exact Id).
pose proof(QcHc.YhpI caller bo rcs out j(j+1)C Bo Id ltac:(lia)BoRcs RowEnd)as Dest.
pose proof(YdV4 caller bo rcs out M Bo ltac:(lia)ltac:(lia)Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(YhpG high u j dst Iw Ad)as(b&p&Bu&Read& ->).
rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as<-;unfold Yj in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as<-.
exact(A high).
Qed.
Lemma credit_misses a:Qcra.credit_address O bs bo log caller rcs j a ->Kp a.
Proof.
intros[(_&Off)|(Hi&_)]h Eq;subst a.
- pose proof(Off(Dst h)8 ltac:(split;[reflexivity|right;exists h;reflexivity]))as[B|B];lia.
- rewrite dst_value in Hi;pose proof(proj2 source_floor);destruct h;lia.
Qed.
Theorem Ylrj hc z:Yn caller hc ->Before z ->(del<>n2w 0 ->held caller z) ->reached Yb3 caller receipt_rows z ->exists lp c0,Ya z(strlit "lp")lp/\Ya z(strlit "nl")(n2w c0) /\Ya z(strlit "i")(n2w 0) /\c0<=4294967296/\ forall i,i<c0 ->let a:=(lp+n2w(i*8))%w in(Steady0 a/\w2n out<=w2n a \/Yqn a) /\ exists w,Yj z lp(i*8)=Word w/\w2n YG<=w2n w/\w2n w+40<=w2n hc/\Good w.
Proof.
intros Hc Inv Hz At.
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct source_floor as(Floor&Room).
assert(Bound:w2n Yy+64<dimword 64)by(vm_compute;reflexivity).
pose proof Storage as(Scr&_&Early0&_& (Out&_) &Pub).
destruct(Yl3X caller z out Kp Mc Floor Sponge ltac:(lia)Inputs source_slots At)as(u&v&hp&Up&V&Hv&Low&Hi&All).
pose proof(path_mapped _ _ _ _ Mc(cut_path_reaches _ _ _ _ _ Up))as Mu.
destruct(classic(del=n2w 0))as[Zero|Nz].
- assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(path_local _ _ _ _ _ _ Up(proj1 YjFC));exact Out).
destruct(YpF YjEl Yb3 caller u Y7S _(proj2 YjFC) (proj1 Mc)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Up)eq_refl)as(hq&Hq&Lowq&Hiq).
assert(Su:Yj u out 16=panSem.Word(n2w 0)).
{ unfold Yj;rewrite(Yks9 O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Storage P Ends Writes After Own u Up);exact(NoTable Zero). }
destruct(Yks7 u v out hq Mu Ou Su Hq Hiq V)as(Lv&_&C8&_).
destruct(All hq Lv)as(_&_&R).
assert(Miss:forall q,q<=8 ->Kp(hq+n2w q)%w).
{ intros q Q h Eq;apply(f_equal w2n)in Eq;rewrite dst_value,Yo in Eq by lia;destruct h;lia. }
destruct(R(Miss 0 ltac:(lia))(Miss 8 ltac:(lia)))as(Lp&Nl&Iz).
assert(Count:Ylc v hq=0).
{ unfold Ylc,Qbv.Y8;unfold Yj in C8;rewrite C8;reflexivity. }
rewrite Count in Nl.
exists(Yl0 v hq),0;split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[lia|intros i I;lia]]]].
- destruct(Pub Nz)as(logs&h0&Slot&Nonzero&High&H0&Fit&Data&_&_&_&Cells).
pose proof(YkrW O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends)be0 rcs skey fee j(YjFp O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)Early0(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends)out logs h0 P Out Slot H0 Fit Front BoRcs RowEnd Cells)as Carry.
destruct(Carry u Up)as(Ou&Su&_&Keep).
destruct(YjF5 u v out logs Ou Su Nonzero V)as(Lv&Mem&_).
destruct(All logs Lv)as(_&_&R).
destruct(R(credit_misses _(Cells _(or_intror(or_introl eq_refl))))(credit_misses _(Cells _(or_intror(or_intror(or_introl eq_refl))))))as(Lp&Nl&Iz).
assert(Ed:Yl0 v logs=Yl0 caller logs).
{ unfold Yl0,Qbv.Y8;rewrite Mem,(Keep _(or_introl eq_refl));reflexivity. }
assert(En:Ylc v logs=Ylc caller logs).
{ unfold Ylc,Qbv.Y8;rewrite Mem,(Keep _(or_intror(or_introl eq_refl)));reflexivity. }
rewrite Ed in Lp;rewrite En in Nl.
exists(Yl0 caller logs),(Ylc caller logs).
split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact(proj1(proj1(proj2(proj2 Data))))|]]]].
intros i I a.
destruct(Table Nz logs Slot)as(h1&H1& (LowD&EndD) &Rows).
assert(h1=hc)by(unfold Yn in H1,Hc;rewrite Hc in H1;now injection H1);subst h1.
assert(Ca:Qcra.credit_address O bs bo log caller rcs j a).
{ apply Cells;right;right;right;exists i;split;[exact I|left;reflexivity]. }
split.
+destruct Ca as[St|(Ha&_)];[left;split;[exact St|]|right;exact Ha].
unfold a;pose proof(w2n_lt logs);rewrite Yo by lia;lia.
+destruct(Rows i I)as(R1&R2);exists(Yp3 caller(Yl0 caller logs)i);split;[|exact(conj R1(conj R2(More Nz logs i Slot I)))].
unfold Yj;change((Yl0 caller logs+n2w(i*8))%w)with a.
rewrite(Qcra.YjFg O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z a(conj Inv(Hz Nz))Ca).
exact(Qbv.loaded_word _ _).
Qed.
End Source.
End Qdzo.
Module Qdzp.
Import Qcr5 Qcr7 Qcra Qau.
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
Import QZ QT QU Qan Qah QQ QbO Qai QJ Qb0 QaQ QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Qay QaE Qat Qau Qha QjQ QccS Qab QZQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH QaQ Qab Qd2f Qd2g Qaw Qd2h Qg2 QeY Qcso QvO Qzg Qzh Que QTR QHI QET QcF Qno QN Qae Qd2n QEB QcrP QdP7 QdT1 QdT4 QdT5 QdT6 QdT8.
Import Logic.FunctionalExtensionality.
Local Opaque evaluate guestAst Yi.
Import QdT9 Qdzo.
  Lemma Ylrk(Good:word 64->Prop)O ws item(bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee:word 64)jn(raw rdata stable sdata:word 64)rn rcap sn0 scap(packet del:word 64)input ctxt s0 k lower(caller cut u:S)(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yn caller hc ->Ya5 start ws ->YqG O ws item bs pl rows n bo arr tx log buf fence first ->YPB O item bs bo arr tx log msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del caller ->Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first caller -> (forall b len,Yhx bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx) ->w2n tx<=w2n packet ->YZ caller bs tx msg fence first(fun p l=>p=packet/\l=96) ->YdTu caller packet ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n raw+24<=w2n rdata ->w2n rdata+8*rcap<=w2n tx ->w2n raw+24<=w2n stable ->w2n stable+24<=w2n sdata ->3<=rcap ->3<=scap ->YU rdata(8*rcap)sdata(8*scap) ->rn=0 \/aligned 3 rdata ->good_rows(fun w=>row_below hc w/\Good w)caller rdata rn ->O rdata(8*rcap) ->w2n log+YP<=w2n rdata ->w2n(YD bs)+64<=w2n rdata -> (forall en,reached Yb3 caller(Yh guestFn_encode_receipt)en ->YjF9 en) -> (del=n2w 0 ->Yj caller packet 16=Word(n2w 0)) ->(del<>n2w 0 ->Yl3O caller packet) -> (del<>n2w 0 ->forall logs i,Yj caller packet 16=Word logs ->i<Ylc caller logs ->Good(Yp3 caller(Yl0 caller logs)i)) ->rows_state(fun w=>row_below hc w/\Good w)u raw stable.
Proof.
intros D start M0 Base Root U P Run Time Frame Ends Hc0 World Lay Stor Pk Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC RdO LogRd KeyRd Logs NoTable Table More.
refine(prefix_rows O ws item bs pl rows n bo arr tx log buf msg fence first Lay(proj1 World)be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller cut D M0 Base Root U P World Stor Pk Run Time u Frame ltac:(left;lia)(conj RCap SCap)Apart(fun w=>row_below hc w/\Good w)RowsC _ AlRd _).
- intros i I;pose proof(w2n_lt tx)as SmallT.
assert(Ei:w2n(rdata+n2w(8*i))%w=w2n rdata+8*i)by(apply Yo;lia).
split.
+exists rdata,(8*rcap);split;[exact RdO|split;[exact LogRd|split;[exact KeyRd|unfold YA;lia]]].
+intros b len(-> & [(c1&C1& ->)|(h1& ->)]);right.
*assert(c1<=48)by(cbn in C1;intuition lia).
rewrite Yo by(pose proof(w2n_lt arr);lia);lia.
*assert((if h1 then 8 else 0)<=8)by(destruct h1;lia).
rewrite Yo by lia;lia.
- intros z Inv Hz Az.
destruct(Ylrj O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller D M0 Base Root U P World Lay Stor Pk Ends Older2 After OwnO Sponge Front BoRcs ltac:(lia)Logs NoTable Table Good More hc z Hc0 Inv Hz Az)as(lp&c0&Lp&Nl&Iz&Small0&Cells).
pose proof(proj1(proj2(proj1(proj1 Inv))))as(hz&_&_&_&Hhz&_&_&_&_&_&_&_&_&_&_&_&_&_&_&BoundZ).
exists hz,lp,c0;split;[exact Hhz|split;[exact Lp|split;[exact Nl|split;[exact Iz|split;[exact Small0|]]]]].
intros i I a;destruct(Cells i I)as(Place&w&Hw&R1&R2&R3);split;[|exists w;exact(conj Hw(conj(conj R1 R2)R3))].
destruct Place as[(((b&len&Ob&_&_&Fit) &_) &Up)|Sc];[left|right;exact Sc].
split.
+pose proof(BoundZ b len Ob);fold a in Fit;destruct Fit;lia.
+intros b1 len1 I1;right;pose proof(Older2 b1 len1 I1);fold a in Up;lia.
Qed.
Theorem Ylrl(Good:word 64->Prop)input ctxt s0 k lower(caller cut u:S)bs pl rows n bo arr tx log buf msg fence first Private Inner c raw rdata rn rcap stable sdata sn scap rcs log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held(X:word 64->N->Prop) (packet stop:word 64)jn(hc:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yd0 caller ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yb3,caller)=(None,cut) ->lower<=clock cut ->Yl cut=Yl u -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t) ->Yn caller hc ->Ya caller(strlit "out")packet ->YY3 start caller bs pl rows n bo arr tx log buf msg fence first Private Inner ->YbD caller msg ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log1 buf1 dir floor msg1 fence1 first1 packet1 stop1 owns held caller ->3<=rcap ->3<=scap ->w2n raw+24<=w2n stable -> (forall b len,YhX raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n tx) ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YZ caller bs tx msg fence first X ->X packet(w2n stop-w2n packet) ->96<=w2n stop-w2n packet ->w2n tx<=w2n packet ->Ya caller(strlit "index")(n2w jn) ->Yj caller bo 32=Word rcs ->w2n bo+88<=w2n rcs ->w2n rcs+16*jn+24<=w2n raw ->w2n YG<=w2n bo ->w2n log+YP<=w2n rdata ->w2n(YD bs)+64<=w2n rdata ->YU rdata(8*rcap)sdata(8*scap) ->rn=0 \/aligned 3 rdata ->good_rows(fun w=>row_below hc w/\Good w)caller rdata rn ->Ykrw caller(fun _=>True) -> (Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)) -> (Yj caller packet 24<>Word(n2w 0) ->Yl3O caller packet) -> (Yj caller packet 24<>Word(n2w 0) ->forall logs i,Yj caller packet 16=Word logs ->i<Ylc caller logs ->Good(Yp3 caller(Yl0 caller logs)i)) ->rows_state(fun w=>row_below hc w/\Good w)u raw stable.
Proof.
intros D start Root U P Run Time Frame Ends Hc0 OutC(O&ws&item&be0&rcs0&skey&fee&j&raw1&rd&stb&sd&rn0&rc&sn0&sc&out&del&World&Lay&Stor&Pk&Gaps&Older&_)WarmC((_&hp&_&VA&_) & (Rt1&_) &_& (hp2&H2&OwnL) &_)RCap SCap Heads Vtx BoArr ArrTx RtX Res Size After Index Rcs BoRcs RowRaw Front LogRd KeyRd Apart AlRd RowsC Inputs NoTable Table More.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
pose proof VA as(Hh&_& (_&Sraw) & (_&Sstb) & ((Vr1&Vr2&Vr3) &PosR&SzR&HdR&EdR) & ((Vs1&Vs2&Vs3) &PosS&SzS&HdS&EdS) &_&_& (Low88&_) &_).
pose proof(proj1(proj2 Pk))as Own.
pose proof Own as(h&_&_&_&Hc&_&_&BsTx&TxF&FM&MF&Fh&_&_&_&_&_&_&_&Bounds).
pose proof(Yde caller hp h Hh Hc)as E0;subst h.
pose proof Stor as(_&Free&_& (((_&Tr) &_& (Wr1&Wr2&Wr3) &Pr&Zr&Hr&_) & ((_&Ts) &_& (Ws1&Ws2&Ws3) &Ps&Zs&Hs&_) &_) &_).
assert(raw1=raw)by(rewrite Sraw in Tr;congruence);subst raw1.
assert(stb=stable)by(rewrite Sstb in Ts;congruence);subst stb.
assert(rd=rdata)by(rewrite Vr1 in Wr1;congruence);subst rd.
assert(sd=sdata)by(rewrite Vs1 in Ws1;congruence);subst sd.
pose proof(w2n_lt hp)as Small.
assert(Cut:forall l m,Yhx bo rcs0 j raw rdata stable sdata rc sc l m ->w2n l+m<=w2n hp).
{ intros l m I;destruct(Free l m I)as((B&L&Ob&Fit) &_);pose proof(Bounds B L Ob);lia. }
assert(rc=rcap).
{ rewrite Vr3 in Wr3;assert(E:(n2w rcap:word 64)=n2w rc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut rdata(8*rc)ltac:(right;left;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
assert(sc=scap).
{ rewrite Vs3 in Ws3;assert(E:(n2w scap:word 64)=n2w sc)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
pose proof(Cut sdata(8*sc)ltac:(right;right;right;auto)).
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rc sc.
set(VL:=fun b len=>V b len \/(b=bo/\len=Ydk bo arr)).
assert(OwnV:YZ caller bs tx msg1 fence1 first1 VL).
{ refine(YdZ caller bs tx msg1 fence1 first1 owns VL _ Rt1);intros b len[I|I];[exact(OwnL b len(or_introl I))|exact(OwnL b len(or_intror(or_introl I)))]. }
assert(VLtx:forall b len,VL b len ->w2n b+len<=w2n tx).
{ intros b len[I|(-> & ->)];[exact(Vtx b len I)|unfold Ydk;lia]. }
pose proof(YH8 caller bs tx msg fence first O VL X(runtime_low caller bs tx msg fence first msg1 fence1 first1 O VL Own WarmC OwnV VLtx)RtX)as OwnAll.
set(O1:=fun b len=>O b len \/(VL b len \/X b len))in*.
assert(Inc:forall b len,O b len ->O1 b len)by(intros;now left).
pose proof(YjG2 O item bs bo arr tx log msg fence first be0 rcs0 skey fee j raw rdata stable sdata rn0 rcap sn0 scap out del O1 Inc caller Stor)as Stor1.
pose proof(layout_more O ws item bs pl rows n bo arr tx log buf fence first Lay O1 Inc)as Lay1.
pose proof(conj(proj1 Pk)(conj OwnAll(proj2(proj2 Pk))):Yn9 O1 ws item bs pl rows n bo arr tx log buf msg fence first caller)as Pk1.
  pose proof Stor1 as(_&_& (_&_&_&Index0& (Rcs1&_) &_) &_& (Out0&DelC&_) &_).
assert(rcs0=rcs)by(unfold Yj in Rcs,Rcs1;rewrite Rcs in Rcs1;now injection Rcs1);subst rcs0.
assert(out=packet)by(unfold Ya in Out0,OutC;rewrite OutC in Out0;now injection Out0);subst out.
assert(Ej:(n2w j:word 64)=n2w jn).
{ unfold Ya in Index,Index0;rewrite Index in Index0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>n2w 0 end))in Index0;exact(eq_sym Index0). }
pose proof(w2n_lt raw)as SmallRaw.
assert(TxP:w2n rdata+8*rcap<=w2n tx)by(apply Vtx;right;left;auto).
pose proof(storage_index O1 item bs bo arr tx log msg fence first be0 rcs skey fee j jn raw rdata stable sdata rn0 rcap sn0 scap packet del caller Ej ltac:(lia)Stor1)as Stor2.
assert(Older2:forall b len,Yhx bo rcs jn raw rdata stable sdata rcap scap b len ->w2n b+len<=w2n tx)by(intros b len I;apply Older;rewrite(prefix_writes_index bo rcs j jn raw rdata stable sdata rcap scap Ej);exact I).
assert(OwnO:YZ caller bs tx msg fence first(fun p l=>p=packet/\l=96)).
{ refine(runtime_within caller bs tx msg fence first X _ RtX _);intros b len(-> & ->);split;[lia|].
exists packet,(w2n stop-w2n packet);split;[exact Res|split;[exact(N.le_refl _)|lia]]. }
assert(rn0=rn).
{ rewrite Vr2 in Wr2;assert(E:(n2w rn:word 64)=n2w rn0)by congruence;apply(f_equal w2n)in E;rewrite !w2n_n2w in E.
rewrite !N.mod_small in E by(change(dimword 64)with 18446744073709551616 in*;lia);congruence. }
subst rn0.
destruct Inputs as(o&Oo&_&Sponge&Logs).
assert(o=packet)by(unfold Ya in Oo,OutC;rewrite OutC in Oo;now injection Oo);subst o.
exact(Ylrk Good O1 ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee jn raw rdata stable sdata rn rcap sn0 scap packet del input ctxt s0 k lower caller cut u hc D M0 Base Root U P Run Time Frame Ends Hc0 World Lay1 Stor2 Pk1 Older2 After OwnO Sponge Front BoRcs RowRaw HdR TxP Heads HdS RCap SCap Apart AlRd RowsC ltac:(right;left;left;right;left;auto)LogRd KeyRd(fun en Re=>Logs Logic.I en Re) (fun Z=>NoTable(eq_trans DelC(f_equal Word Z)))(fun Nz=>Table(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))(fun Nz=>More(fun Eq=>Nz ltac:(rewrite DelC in Eq;now injection Eq)))).
Qed.
End Qdzp.
Module Qdzq.
Import QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE Qbv QXq QLt.
Import QYk Q6v.
Import Qqx QrH QQy QA8 QRy QBi QAj Q6M QS1 Q2Q Q2P QuX QZa Qci0 Qtf QN3 Q9x QcnW Qcnh QUD Qsf Q3J Qcj1 Qciz QTu QXg Q29 QL9 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ QeB.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qma QQ Qaf QJ QN QEx Qau Qar Qbk Qiq QZ Qaa Qat QG QY Qae Qai QaT Qa8 Quo QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qc3I Qcb Qpb Qcni Q1U.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcpi Q4H Qd2k QdBm QdBv QdBz QdC0 QLt Qtf QZ Qaa Qar.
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
Import QVS QXX.
Import QXE.
Import QWD QVE Qbv QXq QLt.
Import QYk Q6v.
Import Qqx QrH QQy QA8 QRy QBi QAj Q6M QS1 Q2Q Q2P QZa Qci0 Qtf QN3 Q9x QcnW Qcnh Q3J Qciz QTu QXg Q29 Q3w.
Import QfA Qeg QaN Qc4 Qbt Qd1 ProtectedGlobal QaX Qa4 QgU Qiy Qid Qiu QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ QeB.
Import QYx Qew QY3.
Import QZk.
Import QZu QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdz QeO QdT Qlj QaP QT Qag QU Qma QQ Qaf QJ QN QEx Qau Qar Qbk Qiq QZ Qaa Qat QG QY Qae Qai QaT Qa8 Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb Qpb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Qcpp Q1U Qcj3 Qcpv Qcni Qcj1 QuX QL9 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qsf QQ1 QzZ QqC Qb2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qrv QET Q4H Qd2k Q8B QdBm QdBv QdBz QdC0 Qcra Qau.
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
Import QZ QT Qag QU Qah QQ QbO Qac Qai Qaf QJ QY QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qa8 QaN QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb QcmS QaN Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF Qbv QN Qew Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso QcqZ Q6d Qcs7 QaT Qcs3 Qcs6 Qa4 Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu Qaa Q9G QQ QOk QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import Qew Qat QfA QT QU Qai QJ Qab Qqx QrH QQy QA8 QRy QBi QN Qau QG QAj Qae QIH QJd QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE Qbv QXq Qa7 QL9 Qdr QE3 QVS QUD QXX Qbk QaT QYk QUE QPq Qtm Qh6 QrH Qag Qaf QY QI2 QS1 Q4U QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QcqZ QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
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
Import QZ QT Qag QU Qcb Quo Qma QqC QQ Qai Qaf QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qlj Qau Qa7 Qar QZ QaP Qgl QaN QY QJ Qab Qa4 QQ Qac Qak Qw9 QiG QzE Qaf.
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
Import Parameters.
Import SourceSemantics.
Import QZ QaN QQ QbO Qbt Qac QJ Qa4 QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qew Qah QuX Qm9 QI2 QXZ QMq Qa8 Qag Qb2 Qcri QIC QVG Qcrg QDa Qgs Qd1 Qaa QOk QPr Qcrt QcsA Qcrs QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import SourceSemantics Parameters.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QZ QaN Qb2 Qcb QcU Qak Qa4 Qbt QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv Qah Qac QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh QET Qlj QFD Qpb Qd3a QdBm QdBv QdBz QdC0 QdC1 QdFV QdFd QdFY Qd2b Qd9D Qd2n Qd3d.
Local Opaque evaluate Yi guestAst.
Import QcqZ QDb Qd7x Qd8z QdT1 QdTB QdPD QdP7 QdT4 QdT5 QdTD QdTE QdT9 QdSh QdTA.
Local Opaque evaluate Yi guestAst.
Import Qcr7 Qcr5 Qq4 QdzP QdzY Qdzf QdzL Qdzi Qdzc Qdzm.
Local Opaque evaluate Yi guestAst.
Import QdTF Qdzp Qdzn.
Local Opaque evaluate Yi guestAst.
  Local Example body_keeps_buffer:keeps_key Ybt YhK Yag=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylrm input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=low+1 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YkX start bo pl bs cell ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs cell ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached QG.entry_call start Yag en ->evaluate(Yag,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs en ->YjiK en fin rv lower site ls mid val caller z u mark ->YbO start lower ->Yg8 start lower ->Yfx start(lower+1) ->Yot start ->vectors_at_entries start(low+1+1) ->cache_clear_returns start(low+1+1) ->YlrB start low ->YlrJ start(low+6) ->forall last,reached QG.entry_call start YDc mark ->evaluate(YDc,mark)=(Some(panSem.Return rv),last) ->Yl fin=Yl last ->count_state start fin bo arr pl rows n bs cell -> (YNK en bo bs arr ->YjLE start en caller u bs pl rows n bo arr) ->loop_writes start lower en caller bo arr pl rows n bs cell raw stable rcs -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->Yl3f start low ->message_rows start low ->Yks4 start low ->Yl3i start(low+13) -> (forall caller,reached QG.entry_call start Yd0 caller ->Ykrw caller(fun _=>True)) ->YvI start bo arr pl rows n bs cell raw stable rcs fin ->block_rows raw stable en ->YYH bo arr bs cell raw en ->YYH bo arr bs cell raw fin.
Proof.
intros D start lower U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Seeds Prior Returns Meter Vectors Clears Records Named last ToAfter After Same StateF Scans Writes Ends Kept Rows0 None0 Returned Callers LoopF RowsE(h0&buf0&d0&m0&cp0&H0&_&Kb0&Words0&Fit0&_&Hd0&Ed0&Recs0&Apart0&Clear0&Region0&Cache0).
destruct(Ylri input ctxt s0 k low bo arr pl rows n bs cell first rcs raw stable en fin rv site ls mid val caller z u mark d0 m0 cp0 buf0 D U P Places Rb Cat Raw St Cell Root Tx Cut State StateE Path Seeds Prior Returns Meter Vectors Clears Records Named last ToAfter After Same StateF Scans Writes Ends Kept Words0 Fit0 Hd0 Kb0 ltac:(intros h9 P9;assert(h9=h0)by(unfold Yn in P9,H0;rewrite H0 in P9;now injection P9);subst h9;exact(conj Recs0(conj Region0 Cache0)))Apart0 Clear0)as(packet0&ValP&RecC&MemO&Lists).
set(Old:=YOi en d0 m0)in*;set(Nw:=Ylrd caller packet0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Path as(_&Seen&Enter&Body&_&Name&Visit&_).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
destruct Lists as(tx&rdata&rn&rcap&sdata&sn&scap&log1&buf&dir1&floor1&msg1&fence1&first1&packet1&stop1&owns1&held&rdata1&rn1&rcap1&sdata1&sn1&scap1&cut&top&Pt& (RCap&SCap) &VecE&World& (LogBo&Heads0&BoArr&ArrTx&KeyBo&HRaw&Front) &Vtx&Run&Frame&Tc&New&PtF&Lim&Rise&DataF&ClearF&RegionF&CacheF&TxTop&KbE&BufTx&NwFit&MemOF&MemNF&ApartF).
destruct New as(topU&PU&_&_& ((R1&R2&R3) &RPos&RSz&RHd&REd&RCapU) & ((S1&S2&S3) &SPos&SSz&SHd&SEd&_)).
pose proof(Rise topU PU)as RiseU.
pose proof(proj1 World)as ReadyC.
set(V1:=YhX raw rdata1 rcap1 stable sdata1 scap1)in*.
assert(HdRS:w2n raw+24<=w2n rdata/\w2n rdata+8*rcap<=w2n tx/\w2n sdata+8*scap<=w2n tx).
{ pose proof(Vtx rdata(8*rcap)(or_intror(or_introl(conj eq_refl eq_refl))));pose proof(Vtx sdata(8*scap)(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));destruct VecE as(? &_&_&_& (_&_&_& ? &_) &_);auto. }
destruct HdRS as(HdR&EdR&EdS).
  pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Enter]).
destruct(YyV _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(packet&Ev&_);assert(packet=packet0)by(rewrite Ev in ValP;now injection ValP);subst packet0;subst val.
pose proof(Ends _ _ _ _ Msg Body)as Tmid.
assert(EndsL:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t)by(intros p s r t A1 A2;pose proof(Ends p s r t A1 A2);unfold lower;lia).
pose proof Visit as Visit1;rewrite Name in Visit1.
pose proof Cont as Cont1;rewrite Name in Cont1.
destruct(Returned first en site mid ls packet bo arr pl rows n bs cell raw stable rcs Places Rb Cat Raw St Cell Root State(YjzY _ _ _ _ _ _ _ _ _ _ _ _ StateE)Seen Enter Body Visit1 ltac:(lia))as(tx3&log3&buf3&dir3&floor3&msg3&fence3&first3&stop3&j3&rd3&sd3&rc3&sc3&Inputs).
rewrite<-Name in Inputs.
destruct Inputs as((_&_&Own3&_&_&Warm3) &_&_&_&_&_&Arch3&_&_&Pt3&_&_&_&Lg3&_&_&_&_&_&_&_&_&_&_&_&Room3&Size3).
assert(tx3=tx)by(unfold Yn in Pt,Pt3;rewrite Pt in Pt3;now injection Pt3);subst tx3.
pose proof World as(_&_&_&_& (Jc&_) &_).
assert(log3=log1).
{ rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "journal")Ydu Yag=true)Visit)),Lg3 in Jc;now injection Jc. }
subst log3.
  destruct RowsE as(he&d&nn&cc&d2&n2&c2&He&LimE&WR&PosR&FitR&HdR0&EdR0&AlR&GoodE&WS&HdS0&EdS0&ApartE).
assert(he=tx)by(unfold Yn in He,Pt;rewrite Pt in He;now injection He);subst he.
pose proof VecE as(hE&_& (_&SlE40) & (_&SlE72) & (VWr&_&FRn&_& (EdR1&_)) & (VWs&_&_&_& (EdS1&_))).
destruct(words_same en raw d nn cc rdata rn rcap WR VWr ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same en stable d2 n2 c2 sdata sn scap WS VWs ltac:(lia)ltac:(lia))as(-> & ->).
assert(nn=rn).
{ destruct WR as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same nn rn Q2 ltac:(lia)ltac:(lia)). }
subst nn.
pose proof State as(((CatEn&_) &_) &_).
pose proof CatEn as(_& (idx9&h9&key9&log9&bs9&tab9&_&_&_&_&_&_&_&_&Fields9&_) &_).
assert(BoSite:FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YnT Yag=true)Seen));exact(proj1 Fields9). }
destruct(Kept site ls mid packet en first bo raw rdata rn rcap stable sdata sn scap rcs RSite Enter Body ltac:(lia)Cont1 Root Seen Rb BoSite Cell SlE40 SlE72 VWr VWs ltac:(lia)ltac:(lia))as(SameM&jn&Ix&RowRaw&BoRcs).
pose proof ReadyC as(_&hC&LimC& (HcC&_) &_&RcsC).
pose proof Own3 as(ho&_&_&_&Ho&_&_&_&TxF3&FM3&MF3&FH3&_).
assert(ho=hC)by(unfold Yn in Ho,HcC;rewrite Ho in HcC;now injection HcC);subst ho.
assert(MemC:forall a,memory caller a=memory mid a)by(intro a;rewrite Name;reflexivity).
assert(h0=tx)by(unfold Yn in H0,Pt;rewrite Pt in H0;now injection H0);subst h0.
assert(buf0=buf)by(rewrite Kb0 in KbE;now injection KbE);subst buf0.
assert(Ed0':w2n d0+8*cp0<=w2n tx)by exact Ed0.
destruct(words_same en raw d0 m0 cp0 rdata rn rcap Words0 VWr ltac:(lia)ltac:(lia))as(-> & ->).
assert(m0=rn).
{ destruct Words0 as(_&Q1&_);destruct VWr as(_&Q2&_);unfold Yj in Q1,Q2;rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same m0 rn Q2 ltac:(lia)ltac:(lia)). }
subst m0.
set(Good:=fun w=>Old w 40 \/Nw w 40).
assert(GoodC:good_rows(fun w=>row_below hC w/\Good w)caller rdata rn).
{ intros i I;destruct(GoodE i I)as(w&Hw&Bw);exists w;split;[|split;[refine(row_below_up tx hC w _ Bw);lia|left;split;[reflexivity|exists i;exact(conj I Hw)]]].
unfold Yj in*;rewrite MemC,(SameM rdata(8*rcap)(rdata+n2w(8*i))%w).
- exact Hw.
- right;left;split;reflexivity.
- pose proof(w2n_lt tx);unfold YA;rewrite Yo by lia;lia. }
assert(OutC:Ya caller(strlit "out")packet).
{ rewrite Name;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]. }
assert(IxC:Ya caller(strlit "index")(n2w jn)).
{ rewrite Name;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact Ix]. }
assert(NoT:Yj caller packet 24=Word(n2w 0) ->Yj caller packet 16=Word(n2w 0)).
{ unfold Yj;rewrite !MemC;exact(None0 site ls mid packet RSite Enter Body ltac:(lia)). }
assert(Tab:Yj caller packet 24<>Word(n2w 0) ->Yl3O caller packet).
{ rewrite Name;intro Nz;exact(Rows0 site ls mid packet RSite Enter Body ltac:(lia)Nz). }
assert(Avoid:Yjof(fun _ _=>False)(fun _=>False)bo rcs j3 raw rd3 stable sd3 rc3 sc3).
{ intros b len[[]|(q& [] &_)]. }
assert(RowsU:rows_state(fun w=>row_below hC w/\Good w)u raw stable).
{ refine(Ylrl Good input ctxt s0 k lower caller cut u bs pl rows n bo arr tx log1 buf3 msg3 fence3 first3 _ _ cell raw rdata rn rcap stable sdata sn scap rcs log1 buf dir1 floor1 msg1 fence1 first1 packet1 stop1 owns1 held _ packet stop3 jn hC D Cont U P Run ltac:(lia)Frame EndsL HcC OutC(Arch3 _ _ Avoid)Warm3 World RCap SCap Heads0 Vtx BoArr ArrTx Own3(or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)IxC RcsC BoRcs RowRaw Front ltac:(lia)ltac:(lia)ApartE AlR GoodC(Callers caller Cont)NoT Tab _).
intros Nz logs i Slot I;right;split;[exact Nz|exists logs;split;[exact Slot|split;[reflexivity|exists i;exact(conj I eq_refl)]]]. }
destruct RowsU as((hU&dU&nU&cU&HU&_&LU&WU&PU0&FU&HdU&EdU&AlU&GoodU) &ApartU).
assert(hU=topU)by(unfold Yn in HU,PU;rewrite HU in PU;now injection PU);subst hU.
destruct(words_same u raw dU nU cU rdata1 rn1 rcap1 WU(conj R1(conj R2 R3))ltac:(lia)ltac:(lia))as(-> & ->).
pose proof(Yj9y caller cut u(proj1 Mc)Run Frame hC topU HcC LimC PU)as RiseP.
assert(KF:forall(l:word 64)len o,V1 l len ->o+8<=len ->w2n l+len<=w2n topU ->memory fin(l+n2w o)%w=memory u(l+n2w o)%w).
{ intros l len o J O1 O2;pose proof(w2n_lt topU);apply(DataF l len _ J);unfold YA;rewrite Yo by lia;lia. }
assert(WF:Ye4 fin raw rdata1 nU rcap1).
{ destruct WU as(Q1&Q2&Q3);unfold Ye4,Yj in*.
rewrite(KF raw 24 0),(KF raw 24 8),(KF raw 24 16)by(first[left;split;reflexivity|lia]);auto. }
assert(WFs:Ye4 fin stable sdata1 sn1 scap1).
{ unfold Ye4,Yj in*;rewrite(KF stable 24 0),(KF stable 24 8),(KF stable 24 16)by(first[right;right;left;split;reflexivity|lia]);auto. }
  assert(From:forall b len,YOi fin rdata1 nU b len ->len=40/\(Old b len \/Nw b len)).
{ intros b len(-> &i&I&Cb);split;[reflexivity|].
destruct(GoodU i I)as(w&Hw&_&Gw).
unfold Yj in Cb,Hw;rewrite(KF rdata1(8*rcap1)(8*i))in Cb by(first[right;left;split;reflexivity|lia]).
rewrite Hw in Cb;apply(f_equal(fun o:word_lab 64=>match o with Word x=>x end))in Cb;subst w;exact Gw. }
  assert(AreaF:forall l k9,YpN fin bo l k9 ->V1 l k9).
{ pose proof LoopF as((rdF&rnF&rcF&sdF&snF&scF&_&_&ReadyF) &_).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ReadyF)as VecF.
pose proof VecF as(hF&PF&_&_& (WrF&_&_&_& (ErF&_)) & (WsF&_&_&_& (EsF&_))).
assert(hF=top)by(unfold Yn in PF,PtF;rewrite PtF in PF;now injection PF);subst hF.
destruct(words_same fin raw rdata1 nU rcap1 rdF rnF rcF WF WrF ltac:(lia)ltac:(lia))as(-> & ->).
destruct(words_same fin stable sdata1 sn1 scap1 sdF snF scF WFs WsF ltac:(lia)ltac:(lia))as(-> & ->).
intros l k9 J;exact(proj1(Ypb _ _ _ _ _ _ _ _ _ _ l k9 VecF)J). }
assert(Place:forall b len,YOi fin rdata1 nU b len ->w2n arr+128<=w2n b/\w2n buf+64<=w2n b/\w2n b+len<=w2n top).
{ intros b len I;destruct(From b len I)as(_& [J|J]).
- destruct(Recs0 b len J)as(G1&G2&G3&_);clear - G1 G2 G3 TxTop;lia.
- destruct(NwFit b len J)as(G1&G2);clear - G1 G2 ArrTx BufTx;lia. }
assert(InW:forall b len,YOi fin rdata1 nU b len ->((YhX raw rdata rcap stable sdata scap b len \/(Old b len \/Nw b len)) \/V1 b len) /\w2n arr+128<=w2n b)by(intros b len I;split;[left;right;exact(proj2(From b len I))|exact(proj1(Place b len I))]).
exists top,buf,rdata1,nU,rcap1.
split;[exact PtF|split;[exact Lim|split;[|split;[exact WF|split;[exact FU|split;[clear - HRaw;lia|split;[exact HdU|split;[lia|]]]]]]]].
{ exact(eq_trans(Yap _ _(proj1 builder_key_checks)(Yag,en)(YJ _ _(proj1 M)_ _ Root)body_keeps_buffer _ _ Tx)KbE). }
split;[|split;[|split;[|split]]].
- intros b len I;destruct(Place b len I)as(G1&G2&G3);split;[exact G1|split;[exact G2|split;[exact G3|]]].
destruct(From b len I)as(-> &J);pose proof(w2n_lt top)as SmallT.
assert(Cw:YA b 40(b+n2w 16)%w)by(unfold YA;rewrite Yo by(clear - G3 SmallT;lia);clear;lia).
unfold few_topics,Qbv.Y8;destruct J as[J|J].
+rewrite(MemOF b 40 _ J Cw);exact(proj2(proj2(proj2(Recs0 b 40 J)))).
+rewrite(MemNF b 40 _ J Cw);destruct J as(Nz&logs&Slot& (_&i&Ii& ->)).
destruct(RecC Nz logs Slot)as(msg9&s9&b9&t9&f9&i9&_&_&_&_&_&_&Few9);exact(Few9 i Ii).
- intros b len l k9 I J;exact(ApartF b len l k9(proj2(From b len I))(AreaF l k9 J)).
- intros hz Pz _.
refine(Yjyk _ _ fin bs arr hz Pz _ _ ClearF).
+intros b len[(J&Hi)|J];left;[exact(conj(or_intror(AreaF b len J))Hi)|exact(InW b len J)].
+destruct StateF as(((_&_&_&Seed&_) &_) &_);eexists;exact Seed.
- exact(YlqY fin top bs bo arr cell _ _ InW RegionF).
- intros w it Wt b len Sg Hb p k9 J;exact(CacheF w it Wt b len Sg Hb p k9(InW p k9 J)).
Qed.
End Qdzq.
Module Qdzr.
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
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC Qlj Qa7 Qw9 QiG QzE Q1Q Qh6 Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq QcH Qaec Qof QgU Qdu QbBM QahO Qagm ProtectedGlobal Qcrw QT Qah QQ QbO Qai QJ QN QG Qa4 QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq4 QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qcsv Qd8w Qd8z Qd93 Qd0g.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QqC QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qlj Qau Qa7 QaP QaN QJ Qab Qa4 QQ Qw9 QiG QzE.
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
Import QaN QQ QbO QJ Qa4 QN QG Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qaw Qah QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import QG QN Qai QQ QaN QcU Qa4 QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw Qah QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qlj QFD Qpb QkH QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBM QdBb QdT2 QdT1 Qd94 QdBc QdBA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QqC QQ Qai QJ QN Qau QG.
Import HostMemory.
Import Qlj Qau Qa7 QaP QaN QJ Qab Qa4 QQ Qw9 QiG QzE.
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
Import QaN QQ QbO QJ Qa4 QN QG Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qaw Qah QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import QG QN Qai QQ QaN QcU Qa4 QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw Qah QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qlj QFD Qpb QkH QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd94.
Local Opaque evaluate Yi guestAst.
Import QdC1 QdEV Qd3d Qd3a QdEf QqC QcH Qb6 QcN IRBackCapBuilderShift Qgr QdSh QdzH QdTA QdzI QdzJ QdTD QdTE QdTB QdPD QdP7 QdPF QdOt QdTH QdTI QdTK QdSa QdSi QdT0 QxI QcO.
Local Opaque evaluate Yi guestAst.
  Lemma cuts_up(start:S)lo hi:lo<=hi ->YC QG.entry_call start lo ->YB QG.entry_call start lo ->YC QG.entry_call start hi/\YB QG.entry_call start hi.
Proof.
intros Le U P;replace hi with(lo+(hi-lo))by lia;generalize(hi-lo)as d;clear Le.
induction d as[|d IH]using N.peano_ind;[rewrite N.add_0_r;exact(conj U P)|].
destruct IH as(U1&P1);replace(lo+N.succ d)with(lo+d+1)by lia;exact(Ycn _ _ _ U1 P1).
Qed.
Lemma fresh_rows bo arr raw stable(t:S):Yl3x bo arr raw stable t ->block_rows raw stable t.
Proof.
intros(rdata&sdata& (hp&H&_&_& (WR&_&_&HdR& (EdR&Lim)) & (WS&_&_&HdS& (EdS&_))) &Ra&As).
exists hp,rdata,0,16,sdata,0,16.
split;[exact H|split;[exact Lim|split;[exact WR|split;[lia|split;[lia|split;[exact HdR|split;[exact EdR|split;[split;[left;reflexivity|split;[lia|exists 4;reflexivity]]|split;[|split;[exact WS|split;[exact HdS|split;[exact EdS|]]]]]]]]]]]].
- intros i I;exfalso;lia.
- left;lia.
Qed.
  Definition rows_ready(start:S)(low:N):= (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) /\ Yl3f start low/\message_rows start low/\Yks4 start low/\Yl3i start(low+13) /\ (forall caller,reached QG.entry_call start Yd0 caller ->Ykrw caller(fun _=>True)).
Theorem rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yg8 start(high+1) ->Yfx start(high+1) ->Y4Y start(high+1) ->Yjk9 start(high+1) ->rows_ready start high ->Yl2P start bo arr pl rows n bs c raw stable rcs ->Yl3u start(high+1)bo arr pl rows n bs c raw stable rcs(block_rows raw stable).
Proof.
intros D start U P Seeds Prior Txs Scans Writes(Ends&Kept&Rows0&None0&Returned&Callers) (Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YHz start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top _ H T Span _ _ _ Keep _ Vs Rs.
destruct(Yk60 start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s Vs)as(_&_&_&_&BsLow&_).
destruct Vs as(_& ((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_)).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
refine(block_rows_framed raw stable s t hp top H T Span _ Rs).
intros a La Ea;apply Keep;[destruct La;lia|exact Ea|right;destruct La;lia].
- intros h t Rh Run Rt Tt _.
exact(fresh_rows bo arr raw stable t(Yl43 input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)).
- intros u v rv Ru Run Tv(Cu&Lu)Ys(Cv&_).
destruct(YjiL start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(rows_through_step input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path _ Ends Kept Rows0 None0 Returned Callers Ys).
refine(transaction_lists input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark la D U1 P1(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Cv Lu Path ToAfter After Same _ _).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjzY _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjzY _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
Theorem rows_ready_holds input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YIE start ->low+16<=clock start ->YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->rows_ready start low.
Proof.
set(lower:=low)in*;intros D start Meter Runs High U P Ends.
assert(Bound:lower<=clock start)by lia.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbO start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwP input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjwv input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5x start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yiv _ _ Setters) (YmU start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjkX input ctxt s0 k(lower+1)D U P Seeds(Yjzp start _(Yjzq input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjkB input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk33 input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
split;[exact Ends|split;[|split;[|split;[|split]]]].
- exact(Yl3g input ctxt s0 k lower D Meter U P Vectors Clears).
- exact(Yl3c input ctxt s0 k D Meter Runs lower Bound U P).
- exact(Yks6 input ctxt s0 k D Meter Runs lower Bound U P).
- replace(lower+13)with(lower+7+6)by lia.
destruct(cuts_up start(lower+1)(lower+7+1)ltac:(lia)U P)as(U8&P8).
destruct(cuts_up start(lower+1)(lower+7+1+1)ltac:(lia)U P)as(U9&P9).
destruct(proj2 Meter(lower+7)U8 P8)as((_&Facts7) &_);destruct(Facts7 ltac:(lia))as((Seeds7& (_&_&Rest7&_) &_) &Setters7&Auth7&_).
destruct(Runs(lower+7+1)ltac:(lia)U9 P9)as(Txs7&_).
exact(Yl3j input ctxt s0 k(lower+7)D U8 P8(Yiv _ _ Setters7)Seeds7 Rest7(Y96 start(lower+7+1)Meter) (proj1 Meter _ U9 P9) (YmU start(lower+7)(lower+7+1)ltac:(lia)Auth7)Txs7).
- refine(YksB input ctxt s0 k lower D _ U P(Ykrb input ctxt s0 k D Meter Runs lower Bound U P)(Yks6 input ctxt s0 k D Meter Runs lower Bound U P)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Theorem exit_facts_at input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YIE start ->low+17<=clock start ->YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->YlqV start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk33 input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl49 input ctxt s0 k(low+1)(fun _ _ _ _ _ _ _ raw stable _=>block_rows raw stable)D U P Seeds Rest Txs Scans Writes(fun bo arr pl rows n bs c raw stable rcs At=>rows_carried input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready At)b last Rb Rl Tl)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows).
assert(Log:exists data m cap,m<=8388608/\Yl2i last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy) &_).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_&_& (_&Slot) &_).
destruct Rdy as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(block_rows_log last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data&m&cap&Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart Log))))))))).
Qed.
  Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>YgB 17 s0 k ->YlqV(set_clock k s0)(1+1)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)by(intros p s r t A Q;exact(YkjL 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End Qdzr.
Module Qdzs.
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
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC Qlj Qa7 Qw9 QiG QzE Q1Q Qh6 Qtm QVF QDb Qns Qqx Qlz Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu QbBM QahO ProtectedGlobal Qcrw QT Qah QQ QbO Qai QJ QN QG Qae QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq4 QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qcsv Qd8w Qd8z Qd93 Qd0g.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QqC QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qlj Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG QzE.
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
Import QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qlz Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import QG QN Qai QQ QaN QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv Qah QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qlj QFD Qpb QkH QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBM QdBb QdT2 QdT1 Qd94 QdBc QdBA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QqC QQ Qai QJ QN Qau QG Qae.
Import HostMemory.
Import Qlj Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG QzE.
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
Import QaN QQ QbO QJ QN QG Q1Q Qh6 Qtm QVF QDb QPq Qns Qqx Qlz Qmi QrH Qrv QzZ Qsf Qah QuX Qm9 QI2 QXZ QMq Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV QkH.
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
Import QG QN Qai QQ QaN QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv Qah QcvD QcvE QAv QIC QUE Qh6 Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qlj QFD Qpb QkH QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qi6 Qd9G Qd9H QUF Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd94.
Local Opaque evaluate Yi guestAst.
Import QdC1 QdEV Qd3d Qd3a QdEf QqC IRBackCapBuilderShift Qgr QdSh QdzH QdTA QdzI QdzJ QdTD QdTE QdTB QdPD QdP7 QdPF QdOt QdTH QdTI QdTK QdSa QdSi QdT0.
Local Opaque evaluate Yi guestAst.
Import QdBv QdzY QdzL Qdzc Qdzn Qdzq Qdzr.
Local Opaque evaluate Yi guestAst.
  Definition records_ready(start:S)(low:N):=Yot start/\vectors_at_entries start(low+1+1) /\cache_clear_returns start(low+1+1) /\YlrB start low/\YlrJ start(low+6).
Theorem Ylrn input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YIE start ->low+16<=clock start ->YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+16<=clock t) ->records_ready start low.
Proof.
set(lower:=low)in*;intros D start Meter Runs High U P Ends.
assert(Bound:lower<=clock start)by lia.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbO start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YwP input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjwv input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Y5x start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yiv _ _ Setters) (YmU start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
pose proof(YjkX input ctxt s0 k(lower+1)D U P Seeds(Yjzp start _(Yjzq input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjkB input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk33 input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
split;[exact Meter|split;[exact Vectors|split;[exact Clears|split]]].
- exact(YlrD input ctxt s0 k D Meter Runs lower Bound U P).
- destruct(Ycn _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter(lower+1)U1 P1)as((_&Facts1) &_);destruct(Facts1 ltac:(lia))as(_&Setters1&_).
destruct(Runs(lower+1)ltac:(lia)U1 P1)as(Txs1&_).
exact(YlrK input ctxt s0 k lower D U P Setters1 Seeds Rest(Y96 start(lower+1)Meter) (proj1 Meter _ U1 P1) (YmU start lower(lower+1)ltac:(lia)Auth)Txs1).
Qed.
Lemma Ylro start bo arr pl rows n bs c raw stable rcs(t:S):w2n bo+88<=w2n raw ->Yl3x bo arr raw stable t ->YvI start bo arr pl rows n bs c raw stable rcs t -> (exists area,Yiu t(Yc0 area)) ->YYH bo arr bs c raw t.
Proof.
intros Lo(rd0&sd0& (h0&H0&_&_& (W0&_&Fit0&Hd0&Ed0&Lim0) &_) &_) ((rd&rn&rc&sd&sn&sc&_&_& (_&hp&_& (Hp&_&_&_&_&_&_&_&Region&Cache) &_)) &Clear&buf&Kb&_)Seed.
assert(hp=h0)by(unfold Yn in Hp,H0;rewrite Hp in H0;now injection H0);subst hp.
assert(No:forall b len,~YOi t rd0 0 b len)by(intros b len(_&i&I&_);clear - I;lia).
exists h0,buf,rd0,0,16.
split;[exact H0|split;[exact Lim0|split;[exact Kb|split;[exact W0|split;[lia|split;[lia|split;[exact Hd0|split;[exact Ed0|]]]]]]]].
split;[intros b len I;destruct(No b len I)|split;[intros b len l k I;destruct(No b len I)|split;[|split]]].
- intros hz Pz Az;refine(Yjyk _ _ t bs arr hz Pz _ Seed(Clear hz Pz Az)).
intros b len[J|J];[left;exact J|destruct(No b len J)].
- exact(YlqY t h0 bs bo arr c _ _(fun b len J=>False_ind _(No b len J))Region).
- intros w it _ b len _ _ p k J;destruct(No p k J).
Qed.
Lemma Ylrp raw stable(s:S):block_rows raw stable s ->QdTF.block_rows raw stable s.
Proof.
intros(hp&d&n&c&d2&n2&c2&H&Lim&Words&Pos&Fit&Hd&Ed& (Al&_) &Rest).
exists hp,d,n,c,d2,n2,c2;exact(conj H(conj Lim(conj Words(conj Pos(conj Fit(conj Hd(conj Ed(conj Al Rest)))))))).
Qed.
Theorem Ylrq input ctxt s0 k high bo arr pl rows n bs c raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yg8 start(high+1) ->Yfx start(high+1) ->Y4Y start(high+1) ->Yjk9 start(high+1) ->rows_ready start high ->records_ready start high ->Yl2P start bo arr pl rows n bs c raw stable rcs ->Yl3u start(high+1)bo arr pl rows n bs c raw stable rcs(fun s=>block_rows raw stable s/\YYH bo arr bs c raw s).
Proof.
intros D start U P Seeds Prior Txs Scans Writes Ready(Meter&Vectors&Clears&Records&Named)At.
pose proof(rows_carried input ctxt s0 k high bo arr pl rows n bs c raw stable rcs D U P Seeds Prior Txs Scans Writes Ready At)as(FrameR&EmptyR&StepR).
destruct Ready as(Ends&Kept&Rows0&None0&Returned&Callers).
destruct At as(Places&first&Rb&Cat&Praw&Pstable&Prcs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof Places as(b0&_&_&_&_&_&_&_&KeyLo&BoLo).
assert(Tplaces:YHz start bo arr pl rows n bs c)by exact(conj Places(ex_intro _ first(conj Rb Cat))).
split;[|split].
- intros s t hp top Ms H T Span Al Dom Byte Keep Keys Vs(Rs&Ks);split.
+exact(FrameR s t hp top Ms H T Span Al Dom Byte Keep Keys Vs Rs).
+exact(YlqZ start bo arr pl rows n bs c raw stable rcs BoLo KeyLo s t hp top Ms H T Span Al Dom Byte Keep Keys Vs Ks).
- intros h t Rh Run Rt Tt Vt;split;[exact(EmptyR h t Rh Run Rt Tt Vt)|].
destruct Vt as(Ct&Lt).
assert(RawHi:w2n bo+88<=w2n raw).
{ pose proof Lt as((rdata&rn&rcap&sdata&sn&scap&_&_& (_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_)) &_).
exact(Hi raw 24(or_introl(conj eq_refl eq_refl))). }
refine(Ylro start bo arr pl rows n bs c raw stable rcs t RawHi(Yl43 input ctxt s0 k high D U P Seeds bo arr pl rows n bs c raw stable rcs first h t Places Rb Cat Praw Pstable Prcs Rh Run Rt Tt)Lt _).
destruct Ct as(((_&_&_&Seed&_) &_) &_);eexists;exact Seed.
- intros u v rv Ru Run Tv(Cu&Lu) (Ys&Ks) (Cv&Lv);split;[exact(StepR u v rv Ru Run Tv(conj Cu Lu)Ys(conj Cv Lv))|].
destruct(YjiL start u v(high+1)rv M Ru Run Tv)as(site&ls&mid&val&caller&z&w&mark&la&Path&ToAfter&After&Same).
refine(Ylrm input ctxt s0 k high bo arr pl rows n bs c first rcs raw stable u v rv site ls mid val caller z w mark D U1 P1 Places Rb Cat Praw Pstable Prcs Ru Run Tv Cu Lu Path(fun hi Hi=>Seeds hi ltac:(lia))Prior _ Meter Vectors Clears Records Named la ToAfter After Same Cv _ _ Ends Kept Rows0 None0 Returned Callers Lv(Ylrp _ _ _ Ys)Ks).
+intros bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 T1 C1;exact(Txs bo1 arr1 pl1 rows1 n1 bs1 c1 u1 v1 r1 Tp R1 E1 ltac:(lia)C1).
+exact(Scans bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjzY _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
+exact(Writes bo arr pl rows n bs c raw stable rcs u v rv site ls mid val caller z w mark Tplaces Ru Run Tv Cu(YjzY _ _ _ _ _ _ _ _ _ _ _ _ Lu)Path).
Qed.
End Qdzs.
Module Qdzt.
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
Import Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC Qa7 Qw9 QiG QzE Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf Qaw QuX Qm9 QXZ QMq Qb2 QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq QcH Qaec Qof QgU Qdu QbBM QahO Qagm ProtectedGlobal Qcrw QT QbO Qai QJ QN QG QdV QcR QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS QaN Qcrc Q6e Qcrd Q6d Qd0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qq4 QjA QbV QSh QvO QBQ Que QEe QR1 QVT QHI Qcsv Qd8w Qd8z Qd93 Qd0g.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd94.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU QqC Qai QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG QzE.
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
Import QaN QbO QJ QN QG Q1Q Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qaw QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV.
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
Import QG QN Qai QaN Qb2 QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw QcvD QcvE QAv QIC QUE Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdBM QdBb QdT2 QdT1 Qd94 QdBc QdBA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU QqC Qai QJ QN Qau QG.
Import HostMemory.
Import Qau Qa7 QaP QaN QJ Qab Qw9 QiG QzE.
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
Import QaN QbO QJ QN QG Q1Q Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf Qaw QuX Qm9 QI2 QXZ QMq Qb2 Qcri QIC QVG Qcrg QDa QOk QPr Qcrt Qcrs QSE Qcsn Qcsh Que QFD QzS QbV.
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
Import QG QN Qai QaN Qb2 QcU QJ Qab QzE Q9y QEe QVT Q7T Qrv Qaw QcvD QcvE QAv QIC QUE Qtm QVG QDa Qd2c QPr Qd3F Qd3E Q7A Qd2b Q4H Q8B Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD QCf Qd3m Qd3l Qd69 Qd2d Q81 Qd9E Qd9F Qd9G Qd9H Q6e Qd0f Qd9C Qd9I QdBc QdBd QdC0 QdCB QdCC Qq4 QdDZ QdDa Qd3d Qd3a Qd94 QdBa Qvf Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd94.
Local Opaque evaluate Yi guestAst.
Import QdC1 QdEV Qd3d Qd3a QdEf QqC QcH Qb6 QcN IRBackCapBuilderShift Qgr QdSh QdzH QdTA QdzI QdzJ QdTD QdTE QdTB QdPD QdP7 QdPF QdOt QdTH QdTI QdTK QdSa QdSi QdT0 QxI QcO.
Local Opaque evaluate Yi guestAst.
Import QdEU QdSa QdSc QdzL Qdzs Qdzr.
Local Opaque evaluate Yi guestAst.
  Definition Ylrr(start:S)(lower:N):=forall b last,reached QG.entry_call start YaO b ->reached YaO b YfA last ->lower<=clock last ->exists bo arr pl rows n bs c raw stable rcs nib data m cap,Yl2P start bo arr pl rows n bs c raw stable rcs/\ Ya last(strlit "pl")pl/\ FLOOKUP(globals last)YaF=Some(ValWord nib) /\FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) /\ w2n nib+64<=w2n c/\w2n nib+64<=w2n pl/\ Y43 start last bo arr pl rows n bs c/\ YvI start bo arr pl rows n bs c raw stable rcs last/\ Y0J last bo arr/\m<=8388608/\Yl2i last bo raw data m cap/\YYH bo arr bs c raw last.
Theorem exit_facts_at input ctxt s0 k low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yot start ->YIE start ->low+17<=clock start ->YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) -> (forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->low+17<=clock t) ->Ylrr start(low+1+1).
Proof.
intros D start Meter Runs Time U P Ends.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter low U P)as((_&Facts) &_);destruct(Facts ltac:(lia))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs low ltac:(lia)U P)as(Txs&Count).
pose proof(Yk33 input ctxt s0 k(low+1)D U P Count)as Scans.
pose proof(writes_from_count input ctxt s0 k(low+1)D U P Count)as Writes.
assert(Ready:rows_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(rows_ready_holds input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
assert(Kept:records_ready start(low+1)).
{ assert(High:low+1+16<=clock start)by lia.
apply(Ylrn input ctxt s0 k(low+1)D Meter Runs High U1 P1).
intros p s r t A E;pose proof(Ends p s r t A E);lia. }
intros b last Rb Rl Tl.
destruct(Yl49 input ctxt s0 k(low+1)(fun bo arr _ _ _ bs c raw stable _ s=>block_rows raw stable s/\YYH bo arr bs c raw s)D U P Seeds Rest Txs Scans Writes(fun bo arr pl rows n bs c raw stable rcs At=>Ylrq input ctxt s0 k(low+1)bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Scans Writes Ready Kept At)b last Rb Rl Tl)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&At&Pl&N1&N2&N3&N4&Reads&Loop&Apart&Rows&Kr).
assert(Log:exists data m cap,m<=8388608/\Yl2i last bo raw data m cap).
{ pose proof(proj1 At)as Places;destruct Places as(b0&_&_&_&_&Sp&Cb&_&_&BoLo).
pose proof Loop as((rdata&rn&rcap&sdata&sn&scap&_&_&Rdy) &_).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rdy)as(_&_& (_&Slot) &_).
destruct Rdy as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
exact(block_rows_log last bo raw stable Slot ltac:(lia)Rows). }
destruct Log as(data&m&cap&Log).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj At(conj Pl(conj N1(conj N2(conj N3(conj N4(conj Reads(conj Loop(conj Apart(conj(proj1 Log)(conj(proj2 Log)Kr))))))))))).
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem covered_exit_facts_hold:covered_starts(fun _ _ s0 k=>YgB 17 s0 k ->Ylrr(set_clock k s0)(1+1)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
assert(E:forall p s r t,reached QG.entry_call(set_clock k s0)p s ->evaluate(p,s)=(r,t) ->0+17<=clock t)by(intros p s r t A Q;exact(YkjL 17 s0 k p s r t Late A Q)).
assert(Time:0+17<=clock(set_clock k s0)).
{ destruct Late as(res&t&Run&_&Bound);pose proof(evaluate_clock _ _ _ _ Run);lia. }
exact(exit_facts_at input ctxt s0 k 0 D Meter Runs Time U1 P1 E).
Qed.
End Facts.
End Qdzt.
Module Qdzu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QkX QdW QhL QsF QBL QB1 Qkc.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qrj.
Definition sharp_base:N:=YY6+6200.
Definition sharp_rate:N:=YY6+100.
Definition sharp_steps(n:N):N:=sharp_base+sharp_rate*N.min(n/136)YkW0.
Definition sharp_price(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_]=>sharp_steps(w2n n)|_=>sharp_steps 0 end.
Definition sharp_most:N:=sharp_base+sharp_rate*YkW0.
Lemma sharp_below n:sharp_steps n<=sharp_most.
Proof. unfold sharp_steps,sharp_most;pose proof(N.le_min_r(n/136)YkW0);nia. Qed.
Local Opaque YY6.
Definition sharp_env(i:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "i",ValWord i);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Definition tail_env(r c:word 64)st(p n:word 64) (o:panSem.v 64):env:=[(strlit "rem",ValWord r);(strlit "i",ValWord c);(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)].
Ltac reduce_sharp:=lazy[panSem.ValWord ev evs word_of words_of op_word fresh YeA str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name sharp_env List.app rev List.rev Yhrh Ydwp sharp_table specs priced returns Yfq].
Lemma sharp_finish d r c st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=a+YY6+800 ->kx k) ->(forall v w' k,k<=a+YY6+800 ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkQR(tail_env r c st p n o)w a kx kb kn kr.
Proof.
intros Hx Hr;destruct o as[[o]|?|? ?];unfold tail_env,sharp_table,YkQR,YkQQ,guestFn_keccak256;reduce.
all:gwalk;try solve[settle];pay Hx Hr.
Qed.
Definition sharp_step:N:=YY6+40.
Definition sharp_state(st:panSem.v 64) (p n:word 64) (o:panSem.v 64)a0(l:env) (_:world) (a:N):Prop:=exists m,m*136<=w2n n/\absorbed p m/\ l=[(strlit "i",ValWord(n2w(m*136)));(strlit "stp",st);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)] /\a<=a0+sharp_step*m.
Lemma sharp_count(n:N)p m:m*136<=n ->absorbed p m ->m<=N.min(n/136)YkW0.
Proof. intros H A;apply N.min_glb;[exact(YkQV _ _ H)|exact(YkW1 _ _ A)]. Qed.
Lemma sharp_loop d st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn kr:a<=1770 -> (forall k,k<=sharp_steps(w2n n) ->kx k) -> (forall m w k,m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->k<=1780+sharp_step*m ->kn(sharp_env(n2w(m*136))st p n o)w k) ->goes sharp_table(Datatypes.S d) (While absorb_guard YkQW) (sharp_env(n2w 0)st p n o)w a kx kb kn kr.
Proof.
intros Start Hx Hn.
apply(Ye0(sharp_state st p n o 1770)).
{ exists 0;split;[apply N.le_0_l|split;[left;reflexivity|split;[reflexivity|lia]]]. }
intros l u b(m&Le&Ab& -> &Pay);unfold absorb_guard,YkQW,YkQP,guestFn_keccak256,sharp_table;reduce.
pose proof(YkW1 _ _ Ab)as Few;unfold YkW0 in Few.
assert(Room:w2n(n2w(m*136)+n2w 136:word 64)%w=m*136+136)by(rewrite word_add_n2w;apply small_word;unfold wrap;lia).
pose proof(sharp_count _ _ _ Le Ab)as Count.
assert(Paid:b+YY6+4000<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
split;[apply Hx;unfold after;lia|split;intro G].
- apply Yt2 in G;cbn[word_cmp]in G;rewrite Yqv,Room in G.
assert(More:(m+1)*136<=w2n n)by(destruct(N.ltb_spec(w2n n) (m*136+136));[discriminate G|lia]).
gwalk;try(apply Hx;unfold after in*;lia).
match goal with H:YkVv _ _|- _=>rename H into Rd end;unfold YkVv in Rd;cbn[ValWord]in Rd.
exists(m+1);split;[exact More|split;[exact(YkW2 _ _ Ab Rd)|split;[rewrite word_add_n2w;replace(m*136+136)with((m+1)*136)by lia;reflexivity|unfold after,sharp_step in*;lia]]].
- apply YAo in G;cbn[word_cmp]in G;rewrite Yqv,Room in G.
assert(Last:w2n n<m*136+136)by(destruct(N.ltb_spec(w2n n) (m*136+136));[assumption|discriminate G]).
refine(Hn m u _ Le Ab Last _);unfold after;lia.
Qed.
Lemma sharp_remainder d m st p n(o:panSem.v 64)w a(kx:N ->Prop)kb kn(kr:panSem.v 64 ->world ->N ->Prop):m*136<=w2n n ->absorbed p m ->w2n n<m*136+136 ->a<=1780+sharp_step*m -> (forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->vc sharp_table(goes sharp_table d)YkQQ(sharp_env(n2w(m*136))st p n o)w a kx kb kn kr.
Proof.
intros Le Ab Last Pay Hx Hr;pose proof(remaining n m Le Last)as Rem;pose proof(sharp_count _ _ _ Le Ab)as Count.
set(r:=(n-n2w(m*136))%w)in*.
assert(Paid:a+YY6+4400<=sharp_steps(w2n n))by(unfold sharp_steps,sharp_base,sharp_rate,sharp_step in*;nia).
assert(Copy:forall x y,copy_price[x;y;ValWord r]<=2250).
{ intros x y;unfold copy_price,YkQ8,scan_steps;cbn[List.rev List.app ValWord];pose proof(N.div_mod(w2n r)8 ltac:(discriminate));pose proof(N.mod_lt(w2n r)8 ltac:(discriminate));lia. }
rewrite(proj2 hash_shape).
cbn[vc]. cbv zeta. costs;split;[apply Hx;unfold after;lia|].
hold sharp_table d YkQR;reduce_sharp.
fold r.
gwalk.
all:try solve[settle].
all:try(apply Hx;YYm;unfold after in*;lia).
all:try match goal with H:_<=copy_price _|- _=>pose proof(N.le_trans _ _ _ H(Copy _ _))as Cp;clear H end.
all:try(apply Hx;YYm;unfold after in*;lia).
- unfold fits,YkQ8;cbn[List.rev List.app ValWord];unfold wrap;lia.
- match goal with H:YkQ9 _ _|- _=>rename H into In end;unfold YkQ9 in In;cbn[ValWord]in In.
apply YkQX;refine(sharp_finish d r(n2w(m*136))st p n o _ _ kx kb kn kr _ _);[intros kz Hk;apply Hx|intros vz wz kz Hk;apply Hr;[|intro Short]].
1,2:YYm;unfold after in*;lia.
assert(m=0)as ->by lia;rewrite Rem in In;change(n2w(0*136):word 64)with(n2w 0:word 64)in In;rewrite(proj1 WORD_ADD_0),N.sub_0_r in In;exact In.
Qed.
Lemma keccak_goes(p n:word 64)o w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=sharp_steps(w2n n) ->kx k) ->(forall v w' k,k<=sharp_steps(w2n n) ->(w2n n<136 ->inside p(w2n n)) ->kr v w' k) ->goes sharp_table 30(Yh guestFn_keccak256) [(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;assert(Base:sharp_base<=sharp_steps(w2n n))by(unfold sharp_steps;lia).
rewrite(proj1 hash_shape);apply YhvP;[reflexivity|].
cbn[vc];cbv zeta;costs;split;[apply Hx;unfold after,sharp_base in*;lia|].
hold sharp_table 29%nat YkQQ;reduce_sharp;gwalk;try solve[settle];try(apply Hx;YYm;unfold after,sharp_base in*;lia).
refine(sharp_loop 28 _ p n o _ _ kx _ _ kr _ Hx _);[YYm;unfold after in*;lia|].
intros m u kz Le Ab Last Pay;apply YkQX;exact(sharp_remainder _ m _ p n o u kz kx _ _ kr Le Ab Last Pay Hx(fun v w' k' H In=>Hr v w' k' H In)).
Qed.
Theorem keccak_spec F:@spec_ok F(strlit "keccak256") (priced sharp_price YkQL).
Proof.
apply(body_ok F sharp_table 30 _ _ _ _ _(YkW3 F)Ya6A eq_refl).
intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
exact(keccak_goes p n(ValWord o)w kx kr Hx Hr).
Qed.
End Qdzu.
Module Qdzv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
  Import Qdzu.
Definition sharp_bloom_table:specs:=[(strlit "heap_mark",Yfq 2);(strlit "heap_release",Yfq 5);(strlit "alloc",Yfq 84);(strlit "keccak256",priced sharp_price YkQL)].
Lemma sharp_bloom_table_ok F:@specs_ok F sharp_bloom_table.
Proof.
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ mark_decl);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ YkQI);vm_compute;reflexivity|].
apply specs_cons;[apply(fixed_spec F _ _ _ _ _ alloc_decl);vm_compute;reflexivity|].
apply specs_cons;[apply keccak_spec|apply specs_nil].
Qed.
Definition sharp_entry_price:N:=sharp_base+1000.
Definition bit_state h m b p n a0(l:env) (_:world) (a:N):Prop:=exists j,j<=3/\ l=[(strlit "idx",ValWord(n2w(2*j)));(strlit "h",ValWord h);(strlit "mark",ValWord m);(strlit "bloom",ValWord b);(strlit "entry",ValWord p);(strlit "n",ValWord n)] /\a<=a0+200*j.
Lemma sharp_short n:n<136 ->sharp_steps n=sharp_base.
Proof. intro H;unfold sharp_steps;rewrite(N.div_small n 136 H),N.min_0_l;lia. Qed.
Local Opaque sharp_steps.
Theorem sharp_entry_spec F:@spec_ok F(strlit "add_to_bloom") (guarded YkQb(fun _=>sharp_entry_price)entry_in).
Proof.
apply(body_ok F sharp_bloom_table 30 _ _ _ _ _(sharp_bloom_table_ok F)YkQH eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[b]|?|? ?] [|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
unfold YkQb in Few;unfold guestFn_add_to_bloom,sharp_bloom_table;open_step.
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
all:pose proof(sharp_short _ Few)as St.
all:repeat match goal with H:_<=sharp_price _|-_=>cbn[sharp_price]in H;rewrite St in H end.
all:try(apply Hx;unfold after,sharp_entry_price in*;lia).
match goal with H:YkQL _ _|-_=>cbn[YkQL]in H;specialize(H Few);rename H into In end.
match goal with|- goes _ _ _[(_,_);(_,ValWord ?h);(_,ValWord ?m);_;_;_]_ _ _ _ _ _=>apply(Ye0(bit_state h m b p n(sharp_base+250))) | |- goes _ _ _[(_,_);(_,panSem.Val(Word ?h));(_,panSem.Val(Word ?m));_;_;_]_ _ _ _ _ _=>apply(Ye0(bit_state h m b p n(sharp_base+250)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
intros l u a(j&Le& -> &Pay);reduce;split;[apply Hx;unfold after,sharp_entry_price in*;lia|split;intro G].
- assert(Lt:j<3).
{ destruct(N.eq_dec j 3)as[->|D];[exfalso;apply Yt2 in G;vm_compute in G;discriminate G|lia]. }
walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
exists(j+1);split;[lia|split;[rewrite word_add_n2w;replace(2*j+2)with(2*(j+1))by lia;reflexivity|unfold after in*;lia]].
- walk;try(apply Hx;unfold after,sharp_entry_price in*;lia).
apply Hr;[unfold after,sharp_entry_price in*;lia|exact In].
Qed.
Definition sharp_log_table:specs:=[(strlit "memzero",guarded fits YkQD(fun _ _=>True));(strlit "add_to_bloom",guarded YkQb(fun _=>sharp_entry_price)entry_in)].
Lemma sharp_log_table_ok F:@specs_ok F sharp_log_table.
Proof. apply specs_cons;[apply YkQE|apply specs_cons;[apply sharp_entry_spec|apply specs_nil]]. Qed.
End Qdzv.
Module Qdzw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
Import QdK3 QagS QdOu Qdzv.
Eval vm_compute in sharp_entry_price.
Lemma topic_round_budget F:@Yb9 F YF Y8R 22000.
Proof.
refine(YqD F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table;let b:=eval vm_compute in Y8R in change Y8R with b;open_step;gwalk;try solve[settle|few_bytes].
all:let n:=eval vm_compute in sharp_entry_price in change sharp_entry_price with n in*;unfold after in*;lia.
Qed.
End Qdzw.
Module Qdzx.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ Qbu QdW QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
Import QdK3 QagS QdOu QdOy QdW QBL QdSm QdSn QaZ QcrH QdM QaO Qaz QdB QaN.
Definition ptr {F}(s:state 64 F)row:=Qbv.Y8(memory s)row 8.
Lemma topic_read_progress {F}(s t:state 64 F)out row j:mapped s ->Ya s(strlit "log")row ->Ya s(strlit "out")out ->Ya s(strlit "j")(n2w j) ->inside(ptr s row)(32*j) ->evaluate(Y8R,s)=(None,t) ->inside(ptr s row)(32*(j+1)).
Proof.
intros M L O J Bound Run.
destruct(Ya1 _ _ _ _ Run)as(mid&Call&_).
apply Yl3B;[exact Bound|].
apply(Yl38 s mid out Yl39 M Call O).
destruct(eval s Yl39)as[v|]eqn:E;[rewrite(Yl3A s row j v L J E);reflexivity|].
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&_).
change(OPT_MMAP(eval s)[Var Local(strlit "out");Yl39;Const(n2w 32)]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "out"))=Some(ValWord out))in O;rewrite O,E in Args;discriminate Args.
Qed.
Import QdSl Qdzw.
Lemma block_topic_walk {F}(s:state 64 F)hp out st pad front row:YM7 s hp out st pad front ->Ya s(strlit "log")row ->Ya s(strlit "j")(n2w 0) ->YrL front out(row+n2w 8)%w ->Qb5.Ybr s Ykrc 21400000000000.
Proof.
intros Setup L J Safe r t k Run Good W.
set(I:=fun(x:state 64 F)d=>YM7 x hp out st pad front/\Ya x(strlit "log")row/\ exists j,Ya x(strlit "j")(n2w j) /\inside(ptr x row)(32*j) /\j+d=972030000).
assert(Base:I s 972030000)by(exact(conj Setup(conj L(ex_intro _ 0(conj J(conj(or_introl eq_refl)eq_refl)))))).
eapply N.le_trans;[refine(YnU YF(Cmp asm.Less(Var Local(strlit "j"))(Var Local(strlit "nt")))Y8R I 22000 _ _ _ _ _ Base Run Good k W)|vm_compute;discriminate].
intros x d flag res y(Sx&Lx&j&Jx&Range&Rem)G Nz Tick B Ok.
assert(Max:j<972030000)by(destruct Range as[Zero|(Lo&Z)];[lia|unfold YOa in Lo;unfold Yco in Z;lia]).
split;[intros h;exact(topic_round_budget F(dec_clock x)res y h(proj1 Sx)B Ok)|].
destruct res as[v|];[pose proof(YfQ Y8R eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Yl36(dec_clock x)y hp out st pad front Sx B)as(Sy&Keep).
pose proof(topic_read_progress(dec_clock x)y out row j(proj1 Sx)Lx(proj1(proj2 Sx))Jx Range B)as Next.
exists(d-1);split;[lia|split;[exact Sy|split]].
- unfold Ya;rewrite(Ybf(strlit "log")Y8R eq_refl _ _ _ B Logic.I);exact Lx.
- exists(j+1);split.
+pose proof(YhZ(strlit "j")Y8R 1 eq_refl(dec_clock x)(n2w j)Jx)as Inc.
rewrite B,word_add_n2w in Inc;exact Inc.
+split;[unfold ptr,Qbv.Y8;rewrite Keep by exact Safe;exact Next|lia].
Qed.
End Qdzx.
Module Qdzy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
Import QdK3 QagS Qyf QdOv QdOy QdSl Qdzx QcrH Qcr6 Qaz Qcr5 QcrA.
Theorem one_block_row {F}(s:state 64 F)hp out st pad front data i:YM7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->YrL front out(Yp3 s data i+n2w 8)%w ->Qb5.Ybr s bloom_log_row 21410000000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work Ykrh(1+(21400000000000+4))).
assert(B:Qb5.Ybr s(Dec(strlit "log")One Ykre(Seq Ykrf Ykrh)) (declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YTJ;intros v V.
apply YyC;[intros r t j;apply(Ykri F);exact M|].
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
unfold k;apply YTJ;intros n N z[= <-].
pose proof(YjEC s data i v P I V)as ->.
set(row:=Yp3 s data i)in*;set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Sb:YM7 b hp out st pad front).
{ destruct Setup as(Ms&O&Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(Yl37 b u hp out st pad front Sb Run))as Su.
assert(L:Ya u(strlit "log")row).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply YyC.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+destruct Su as(M1&O&Rest);split;[exact M1|split;[|exact Rest]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdzy.
Module Qdzz.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO QdM QaO.
Import ast.
Import QagP QaP QagQ QagR QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5.
Import QdOy QdP QdOz Qbu Qlf QaO QdB QdM Qap QaA.
Local Abbreviation row:=QagS.bloom_log_row.
Local Abbreviation rows:=QagS.bloom_rows.
Import QdSk Qdzy.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YM7 s hp out st pad front/\ Yl34 s logs(YrL front out) /\ Ylc s logs=n/\ Ya s(strlit "p")(Yl0 s logs) /\ Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:block_row_inv s hp out st pad front logs n n ->Qb5.Ybr s rows(YF rows+(YF rows+21410000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(YnU YF(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>block_row_inv s hp out st pad front logs n fuel)21410000000000); [|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(YeiO x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YeiM in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(one_block_row(dec_clock x)hp out st pad front(Yl0 x logs)i Setup P I(proj2(Cells i L))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Ykrt(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(Yl35 x u logs _ Layout Keep)as LayoutU.
assert(Cn:Ylc u logs=Ylc x logs)by(unfold Ylc,Qbv.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yl0 u logs=Yl0 x logs)by(unfold Yl0,Qbv.Y8;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybf(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybf(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhZ(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End Qdzz.
Module Qea0.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO.
Import ast.
Import Qae QagP Qcm QaP QagQ QagR Qph QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5.
Import QdOy QdP QdOz Qlf Qap QaA.
Local Abbreviation row:=QagS.bloom_log_row.
Local Abbreviation rows:=QagS.bloom_rows.
Import QdP0 Qyf Qb5 QsF QB1 QdJB QdK3 QdW QdSk Qdzz QdP1.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:YM7 s hp out st pad front ->Ya s(strlit "logs")logs ->Yl34 s logs(YrL front out) ->Ylc s logs<=8388608 ->Qb5.Ybr s(Yh guestFn_logs_bloom)180000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=180000000000000000000-2000000).
assert(Q:Qb5.Ybr s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply YyC;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl34 u logs(YrL front out)).
{ refine(Yl35 s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ylc u logs<=8388608).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ylc,Qbv.Y8 in Count|-*;rewrite Q;exact Count. }
apply YTJ;intros n Nv p Pv i[= <-].
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh u _ _(n2w 8)Lu)(Qbv.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh d _ _(n2w 0)Ld)(Qbv.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yl0 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yl0 u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ylc u logs)(Ylc u logs)).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ylc;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(YyC rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YF rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qea0.
Module Qea1.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaz.
Import Parameters.
Import QdP QagN.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO QdM QaO Qaz.
Import ast.
Import Qae QagP Qcm QaP QagQ QagR Qph QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5 QdOv Qaz.
Import QdOy QdP QdOz Qbu Qlf QaO QdB QdM Qap QaA.
Local Abbreviation row:=QagS.bloom_log_row.
Local Abbreviation rows:=QagS.bloom_rows.
Import QdP0 Qyf Qb5 QsF QB1 QdJB QdK3 QdW QdOu QVM QmX.
  Definition topics_at_most {F}(s:state 64 F)m:=forall v u n,eval s Ykre=Some v ->evaluate(Ykrf,set_var(strlit "log")v s)=(None,u) ->eval u Ykrg=Some n ->exists nt,n=ValWord nt/\w2n nt<=m.
Theorem exact_count {F}(s:state 64 F)hp out st pad front data i n:YM7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->i<n ->YjE7 s data n ->YrL front out(Yp3 s data i+n2w 16)%w ->topics_at_most s(w2n(Qbv.Y8(memory s)(Yp3 s data i)16)).
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I Active(_&Rows) (High&Free)v u z Read Run Field.
pose proof(YjEC s data i v P I Read)as ->.
set(row:=Yp3 s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QagS.bloom_inv s hp out st pad front a u).
{ refine(QagS.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(QagN.Y3H 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QcrG.bloom_inv s hp out st pad front a u).
{ refine(QcrG.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QagN.Y3H 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbv.Y8(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(YjED u row 16 z L Field);unfold Qbv.Y8;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
Lemma Ylrs {F}(s:state 64 F)nt m:mapped s ->Ya s(strlit "nt")nt ->Ya s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->Qb5.Ybr s Ykrc(4+22004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(Yaal s(strlit "j")(strlit "nt")Y8R nt 22000 eq_refl eq_refl eq_refl(Qdzw.topic_round_budget F)M Nt J r t k E Good W)as B.
change(k<=4+(4+22000)*YGz nt)in B.
pose proof(YkTN nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma work_shift p:forall a b,declaration_work p(a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn[declaration_work];try lia;rewrite IHp;lia. Qed.
Definition row_base:=declaration_work QagS.bloom_log_row(1+(1000000+declaration_work Ykrh(1+(4+4)))).
Theorem Ylrt {F}(s:state 64 F)m:mapped s ->topics_at_most s m ->m<=1048576 ->Qb5.Ybr s QagS.bloom_log_row(row_base+22004*m).
Proof.
intros M Count Small.
assert(Eq:row_base+22004*m=declaration_work QagS.bloom_log_row(1+(1000000+declaration_work Ykrh(1+((4+22004*m)+4))))).
{ unfold row_base;replace(1+(4+22004*m+4))with((1+(4+4))+22004*m)by lia;rewrite(work_shift Ykrh(1+(4+4)) (22004*m)).
generalize(declaration_work Ykrh(1+(4+4)))as a;intro a;replace(1+(1000000+(a+22004*m)))with((1+(1000000+a))+22004*m)by lia;rewrite(work_shift QagS.bloom_log_row(1+(1000000+a)) (22004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work Ykrh(1+((4+22004*m)+4))).
rewrite whole_row;apply YTJ;intros v V.
apply YyC;[intros r t j;apply(Ykri F);exact M|].
intros u Run;pose proof(YI _ _ _ _ Run M)as Mu.
unfold k;apply YTJ;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt& -> &Le).
apply YyC.
- apply(Ylrs _ nt);[exact Mu| | |exact Le|exact Small];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YI _ _ _ _ Step Mu).
Qed.
  Definition Ylru {F}(s:state 64 F)logs(safe:word 64->Prop)m:=safe(logs+n2w 0)%w/\safe(logs+n2w 8)%w/\Ylc s logs<=4294967296/\ forall i,i<Ylc s logs ->let row:=Yp3 s(Yl0 s logs)i in safe(Yl0 s logs+n2w(i*8))%w/\safe(row+n2w 16)%w/\w2n(Qbv.Y8(memory s)row 16)<=m.
Lemma Ylrv {F}(s t:state 64 F)logs safe m:Ylru s logs safe m ->(forall a,safe a ->memory t a=memory s a) ->Ylru t logs safe m/\Ylc t logs=Ylc s logs/\Yl0 t logs=Yl0 s logs.
Proof.
intros(D&C&N&Rows)Keep.
assert(Data:Yl0 t logs=Yl0 s logs)by(unfold Yl0,Qbv.Y8;rewrite Keep by exact D;reflexivity).
assert(Count:Ylc t logs=Ylc s logs)by(unfold Ylc,Qbv.Y8;rewrite Keep by exact C;reflexivity).
split;[|split;assumption];unfold Ylru;rewrite Data,Count;split;[exact D|split;[exact C|split;[exact N|]]].
intros i I;destruct(Rows i I)as(R1&R2&R3);cbv zeta in*.
assert(Er:Yp3 t(Yl0 s logs)i=Yp3 s(Yl0 s logs)i)by(unfold Yp3,Qbv.Y8;rewrite Keep by exact R1;reflexivity).
rewrite Er;split;[exact R1|split;[exact R2|]].
unfold Qbv.Y8 in R3|-*;rewrite Keep by exact R2;exact R3.
Qed.
Definition row_fee m:N:=row_base+22004*m.
Definition Ylrw {F}(s:state 64 F)hp out st pad front logs m n fuel:=YM7 s hp out st pad front/\ Ylru s logs(YrL front out)m/\ Ylc s logs=n/\ Ya s(strlit "p")(Yl0 s logs) /\ Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma Ylrx {F}(s:state 64 F)hp out st pad front data i m:YM7 s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->YrL front out(Yp3 s data i+n2w 16)%w ->w2n(Qbv.Y8(memory s)(Yp3 s data i)16)<=m ->topics_at_most s m.
Proof.
intros(M&O&H&S&Hi&Cap&Fit)P I(High&Free)Few v u z Read Run Field.
pose proof(YjEC s data i v P I Read)as ->.
set(row:=Yp3 s data i)in*;set(a:=(row+n2w 16)%w)in*.
set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:Ya u(strlit "log")row).
{ destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QagS.bloom_inv s hp out st pad front a u).
{ refine(QagS.bloom_add s hp out st pad front a Hi Cap High ltac:(lia)Lo(QagN.Y3H 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QcrG.bloom_inv s hp out st pad front a u).
{ refine(QcrG.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QagN.Y3H 0)20 ltac:(vm_compute;reflexivity)b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(Qbv.Y8(memory s)row 16);split;[|exact Few].
rewrite(YjED u row 16 z L Field);unfold Qbv.Y8;unfold a in Keep;rewrite Keep;reflexivity.
Qed.
Lemma Ylry {F}(s:state 64 F)hp out st pad front logs m n:m<=1048576 ->Ylrw s hp out st pad front logs m n n ->Qb5.Ybr s rows(YF rows+(YF rows+row_fee m)*n).
Proof.
intros Small Init r t k E Good W.
eapply(YnU YF(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>Ylrw s hp out st pad front logs m n fuel) (row_fee m)); [|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(YeiO x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite YeiM in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(Ylrt(dec_clock x)m(proj1 Setup)(Ylrx(dec_clock x)hp out st pad front(Yl0 x logs)i m Setup P I(proj1(proj2(Cells i L)))(proj2(proj2(Cells i L))))Small res u h B Ok Work).
- destruct res as[v|];[pose proof(YfQ row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(Ykrt(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
destruct(Ylrv x u logs _ m Layout Keep)as(LayoutU&_).
assert(Cn:Ylc u logs=Ylc x logs)by(unfold Ylc,Qbv.Y8;rewrite Keep by exact C;reflexivity).
assert(Cp:Yl0 u logs=Yl0 x logs)by(unfold Yl0,Qbv.Y8;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold Ylrw;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybf(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybf(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhZ(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
Import QdSk Qdzz QdP1 Qyf.
  Definition Ylrz m:N:=4+(4+row_fee m)*8388608.
Definition Yls0 m:N:=1+(1000000+declaration_work bloom_tail(1+(Ylrz m+2))).
Theorem Yls1 {F}(s:state 64 F)hp out st pad front logs m:m<=1048576 ->YM7 s hp out st pad front ->Ya s(strlit "logs")logs ->Ylru s logs(YrL front out)m ->Ylc s logs<=8388608 ->Qb5.Ybr s(Yh guestFn_logs_bloom) (Yls0 m).
Proof.
intros Small Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=Ylrz m).
assert(Q:Qb5.Ybr s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply YyC;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Ylru u logs(YrL front out)m).
{ refine(proj1(Ylrv s u _ _ m Data _));intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Few:Ylc u logs<=8388608).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ylc,Qbv.Y8 in Count|-*;rewrite Q;exact Count. }
apply YTJ;intros n Nv p Pv i[= <-].
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh u _ _(n2w 8)Lu)(Qbv.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh d _ _(n2w 0)Ld)(Qbv.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yl0 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yl0 u logs))d)).
assert(Init:Ylrw head hp out st pad front logs m(Ylc u logs)(Ylc u logs)).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold Ylrw;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ylc;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(YyC rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(Ylry _ _ _ _ _ _ _ m _ Small Init r t j E Good W)as B.
change(YF rows)with 4 in B;unfold cost,Ylrz;pose proof(N.mul_le_mono_l _ _(4+row_fee m)Few);lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
exact Q.
Qed.
Definition Yls2:N:=Eval vm_compute in Yls0 1048576.
Definition Yls3:N:=Eval vm_compute in Yls0 4.
Print Yls2. Print Yls3.
End Qea1.
Module Qea2.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbW Qew Qat QT QQ QJ Qay Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qlz Qmi QZa Q9x QL9 QZA QN QaT Qcy Qcv Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qlr QZ Qaa Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj Qbv QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x Qlr QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ QJ QN QEx Qau Qar Qiq QZ Qaa Qat Qae QaT Qad QDo Quo QPI QXl Qlz Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qcv Qcy Qm9.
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
Import QZ QT Qaa QKZ QQ QJ Qab Qar Qau Qae Qa7 Qcy.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 QbW.
Local Opaque evaluate guestAst.
Import QDo Qew QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R Qcy Qcv QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qcv Qau Qcy.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT QQ QbO QJ QN Qar Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qay Qat Qau Qha Qad QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF Qbv QN Qew Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcb Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qlr QZ Qar.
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
Import QbW Qew Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau Qay QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE Qbv QXq Qa7 Qcy QL9 QCx Qdr Qcv QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QI2 QS1 Q4U QjQ Qlr QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qcb Quo Qma QqC QQ QJ QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 Qar QZ QaP QaN QJ Qab QQ Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO QJ QN Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qlz Qmi QrH Qrv QzZ Qsf Qew QGd QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QN QQ QZ QaN Qb2 Qcb Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3 Qlr.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R Qcy Qcv QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE Qew QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW Qf4 QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ.
Import SourceSemantics.
Import lemmas.
Import QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qcb Qma QQ QJ QN QEx Qau Qar Qcy Qiq QZ Qaa Qat Qa7 Qae QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qcy Qlz Qns Qcv QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QJ QN QT QQ Qdz QbX QqP Qma Qcb Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS Qcb QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R Qcy Qcv QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh Qew Qf4 QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qew QEz QWL QcY3 Qmi Qlz Qc3F Qcy Qcq8 Q0r.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ Qad QaT Qaa QaX Qb2 QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S Qdr Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3G Qc3I Qcb Qc3W QZ Qke Qc4 Qc3V QQ1 Qrv Qc3X Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw QdBx Qcq6 Qcpi QdSa QdSb.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdBv Qcpp Qcpq Qcv QdT5 QdSc QdzK QdzL.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Definition Yls4(bo arr bs c raw hp buf d:word 64)(m cp:N)(s:St):=Yn s hp/\w2n hp<=w2n Yy/\FLOOKUP(globals s)Ybt=Some(ValWord buf) /\ Ye4 s raw d m cp/\m<=cp/\w2n bo<=w2n raw/\w2n raw+24<=w2n d/\w2n d+8*cp<=w2n hp/\ (forall b len,YOi s d m b len ->w2n arr+128<=w2n b/\w2n buf+64<=w2n b/\w2n b+len<=w2n hp/\few_topics s b) /\ (forall b len l k,YOi s d m b len ->YpN s bo l k ->YU b len l k) /\ Yjyi(fun b len=>Y0E(YpN s bo)arr b len \/YOi s d m b len)s bs arr/\ YD3 s hp bs bo arr c(YOi s d m) /\YQ8 s hp arr(YOi s d m).
Lemma Yls5 bo arr bs c raw s:YYH bo arr bs c raw s ->exists hp buf d m cp,Yls4 bo arr bs c raw hp buf d m cp s.
Proof. exact(fun x=>x). Qed.
Lemma Yls6 bo arr bs c raw s hp buf d m cp:Yls4 bo arr bs c raw hp buf d m cp s ->YYH bo arr bs c raw s.
Proof. intros A;exists hp,buf,d,m,cp;exact A. Qed.
Section Request.
Variables(start:St)(bo arr pl rows n bs c raw stable rcs:word 64).
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Local Abbreviation Whole s:=(Ynq start s bo arr pl rows n bs c/\YvI start bo arr pl rows n bs c raw stable rcs s).
Theorem Yls7(s t:St)hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->(aligned 3 top ->aligned 3 hp) ->memaddrs t=memaddrs s ->be t=be s ->YY7 s t hp bs -> (forall k,List.In k(strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Whole s ->YYH bo arr bs c raw s ->YYH bo arr bs c raw t.
Proof.
intros M H T Span Al Dom Byte Keep Keys Wh(h0&buf&d&m&cp&H0&Lim&Kb&Words&Fit&Lo&Hd&Ed&Rows&Apart&Clear&Region&Cache).
assert(h0=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h0.
destruct(entry_heap start bo arr pl rows n bs c raw stable rcs BlockLow s(proj1(proj2 Wh)))as(_&_&_&_&BsLow&_).
pose proof(Yl2Z start bo arr pl rows n bs c raw stable rcs BlockLow KeyLo s t hp top M H T Span Al Dom Byte Keep Keys Wh)as WhT.
pose proof(w2n_lt hp)as Small.
assert(K:forall(l:word 64)o,w2n bo<=w2n l ->w2n l+o+8<=w2n hp ->memory t(l+n2w o)%w=memory s(l+n2w o)%w).
{ intros l o L E;assert(Eo:w2n(l+n2w o)%w=w2n l+o)by(apply Yo;lia).
apply Keep;rewrite Eo;[lia|lia|right;lia]. }
destruct Wh as(C&Entry&Reads&bufE&KbE&Sides).
pose proof Entry as(rdata&rn&rcap&sdata&sn&scap&R1&R2&Ready).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as Vec.
assert(Vec1:YQ6 t bo raw rdata rn rcap stable sdata sn scap).
{ pose proof Vec as(h&P& (D40&Slot40) & (D72&Slot72) & ((A1&A2&A3) &A4&A5&A6& (A7&A8)) & ((B1&B2&B3) &B4&B5&B6& (B7&B8))).
assert(h=hp)by(unfold Yn in P,H;rewrite P in H;now injection H);subst h.
destruct Ready as(_&h9&_& (_&_&_&_&_&_&_&_& (Hi&_) &_) &_).
pose proof(Hi raw 24(or_introl(conj eq_refl eq_refl)))as RawHi.
pose proof(Hi stable 24(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))as StHi.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact D40|unfold Yj in*;rewrite K by lia;exact Slot40]|].
split;[split;[rewrite Dom;exact D72|unfold Yj in*;rewrite K by lia;exact Slot72]|].
unfold YHB,Ye4,Yj in*;rewrite !K by lia;split;repeat split;auto;lia. }
assert(Area:forall b len,YpN t bo b len ->YpN s bo b len).
{ intros b len J;exact(proj2(Ypb _ _ _ _ _ _ _ _ _ _ b len Vec)(proj1(Ypb _ _ _ _ _ _ _ _ _ _ b len Vec1)J)). }
assert(List:forall b len,YOi t d m b len ->YOi s d m b len).
{ intros b len(E&i&I&W);split;[exact E|exists i;split;[exact I|]].
unfold Yj in*;rewrite K in W by lia;exact W. }
assert(NamesL:forall k,List.In k(strlit "ws"::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k[E|I];[exact(Keys k(or_introl E))|exact(Keys k(or_intror(or_intror I)))]. }
destruct(YlqX start bo arr pl rows n bs c raw stable rcs BlockLow(YOi s d m)s t hp top M H T Span Dom Byte Keep NamesL Entry Region Cache)as(RegionT&CacheT).
exists top,buf,d,m,cp.
split;[exact T|split;[exact(proj2 Span)|split;[|split;[|split;[exact Fit|split;[exact Lo|split;[exact Hd|split;[lia|]]]]]]]].
- rewrite<-Kb;apply Keys;unfold Ybt;cbn;tauto.
- unfold Ye4,Yj in*;rewrite !K by lia;exact Words.
- split;[|split;[|split;[|split]]].
+intros b len J;destruct(Rows b len(List b len J))as(A1&A2&A3&A4);split;[exact A1|split;[exact A2|split;[lia|]]].
pose proof(proj1 Region b len(List b len J))as Low;destruct J as(-> &_);unfold few_topics,Qbv.Y8 in*.
rewrite K by lia;exact A4.
+intros b len l k J V;exact(Apart b len l k(List b len J)(Area l k V)).
+intros h1 P1 A1.
refine(Yjyk _ _ t bs arr h1 P1 _ _(YjzX _ start s t bo arr pl rows n bs c hp top M H T Span Al KeyLo Dom Byte Keep Keys C Clear h1 P1 A1)).
*intros b len[(J&Hi)|J];left;[left;exact(conj(Area b len J)Hi)|right;exact(List b len J)].
*destruct WhT as(((_&_&_&Seed&_) &_) &_);eexists;exact Seed.
+exact(YlqY t top bs bo arr c _ _ List RegionT).
+intros w it Wt b len Sg Hb p k J;exact(CacheT w it Wt b len Sg Hb p k(List p k J)).
Qed.
Theorem Yls8(s t:St):mapped s ->Yl t=Yl s ->Whole s ->YYH bo arr bs c raw s ->YYH bo arr bs c raw t.
Proof.
intros M E W K.
destruct(entry_heap start bo arr pl rows n bs c raw stable rcs BlockLow s(proj1(proj2 W)))as(hp&H&Lim&_).
pose proof(f_equal memory E)as Mem;pose proof(f_equal globals E)as Gl;pose proof(f_equal memaddrs E)as Dom;pose proof(f_equal be E)as Byte.
change(memory t=memory s)in Mem;change(globals t=globals s)in Gl;change(memaddrs t=memaddrs s)in Dom;change(be t=be s)in Byte.
refine(Yls7 s t hp hp M H _(conj(N.le_refl _)Lim)(fun A=>A)Dom Byte _ _ W K).
- unfold Yn in*;now rewrite Gl.
- intros a _ _ _;now rewrite Mem.
- intros k _;now rewrite Gl.
Qed.
End Request.
Theorem Yls9 start(s t:St)bo arr pl rows n bs c raw stable rcs hp top buf d m cp:YvI start bo arr pl rows n bs c raw stable rcs s ->YOP start bo arr pl rows n bs c raw stable rcs s t ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->Yls4 bo arr bs c raw hp buf d m cp s ->FLOOKUP(globals t)Ybt=Some(ValWord buf) ->Ycd(YOi s d m)s t ->Yjyi(fun b len=>Y0E(YpN s bo)arr b len \/YOi s d m b len)t bs arr -> (exists area,Yiu t(Yc0 area)) ->YD3 t top bs bo arr c(YOi s d m) ->YQ8 t top arr(YOi s d m) ->Yls4 bo arr bs c raw top buf d m cp t.
Proof.
intros L Step T Span(H&Lim&Kb&Words&Fit&Lo&Hd&Ed&Rows&Apart&Clear&Region&Cache)KbT Keep ClearT Seed RegionT CacheT.
pose proof(w2n_lt hp)as Small.
destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ s L)as(rd&rn&rc&sd&sn&sc&B).
pose proof(Ypb _ _ _ _ _ _ _ _ _ _ raw 24 B)as A24.
assert(Ex:d=rd/\cp=rc).
{ pose proof B as(h0&H0&_&_& (Wr&_&_&_&Er&Lr) &_).
exact(words_same s raw d m cp rd rn rc Words Wr ltac:(lia)ltac:(pose proof(w2n_lt h0);lia)). }
destruct Ex as(<- & <-).
pose proof(Ypb _ _ _ _ _ _ _ _ _ _ d(8*cp)B)as Ad.
pose proof(proj2 A24(or_introl(conj eq_refl eq_refl)))as Jr;pose proof(proj2 Ad(or_intror(or_introl(conj eq_refl eq_refl))))as Jd.
assert(Kr:forall o,o+8<=24 ->Yj t raw o=Yj s raw o).
{ intros o O;refine(proj2 Step raw 24 _ Jr _);unfold YA;rewrite Yo by lia;lia. }
assert(List:forall b len,YOi t d m b len ->YOi s d m b len).
{ intros b len(E&i&I&W);split;[exact E|exists i;split;[exact I|]].
refine(eq_trans(eq_sym _)W);refine(proj2 Step d(8*cp)_ Jd _);unfold YA;rewrite Yo by lia;lia. }
pose proof(Yl2X _ _ _ _ _ _ _ _ _ _ _ s t L Step)as Area.
split;[exact T|split;[exact(proj2 Span)|split;[exact KbT|split;[|split;[exact Fit|split;[exact Lo|split;[exact Hd|split;[lia|]]]]]]]].
{ unfold Ye4 in*;rewrite !Kr by lia;exact Words. }
split;[|split;[|split;[|split]]].
- intros b len J;pose proof(List b len J)as Js;destruct(Rows b len Js)as(A1&A2&A3&A4).
split;[exact A1|split;[exact A2|split;[lia|]]].
unfold few_topics,Qbv.Y8 in*.
rewrite(Keep b len(b+n2w 16)%w Js);[exact A4|].
pose proof(proj1 Js)as Le;rewrite Le in*;unfold YA;rewrite Yo by lia;lia.
- intros b len l k J V;exact(Apart b len l k(List b len J)(proj2(Area l k)V)).
- intros h1 P1 A1;refine(Yjyk _ _ t bs arr h1 P1 _ Seed(ClearT h1 P1 A1)).
intros b len[(J&Hi)|J];left;[left;exact(conj(proj2(Area b len)J)Hi)|right;exact(List b len J)].
- exact(YlqY t top bs bo arr c _ _ List RegionT).
- intros w it Wt b len Sg Hb p k J;exact(CacheT w it Wt b len Sg Hb p k(List p k J)).
Qed.
  Lemma YlsA(u:St)hp bo arr pl rows n bs c buf(Q:word 64->N->Prop):Yn u hp ->YbR u bo arr pl rows n bs c ->YD3 u hp bs bo arr c Q -> (forall b k,Q b k ->w2n arr+128<=w2n b/\24<=k/\w2n b+k<=w2n hp/\YU b k buf 64) ->Yj7N u bs arr buf hp Q.
Proof.
intros H Cat(_&Rep&Ix&_)Place.
pose proof(proj1(proj2(proj2 Cat)))as(h&log&kb&items&ix&Hh&_&_&_&_&_&Rows&G&_).
assert(h=hp)by(unfold Yn in Hh,H;rewrite Hh in H;now injection H);subst h.
assert(Rdy:forall r,List.In r items ->YaC u hp r)by(intros r I;exact(proj1(proj1 G r I))).
split;[|split;[|split]].
- intros b k J;destruct(Place b k J)as(A1&A2&A3&_);exact(conj A1(conj A2 A3)).
- intros row r I E Good b k p l J Seg.
destruct(row_member u bs _ items row Rows I)as(q&Jq&Eq).
pose proof(proj2(proj1 Eq))as Nm;rewrite(proj2(proj1 E))in Nm;injection Nm as Nm.
assert(r=q)by exact(Ya8 u hp hp r q(YaQ _ _ _ Good)(YaQ _ _ _(Rdy q Jq))Nm).
subst r;exact(Rep hp items Rows Rdy q Jq b k p l J Seg).
- intros b k J;exact(proj2(proj2(proj2(Place b k J)))).
- intros r Nm Good b k p l J Seg;exact(Ix r Nm Good b k p l J Seg).
Qed.
Lemma YlsB(u:St)bs arr buf tx(A B:word 64->N->Prop):Yj7N u bs arr buf tx A ->Yj7N u bs arr buf tx B ->Yj7N u bs arr buf tx(fun b k=>A b k \/B b k).
Proof.
intros(A1&A2&A3&A4)(B1&B2&B3&B4);split;[|split;[|split]].
- intros c l[J|J];[exact(A1 c l J)|exact(B1 c l J)].
- intros row r I E Good b k p l[J|J];[exact(A2 row r I E Good b k p l J)|exact(B2 row r I E Good b k p l J)].
- intros c l[J|J];[exact(A3 c l J)|exact(B3 c l J)].
- intros r Nm Good b k p l[J|J];[exact(A4 r Nm Good b k p l J)|exact(B4 r Nm Good b k p l J)].
Qed.
Lemma YlsC(u:St)hp bo arr pl rows n bs c raw buf d m cp:YbR u bo arr pl rows n bs c ->Yls4 bo arr bs c raw hp buf d m cp u ->Yj7N u bs arr buf hp(YOi u d m).
Proof.
intros Cat(H&_&_&_&_&_&_&_&Rows&_&_&Region&_).
refine(YlsA u hp bo arr pl rows n bs c buf _ H Cat Region _).
intros b k J;destruct(Rows b k J)as(A1&A2&A3&_);pose proof(proj1 J)as E.
split;[exact A1|split;[rewrite E;clear;lia|split;[exact A3|right;exact A2]]].
Qed.
End Qea2.
Module Qea3.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qew Qat QT QQ QJ Q29 Q3w QN Qau QG Q1U.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6v Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3w Qab Q1U Q6v Qae Q2P Qc9O Qa7 Q2Q QAj QS1 Q3J Q29 QuX Qmi QZa Q9x Qau QL9 QZA QN QaT Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QXE QQy Qm9 QA8 QkZ QJ QWD QVE QBi QrH QXq Qns QE3 QVS QUD QXX QU QYk Qci0 QN3 QfA Q6M Qah QQ QcnW Qac Qcnh Qcj1 Qciz QTu QXg Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb QJw QBq QhS Qms Qhi Qgq Qj0 Qh8 QQE Qai QT QG Qat QtL QcR QKQ QqP QEx QYx Qew QY3 QZk QPI QZu QZJ QqC QbX QaP Qiq QZD QXl QU1 QWL Q1r Q1N QzZ QQ1 Qcni Qcpl Qcpj Qcpk Qcpo Qcpq Qcpu Qcj3 QdBx Q4H QdBv.
Open Scope N_scope.
Import Qzg Qzh QvO Qd3I Qd3a Qd3F QBQ Qd3K Que Q8B QdC1 QdEV QdEU QdSa QET Qtm Q4H.
Open Scope N_scope.
Import QbV Qah QdBm QdSs QdSv QdSw QdSc QdzL Qea2.
Local Opaque evaluate Yi guestAst.
  Theorem YlsD input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->forall bo arr pl rows n bs c raw stable rcs nib u v,Yl2P start bo arr pl rows n bs c raw stable rcs ->reached QG.entry_call start YiG u ->evaluate(YiG,u)=(None,v) ->high+1<=clock v ->Ya u(strlit "pl")pl ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->w2n nib+64<=w2n c ->w2n nib+64<=w2n pl ->Y43 start u bo arr pl rows n bs c ->Y43 start v bo arr pl rows n bs c ->YvI start bo arr pl rows n bs c raw stable rcs u ->YOP start bo arr pl rows n bs c raw stable rcs u v ->YYH bo arr bs c raw u ->YYH bo arr bs c raw v.
Proof.
intros D start U P bo arr pl rows n bs c raw stable rcs nib u v((b&_&_&_&_&Sp&Fit&PlSp&Ky&Lo) &_)At Run Cut Pl Nib NL NP Cu Cv Lu Step Ks.
destruct(Yls5 _ _ _ _ _ _ Ks)as(hp&buf&d&m&cp&Ra).
pose proof Ra as(H&Lim&Kb&_&_&_&_&_&RowsA&_&Clear&_).
pose proof Lu as((rd&rn&rc&sd&sn&sc&Rc&Sc&_&hq&_&Vec&_) &_&buf1&Kb1&Sides).
rewrite Kb in Kb1;injection Kb1 as<-.
pose proof(proj1 Vec)as Hq;assert(hq=hp)by(unfold Yn in H,Hq;rewrite H in Hq;now injection Hq);subst hq.
pose proof(proj1(proj1(proj1 Cu)))as CatU.
set(W:=fun b len=>Y0E(YpN u bo)arr b len \/YOi u d m b len).
assert(PV:forall h buf0,Yn u h ->FLOOKUP(globals u)Ybt=Some(ValWord buf0) ->Yj7N u bs arr buf0 h W).
{ intros h buf0 H0 K0;rewrite Kb in K0;injection K0 as<-.
assert(h=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h.
exact(YlsB _ _ _ _ _ _ _(Yl3I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Vec Rc Sc Sides)(YlsC _ _ _ _ _ _ _ _ _ _ _ _ _ _ CatU Ra)). }
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Yl3H W input ctxt s0 k u v(high+1)bo arr pl rows n bs c nib D U1 P1 At Run Cut Pl Sp Fit Nib NL PlSp NP Ky(proj1(proj1(proj1 Cv))) (proj1(proj1 Cu))PV Clear)as(t&tx&log&kb&dir&floor&top&Frame&Hx&Ht&Grow&Kt&ClearT&Be&Guard&LowT&Gap&Fl&Order&Bo&Ku).
assert(tx=hp)by(unfold Yn in H,Hx;rewrite H in Hx;now injection Hx);subst tx.
rewrite Kb in Ku;injection Ku as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))as Mv.
assert(Mt:mapped t)by(change(mapped(Yl t));rewrite<-Frame;exact Mv).
pose proof(Yjxu _ _ _ _ _ _ _ _ _(proj1 Cv))as Qv.
destruct(Yl2b start bo arr pl rows n bs c raw stable rcs Lo Ky v t Mv(eq_sym Frame)Qv(proj1 Step))as(Qt&StepT).
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ u v t Lu Step StepT)as Whole.
refine(Yls8 start bo arr pl rows n bs c raw stable rcs Lo Ky t v Mt Frame(conj Qt(proj1 Whole))(Yls6 _ _ _ _ _ _ top buf d m cp _)).
destruct(Yl3E t bs pl rows n bo arr hp log buf c dir floor top W(memory u)Ht Kt Fl Order Bo ltac:(intros p l[J|J];[exact(proj2 J)|exact(proj1(RowsA p l J))])Be Guard Gap)as(_&High).
refine(Yls9 start u t bo arr pl rows n bs c raw stable rcs hp top buf d m cp Lu Whole Ht Grow Ra Kt _(fun _ _ _=>ClearT)_ _ _).
- intros p l a J Ca;exact(proj1 Be p l a(or_intror J)Ca).
- destruct Qt as((_&_&_&Seed&_) &_);eexists;exact Seed.
- exact(Yjjv t top bs bo arr c W _(fun p l J=>or_intror J)High).
- intros w q Wt b0 len Seg Hi p l J.
destruct ClearT as(w1&q1&kb1&last&h&d1&o&pk&rg&rs&recs&zs&X&Live&_&_&_&_&_&_&Away&_).
destruct Live as(ht&H1&Al&Cap&LowW&W1).
assert(ht=top)by(unfold Yn in H1,Ht;rewrite Ht in H1;now injection H1);subst ht.
pose proof(proj1 Wt)as Nw;rewrite(proj1 W1)in Nw;injection Nw as<-.
exact(proj2(proj2(proj2(Away p l(or_intror J))))w1 q(ex_intro _ top(conj Ht(conj Al(conj Cap(conj LowW Wt)))))b0 len Seg).
Qed.
End Qea3.
Module Qea4.
Import Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qfk Qcv Qcy Qm9.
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
Import QcC QZ QT Qag Qpb Qan Qaa QKZ QQ Qai Qaf QJ Qab QeF QY Qar Qau QG Qae Qa7 Qcy.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6.
Local Opaque evaluate guestAst.
Import QDo QeF Qew QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT Q1R Qcy Qcv QA1 QFP Q2u Qg2 Qlj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import QZ Qan Qag Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF QA1 QDa Q2t Qpb.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 QYW Q3H QYO Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qce Qk4 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QeF QcC QQs Qce QGd Qpb.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qcv Qau Qcy.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QcC QZ QT Qag Qan Qah QQ QbO Qai Qaf QJ QnN QY QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QeF Qce QaN QcmM QcmK Qfk QaT Qay Qat Qau Qha QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h Qg2 QvO Qzg Qzh Que QTR QcF QN Qew Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP Qcb Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu Qaa QfD Q9G Qfk QQ QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import QcC Qew Qat QfA QT Qan QJv Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG Qay QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 Qcy QL9 QCx Qdr Qcv QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 Qfk QrH Qag Qaf QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT Qag Qcb Qan Quo Qma QqC QQ Qai Qaf QJ QeF QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qlj Qau Qa7 Qar QZ QaP QaN QY QJ Qab QQ Qw9 QiG QzE Qaf.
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
Import QZ QaN QQ QbO QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm Qay QVF QDb QPq Qns Qqx Qlz Qmi QrH QcC Qrv QzZ Qsf Qew QGd Qaw Qah QuX Qm9 QI2 QXZ QOy QMq Qk4 Qce Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QbV QY QkH.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb Qpl QcU QJ Qab QeF QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET Qlj Qg2 QFD Qpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT Q1R Qcy Qcv QA1 QFP Q2u Qg2 Qlj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import QZ Qan Qag Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF QA1 QDa Q2t Qpb.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 QYW Q3H QYO Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qce Qk4 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QeF QcC QQs Qce QGd Qpb.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz Qk4 QSE Qew QbV QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QG QQ QY.
Import SourceSemantics.
Import Qah.
Import lemmas.
Import Qaw QZ Qan Qev Qce.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT Qlj Qg2 QaP QT Qag Qcb Qan Qma QQ Qaf QJ QN QEx Qau Qar Qcy Qiq QZ Qaa Qat QG QY QeF Qpb Qa7 Qae Qai QaT QcC QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qcy Qlz Qns Qcv QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QeF QcC Qa7 QqC QQ1 QcqF QG QJ QN QT QQ QY Qaw Qah Qaf Qai Qdz QbX QqP Qma Qcb Qvt QCW QZ Qae QeS QwK QiG QcqB QcqC.
Import QPS Qcb QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw Qai Qab Qan QQ QG QN QT Qaf Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QiG QwK Qa7 Qau QaT Q1R Qcy Qcv QA1 QFP Q2u Qg2 Qlj.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import QZ Qan Qag Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF QA1 QDa Q2t Qpb.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 QYW Q3H QYO Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qce Qk4 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh Qew QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBm QdBy QdBu QdBv QdBz QdC1 QdEV QdEd Qd3i QdEU QqP QdFw QdSa.
Local Definition sourceBase:N:=2701131776.
Import QdSc QdSe QdzL Qea2.
Local Opaque evaluate Yi guestAst.
  Lemma YlsE start(sys:S)hp bo arr pl rows n bs c(Q:word 64->N->Prop):YdQ start sys bs arr ->(exists w prev,Yaz sys w prev) ->Yn sys hp ->YbR sys bo arr pl rows n bs c ->YD3 sys hp bs bo arr c Q ->YQ8 sys hp arr Q ->w2n bs+80<=w2n arr ->w2n(YD bs)+52<=w2n arr ->(forall b len,Q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->forall tx,Yn sys tx ->target_clear sys bs tx arr Q.
Proof.
intros Cache(w&prev&Live)H Cat(Low&VRows&_&_)Clear BsArr KeyArr Spot.
pose proof Cat as(_&_& (hi&lg&ob&old&fr&Hi0&_&_&_&_&_&Bind&Grp&_) &_).
assert(hi=hp)by(unfold Yn in H,Hi0;rewrite H in Hi0;now injection Hi0);subst hi.
intros tx Ht;assert(tx=hp)by(unfold Yn in H,Ht;rewrite H in Ht;now injection Ht);subst tx.
split;[|split;[|split]].
- intros b len I;pose proof(Spot b len I);lia.
- intros b len I;pose proof(Spot b len I);unfold YU;lia.
- exists w,prev;split;[exact Live|].
destruct Cache as(h1&world&item&H1&_&Wc&_&Gap).
pose proof Live as(h2&H2&_&_&_&W2).
assert(h1=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h1.
assert(h2=hp)by(unfold Yn in H,H2;rewrite H in H2;now injection H2);subst h2.
assert(prev=item).
{ pose proof Wc as(N1& (_&F1) &_&_&R1);pose proof W2 as(N2& (_&F2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite F1 in F2;injection F2 as E.
exact(Ya8 sys hp hp prev item(YaQ _ _ _ R2)(YaQ _ _ _ R1)(eq_sym E)). }
subst prev;intros b l c0 len Piece I.
destruct(Gap b l Piece)as[Early|(Late&_)].
+pose proof(Spot c0 len I);unfold YU;lia.
+pose proof(Clear world item Wc b l Piece Late c0 len I)as Z;unfold YU in*;lia.
- assert(ReadyOld:forall r,List.In r old ->YaC sys hp r)by(intros r I;exact(proj1(proj1 Grp r I))).
intros u Step h1 items O R r J b l c0 len Piece I.
pose proof(Spot c0 len I).
destruct(N.lt_ge_cases(w2n b)(w2n hp))as[Early|Late];[|unfold YU;lia].
destruct(Y6K sys u bs hp hp old Bind ReadyOld Step h1 items O R r J b l Piece Early)as(r0&I0&P0).
pose proof(VRows hp old Bind ReadyOld r0 I0 c0 len b l I P0)as Z;unfold YU in*;lia.
Qed.
Lemma YlsF(s:S)bs tx arr(A B:word 64->N->Prop):target_clear s bs tx arr A ->target_clear s bs tx arr B ->target_clear s bs tx arr(fun b len=>A b len \/B b len).
Proof.
intros(A1&A2& (w&p&La&A3) &A4)(B1&B2& (w2&p2&Lb&B3) &B4).
destruct(live_cache_unique s w p w2 p2 La Lb)as(<- & <-).
split;[intros b l[J|J];[exact(A1 b l J)|exact(B1 b l J)]|split;[intros b l[J|J];[exact(A2 b l J)|exact(B2 b l J)]|split]].
- exists w,p;split;[exact La|intros b k c l Sg[J|J];[exact(A3 b k c l Sg J)|exact(B3 b k c l Sg J)]].
- intros u Au h1 old B0 R r I b k c l Sg[J|J];[exact(A4 u Au h1 old B0 R r I b k c l Sg J)|exact(B4 u Au h1 old B0 R r I b k c l Sg J)].
Qed.
Lemma YlsG(s:S)bs tx arr(A B:word 64->N->Prop): (forall b len,B b len ->A b len) ->target_clear s bs tx arr A ->target_clear s bs tx arr B.
Proof.
intros Sub(C1&C2& (w&p&Lw&C3) &C4).
split;[intros b l J;exact(C1 b l(Sub _ _ J))|split;[intros b l J;exact(C2 b l(Sub _ _ J))|split]].
- exists w,p;split;[exact Lw|intros b k c l Sg J;exact(C3 b k c l Sg(Sub _ _ J))].
- intros u Au h1 old B0 R r I b k c l Sg J;exact(C4 u Au h1 old B0 R r I b k c l Sg(Sub _ _ J)).
Qed.
Theorem YlsH input ctxt s0 k high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->forall bo arr pl rows n bs c raw stable rcs first sys fin rv,YkX start bo pl bs c ->reached QG.entry_call start YaO first ->YbR first bo arr pl rows n bs c ->Yj first bo 40=Word raw ->Yj first bo 72=Word stable ->Yj first bo 32=Word rcs ->reached YaO first body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->high+1<=clock fin ->Ynq start sys bo arr pl rows n bs c ->YvI start bo arr pl rows n bs c raw stable rcs sys ->YOP start bo arr pl rows n bs c raw stable rcs sys fin ->YYH bo arr bs c raw sys ->YYH bo arr bs c raw fin.
Proof.
intros D start U P Seeds bo arr pl rows n bs c raw stable rcs first sys fin rv Places Rb Catf Praw Pst Prcs Path Run Cut StateS Lsys StepF Ks.
pose proof Lsys as(Entry0&ClearS&buf&Kb&SidesS).
destruct(Yls5 _ _ _ _ _ _ Ks)as(hr&buf1&d&m&cp&Ra).
pose proof Ra as(Hr&_&Kb1&_&_&_&_&_&RowsA&_&ClearR&RegionR&CacheR).
rewrite Kb in Kb1;injection Kb1 as<-.
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof Places as(b&Rb1&Pl1&Ws&Bs&Sw&Low&Sp&KeyLo&BoLo).
pose proof(Yfl start b first(proj1 M)Rb1 Rb)as ->.
pose proof Entry0 as(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Ready).
pose proof StateS as St.
pose proof St as((Cat&Cache&Link&Read&Order) &Archive&Addr).
pose proof(YjMQ input ctxt s0 k high D U P)as Operands.
pose proof(Operands bo arr pl rows n bs c sys fin rv Places Root Run Cut St)as Miss.
pose proof(YwP input ctxt s0 k high D U P Seeds)as Systems.
pose proof(evaluate_clock _ _ _ _ Run)as TRun.
destruct(Systems bo arr pl rows n bs c sys fin rv Places Root Run Cut St)as(Early&Join&Mark&LinkF&Refresh&Passed).
assert(SpBs:w2n YG<=w2n bs)by(pose proof(proj1 Cat)as(_&_&Q&_);lia).
destruct(Yj8h input ctxt s0 k first sys fin rv(high+1)bs pl rows n bo arr c D U1 P1 Rb Pl1 Root Run Cut SpBs Low KeyLo Early Join Mark LinkF Cat Refresh Passed Addr)as(StF&_).
pose proof StF as((CatF&CacheF&_&ReadF&_) &_).
pose proof(YjkM input ctxt s0 k sys bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs D Root KeyLo RCap SCap Ready)as Clear.
set(V:=YhX raw rdata rcap stable sdata scap)in*.
destruct(YFX start sys bs arr M Base Root Cache)as(w0&q0& (h0&H0&Al0&_)).
pose proof(YZ6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready)as VecS.
pose proof Ready as(_&hp&Lim&At&Rows&Rcs).
pose proof At as(Hp&_&SlotR&SlotS&FitR&FitS&HeadGap&DataGap&RegS&_).
assert(h0=hp)by(unfold Yn in H0,Hp;rewrite H0 in Hp;now injection Hp);subst h0.
assert(SidesV:Yjji V arr buf)by(intros b0 len J;exact(SidesS b0 len(proj2(Ypb _ _ _ _ _ _ _ _ _ _ b0 len VecS)J))).
pose proof(proj1 RegS)as LowV.
assert(HeadR:V raw 24)by(left;split;reflexivity).
assert(HeadS:V stable 24)by(right;right;left;split;reflexivity).
assert(hr=hp)by(unfold Yn in Hr,Hp;rewrite Hr in Hp;now injection Hp);subst hr.
set(W0:=fun b0 len=>Y0E(YpN sys bo)arr b0 len \/YOi sys d m b0 len).
pose proof(ClearR hp Hp Al0:YO9 W0 sys bs arr)as ClearW.
pose proof Cat as(_& (idx&ho&key&log&b1&tab&_&Sk&Jlog&_&KeyLow&KeyEnd&LogEnd&BoArr&_) &_).
destruct(YmX input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr0).
rewrite(proj1(proj1 Cat))in Bs0;injection Bs0 as<-;rewrite Addr0 in Sk;injection Sk as<-.
pose proof(w2n_lt arr)as ArrFit;pose proof(w2n_lt hp)as HpFit.
set(bx:=(n2w(w2n arr-88):word 64)).
assert(Bx:w2n bx=w2n arr-88)by(unfold bx;rewrite w2n_n2w;apply N.mod_small;lia).
  assert(Heads:w2n bo+88<=w2n raw/\w2n raw+24+128<=w2n arr/\w2n arr+128<=w2n stable).
{ pose proof(proj1(YjKd input ctxt s0 k sys(high+1)first bs pl rows n bo arr c D U1 P1 Rb Path ltac:(lia)Catf Ws))as Vec.
destruct Vec as(r0&count&logs&ld&st&da& (_&_&_&Fields) &_&S1&S2&S3&S4&S5&_).
destruct(Fields 40 logs ltac:(cbn;tauto))as(_&_&F1);destruct(Fields 72 st ltac:(cbn;tauto))as(_&_&F2).
change(Yj first bo 40=Word logs)in F1;change(Yj first bo 72=Word st)in F2.
rewrite Praw in F1;injection F1 as<-;rewrite Pst in F2;injection F2 as<-;lia. }
destruct Heads as(HRaw&HArr&HStable).
assert(ClearT:forall tx,Yn sys tx ->target_clear sys bs tx arr(fun b0 len=>W0 b0 len \/low_region bo arr b0 len)).
{ intros tx Ht.
pose proof(YlsE start sys hp bo arr pl rows n bs c(YOi sys d m)Cache(YFX start sys bs arr M Base Root Cache)Hp Cat RegionR CacheR ltac:(lia)ltac:(lia)ltac:(intros b0 len J;destruct(RowsA b0 len J)as(G1&_&G3&_);split;[exact G1|split;[rewrite(proj1 J);clear;lia|exact G3]])tx Ht)as TR.
refine(YlsG sys bs tx arr _ _ _(YlsF sys bs tx arr _ _(Clear tx Ht)TR)).
intros b0 len[[(J&_)|J]|J];[left;left;exact(proj1(Ypb _ _ _ _ _ _ _ _ _ _ b0 len VecS)J)|now right|left;now right]. }
assert(ArrHp:w2n arr+128<=w2n hp).
{ pose proof(proj2(proj2(proj1(ClearT hp Hp)bo _(or_intror(conj eq_refl eq_refl)))))as E;unfold Ydk in E;lia. }
assert(Band:forall b0 len,W0 b0 len ->w2n arr+128<=w2n b0/\forall key0,FLOOKUP(globals sys)Ybt=Some(ValWord key0) ->YU b0 len key0 64).
{ intros b0 len[(J0&Hi)|J];(split;[|intros key0 K0;rewrite Kb in K0;injection K0 as<-]).
- exact Hi.
- pose proof(proj1(Ypb _ _ _ _ _ _ _ _ _ _ b0 len VecS)J0)as J;destruct(SidesV b0 len J);unfold YU;lia.
- exact(proj1(RowsA b0 len J)).
- right;exact(proj1(proj2(RowsA b0 len J))). }
destruct(Yk6R W0 input ctxt s0 k first sys fin high bs pl rows n bo bx arr c rv D Rb Pl1 Path U P Cut Run Cat Cache KeyLo Low Miss Seeds Link Read Order ClearW ClearT Band ltac:(lia)ltac:(lia))as(before&mark&packet&h&Seen&Out&Inc&Hh&Past&KeepB&LowM&Later).
destruct(YjkL start sys fin rv(high+1)bs pl rows n bo arr c M Base U1 P1 Root Run Cut SpBs Join before mark packet h Seen Out Inc Hh)as(HeapF&DomM&ByteM&Kws&Kba&Kix&Kbk&MemF&PkEnd).
destruct(Later fin HeapF DomM ByteM Kws Kba Kix Kbk MemF)as(ClearF&KeptF&RegionF&CacheC).
destruct HeapF as(top&Ptop&AlT&HTop&Lim2).
pose proof(Past hp Hp)as PkLow.
assert(PkFit:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
pose proof(proj1 StepF)as LoopF.
assert(KbF:FLOOKUP(globals fin)Ybt=Some(ValWord buf)).
{ exact(eq_trans(Yap _ _(proj1 builder_key_checks)(body,sys)(YJ _ _(proj1 M)_ _ Root)ltac:(vm_compute;reflexivity)_ _ Run)Kb). }
refine(Yls6 _ _ _ _ _ _ top buf d m cp _).
refine(Yls9 start sys fin bo arr pl rows n bs c raw stable rcs hp top buf d m cp Lsys StepF Ptop _ Ra KbF _(fun _ _ _=>ClearF)(ex_intro(fun area=>Yiu fin(Yc0 area))_ ReadF)_ _).
- split;[lia|exact Lim2].
- intros b0 len a J Ca;exact(eq_trans(KeptF b0 len a(or_intror J)Ca)(KeepB b0 len a(or_introl(or_intror J))Ca)).
- refine(Yjjv fin top bs bo arr c W0 _(fun b0 len J=>or_intror J)(RegionF top bo c Ptop CatF _)).
intros b0 len[(J&_)|J];[exact(LowV b0 len(proj1(Ypb _ _ _ _ _ _ _ _ _ _ b0 len VecS)J))|exact(proj1 RegionR b0 len J)].
- intros w q Wt b0 len Seg Hi p l J;exact(CacheC top Ptop w q Wt b0 len Seg Hi p l(or_intror J)).
Qed.
End Qea4.
Module Qea5.
Import Qb9N Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbM QcC QbW Qew Qat QT QQ QJ Qay Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qlz Qmi QZa Q9x QwS QL9 Qbk Qbh QZA QN QaT Qcy Qcv Qc9O QW2 Q9w Qeo Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qlr Qda QZ Qaa Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Qda.
Import Q6M Q2P Qci0 QN3 Q9x Qlr QcnW Qb9N Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qma QQ QJ QN QEx Qau Qar Qbk Qbh Qiq QcD QZ Qaa Qat Qae QaT QbM Qad QDo Quo QPI QXl Qlz Qns Qeh QZD QWL Q1N QsG Q1T QcC Qa7.
Import QOq Qc3I Qeo Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QwS QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J Q9w QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qfk Qcv Qcy Qm9.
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
Import QcC Qbk QZ QT Qaa QKZ QQ Qbh QJ Qab Qar Qau Qae Qa7 Qcy.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 QbM Qeh QbW.
Local Opaque evaluate guestAst.
Import QDo Qew QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW Qeh Qeo QqC QcD QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QOq QiG QwK QbM Qa7 Qau QaT Qbh Qbk QbW Q1R Qcy Qcv Qeo QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QcC Qda QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qcv Qau Qcy.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QcC QZ QT QQ QbO QJ QN Qar Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK Qfk QaT Qay Qat Qau Qha Qad QjQ QccS Qab QZQ QbM.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF Qbh QN Qew Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcb Qcmt Qciu Qcms Qlz Qcmu Qns Qmi QDb QTu Qaa QfD Q9G Qfk QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qda Qtf QXg QLt Qlr QZ Qar.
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
Import QcC QbW Qew Qat QfA QT QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau Qay QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ Qeh QWD QVE QXq Qa7 Qcy QL9 QCx Qdr Qcv Qeo QbM QE3 QVS QUD QXX QXf Qbk QaT QYk QUE QPq Qtm Qh6 Qfk QrH QI2 QS1 Q4U QjQ Qlr QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QZ QT Qcb Quo Qma QqC QQ QJ QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qbh Qau Qa7 Qar QZ QaP QaN QJ Qab QQ Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO QJ QN Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qlz Qmi QrH QcC Qrv QzZ Qsf Qew QcD QGd QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QkH.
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
Import QN QQ QZ QaN Qb2 Qcb Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW Qeh Qeo QqC QcD QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3 Qlr.
Open Scope N_scope.
Import Qar QZ Qcb QOq QiG QwK QbM Qa7 Qau QaT Qbh Qbk QbW Q1R Qcy Qcv Qeo QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QcC Qda QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE Qew QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ.
Import SourceSemantics.
Import lemmas.
Import QZ Qev QcD.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qcb Qma QQ QJ QN QEx Qau Qar Qcy Qbk Qbh Qiq QcD QZ Qaa Qat Qa7 Qae QaT QbM QcC Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl QwS Qcy Qlz Qns Qeh Qeo Qcv QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QcC Qa7 QqC QQ1 QcqF QcD QJ QN QT QQ Qdz QbX QqP Qma Qcb Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS Qcb QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW Qeh Qeo QqC QcD QJ Qae Qaa Qab QQ QN QT Qad Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ Qcb QOq QiG QwK QbM Qa7 Qau QaT Qbh Qbk QbW Q1R Qcy Qcv Qeo QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QeN QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qaa QbX Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b Q17 QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh Qew QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qfk Qew QEz QWL QcY3 Qmi Qlz Qc3F Qcy Qcq8 Q0r.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ Qad Qbk QaT Qaa QaX Qb2 QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S Qdr Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3G Qc3I Qcb Qc3W QZ Qke Qc4 Qc3V QcD QQ1 Qrv Qc3X QOq Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw QdBx Qcq6 Qcpi QdSa QdSb.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdSb QdSc QdzL Qea2.
Local Opaque evaluate Yi guestAst.
  Theorem YlsI(start s t:S)bo arr pl rows n bs cell raw stable rcs hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->aligned 3 top ->aligned 3 hp ->w2n bs+80<=w2n(YD bs) ->w2n bs<=w2n arr ->w2n bs+80<=w2n bo ->memaddrs t=memaddrs s ->be t=be s ->Yj74 s t hp bs arr -> (forall k,List.In k(strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yj6s start s bo arr pl rows n bs cell ->Yj6s start t bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs s ->YOP start bo arr pl rows n bs cell raw stable rcs s t ->YYH bo arr bs cell raw s ->YYH bo arr bs cell raw t.
Proof.
intros M H T Span Altop Alhp0 KeyLo BsArr BsBo Dom Byte Frame Keys Base BaseT Loop Step Ks.
destruct(Yls5 _ _ _ _ _ _ Ks)as(hr&bufr&d&m&cp&Ra).
pose proof Ra as(Hr&_&Kbr&_&_&_&_&_&RowsA&_&ClearR&RegionR&CacheR).
assert(hr=hp)by(unfold Yn in Hr,H;rewrite Hr in H;now injection H);subst hr;clear Hr.
pose proof Base as(Cat&Cache&_).
pose proof(ClearR hp H Alhp0)as Arch.
revert M H T Span Altop KeyLo BsArr Dom Byte Frame Keys Cat Cache Arch.
intros M H T Span Altop KeyLo BsArr Dom Byte Frame Keys Cat Cache Arch;pose proof Arch as(ws&item&buf&last&hp0&dir&origin&packet&registry&regions&records&zones&X&Live&KeyB&Header&Saved&Sources&Rda&Clear&AwayP&Registry).
assert(WsT:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(apply Keys;now left).
assert(IdxTrue:FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true))by(apply Keys;right;now left).
assert(Names:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k In;apply Keys;right;right;exact In).
assert(IdxFalse:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Names;unfold Yha;cbn[List.In];tauto).
assert(BalT:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Names;unfold Yha;cbn[List.In];tauto).
assert(BufT:FLOOKUP(globals t)Ybt=FLOOKUP(globals s)Ybt)by(apply Names;unfold Yha;cbn[List.In];tauto).
pose proof Cat as((Bs&_) & (idx&Journal) &Indexed&h1&directory&parts&rec2&zones2&keybuf&floor&Dir&_&Address&Arr&KbName&KeyEnd&_).
pose proof(proj1 Dir)as P1;unfold Yn in P1,H;rewrite H in P1;injection P1 as<-.
change(Yn s hp)in H.
assert(OnlyS:forall x,Yn s x ->x=hp)by(intros x P;unfold Yn in P,H;rewrite H in P;now injection P).
assert(OnlyT:forall x,Yn t x ->x=top)by(intros x P;unfold Yn in P,T;rewrite T in P;now injection P).
assert(High:forall(c:word 64)l,w2n arr+128<=w2n c ->w2n c+l<=w2n hp ->forall a,YA c l a ->memory t a=memory s a).
{ intros c l Lo Hi a W;apply Frame;unfold YA in W;lia. }
  pose proof Cache as Cache0;destruct Cache as(h2&world&item1&P2&_&Wc&Place&Gap).
pose proof(OnlyS h2 P2)as ->.
pose proof Live as(h3&P3&Alhp&Cap&Wlo&Wc0).
pose proof(OnlyS h3 P3)as ->.
assert(Same:world=ws/\item1=item).
{ pose proof Wc as(N1&_);pose proof Wc0 as(N0&_);rewrite N0 in N1;injection N1 as<-.
split;[reflexivity|].
destruct(live_cache_unique s ws item ws item1 Live(ex_intro _ hp(conj H(conj Alhp(conj Cap(conj Wlo Wc))))))as(_&E);first[exact E|exact(eq_sym E)]. }
destruct Same as(-> & ->).
assert(LiveT:Yaz t ws item).
{ pose proof(YlB s hp ws item Wlo Wc)as Fit.
pose proof Wc as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top;split;[exact T|split;[exact Altop|split;[lia|split;[exact Wlo|]]]].
refine(YiR s t hp top ws item Wc(proj1 Span)WsT Dom Byte _).
intros b len a Reg W;pose proof(Fit b len Reg)as FitR.
destruct Reg as[(-> & ->)|Seg];[apply Frame;unfold YA in W;lia|].
destruct(Gap b len Seg)as[Early|[Late _]];[apply Frame;unfold YA in W;lia|exact(High b len Late ltac:(lia)a W)]. }
  pose proof Saved as(ws0&pl0&msg0&Group&Accounts&Private&Data&X88&BalS&GrowS&DomS&ByteS&KeptS).
assert(directory=dir)by(pose proof(proj1(proj2 Dir))as Q;rewrite BalS in Q;now injection Q);subst directory.
pose proof(GrowS hp H)as Hp0.
set(P:=YyB last hp0 dir registry regions X packet)in*.
assert(HighP:forall c l,P c l ->w2n arr+128<=w2n c/\w2n c+l<=w2n hp0).
{ intros c l J;destruct(Yivd X origin last hp0 registry regions packet dir Group Accounts c l J)as(L1&L2&L3&L4).
pose proof(L4 _ _ X88)as A;unfold YU in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(KeepP:Ycd P s t).
{ intros c l a J W;destruct(HighP c l J);exact(High c l ltac:(lia)ltac:(lia)a W). }
  pose proof Sources as(parts1&Buf1&Cover1&Pair1&Free1&CatL&Carry&Orig&OrigS&Named&Stored).
destruct(Stored hp H Header)as(st&NameS&WidthS&ReadyS&TargetS&LowS&CovS).
assert(HighS:forall c l,YV st c l ->w2n arr+128<=w2n c/\w2n c+l<=w2n hp).
{ intros c l J;pose proof(Ydn s hp st c l ReadyS J);lia. }
assert(KeepS:forall c l a,YV st c l ->YA c l a ->memory t a=memory s a).
{ intros c l a J W;destruct(HighS c l J);exact(High c l ltac:(lia)ltac:(lia)a W). }
assert(ReadyT:YaC t top st)by exact(YsI s t hp top st ReadyS(proj1 Span)Dom Byte KeepS).
assert(OnlyIx:forall h r,Yn t h ->FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq r)) ->YaC t h r ->r=st).
{ intros h r Hr Nr Rr;pose proof(OnlyT h Hr)as ->.
rewrite IdxTrue,NameS in Nr;injection Nr as Ad.
exact(Ya8 t top top r st(YaQ t top r Rr)(YaQ t top st ReadyT)(eq_sym Ad)). }
assert(HeaderT:YFE t bs).
{ exists st;refine(conj(eq_trans IdxTrue NameS)(conj(Yrl t top st(YaQ t top st ReadyT))_)).
intros w q Lq c l p k I J Up;destruct(live_cache_unique t ws item w q LiveT Lq)as(_&Eq0);subst q.
destruct Header as(r&N9&Read&Sepr).
assert(r=st).
{ rewrite NameS in N9;injection N9 as Ad;rewrite<-Read,<-Ad.
exact(Yrl s hp st(YaQ s hp st ReadyS)). }
subst r;exact(Sepr ws item Live c l p k I J Up). }
  pose proof Indexed as(h5&log5&bk5&items5&ix&P5&_&_&_&_&_&_&_&_&_&NameI&_&LateI&ReadyI&_&_).
pose proof(OnlyS h5 P5)as ->.
assert(KeepI:forall c l a,YV ix c l ->YA c l a ->memory t a=memory s a).
{ intros c l a J W;pose proof(Ydn s hp ix c l ReadyI J);exact(High c l ltac:(lia)ltac:(lia)a W). }
assert(ReadyIT:YaC t top ix)by exact(YsI s t hp top ix ReadyI(proj1 Span)Dom Byte KeepI).
  assert(KeepD:forall c l,YeE s hp dir parts rec2 zones2 c l ->forall a,YA c l a ->memory t a=memory s a).
{ intros c l J;destruct(YnP s hp dir parts rec2 zones2 Dir c l J)as(_&_&Roof).
pose proof(Yvq s hp dir parts rec2 zones2 floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address c l J)as Begin.
refine(High c l _ Roof);lia. }
assert(CarryST:Y4Z s t dir)by exact(YhYz s t hp top dir parts rec2 zones2 Dir M Dom Byte T(proj1 Span)BalT KeepD).
assert(Move:forall area,YdF s dir area ->YdF t dir area).
{ intros area Rd;refine(YirH s t dir area hp top parts rec2 zones2 ix Rd Dir NameI ReadyI M T(proj1 Span)Dom Byte BalT IdxFalse _).
intros c l[J|J]a W;[exact(KeepD c l J a W)|exact(KeepI c l a J W)]. }
  pose proof Registry as(z&h&rows0&peers&own&tx&Top&Prefix&More&Inners&Grow&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ& (GroupZ&_) &_&GapsZ&BoundZ&_&_&_&OwnBs&_).
pose proof(Grow hp H)as Hh.
pose proof(BoundZ _ _ OwnBs)as(Bs88&_&BsTop).
assert(KeepQ:forall q,List.In q(rows0++peers) ->YaC z h q ->Ycd(YV q)s t).
{ intros q I Rq c l a Seg W.
pose proof(Ydn z h q c l Rq Seg)as(L1&L2).
assert(L3:88<=w2n c)by(pose proof(proj1 Rq:sourceBase<=w2n(Yq q));assert(88<=sourceBase)by(vm_compute;discriminate);lia).
refine(Yj75 s t hp bs arr c l Frame L3 ltac:(lia)_ _ a W).
- exact(proj2(GroupZ q I)bs 80 c l OwnBs Seg).
- exact(GapsZ q I _ _ c l(conj eq_refl eq_refl)Seg). }
assert(CellsT:forall i,Yiwj i ->Yj t bs i=Yj s bs i).
{ intros i U;unfold Yj;apply Frame;destruct U;rewrite ?Yo by(pose proof(w2n_lt h);lia);lia. }
assert(ReadyRowsS:forall r,List.In r rows0 ->YaC s h r).
{ intros r I;refine(YsI z s h h r(ReadyZ r I)(N.le_refl _)Dom0 Byte0 _).
intros c l a J W;exact(Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)c l a J W). }
assert(RowsS:List.Forall2(YaU s bs)(block_rows++[YaJ])rows0).
{ refine(Yew3 z s bs _ rows0 rows0 _ RowsZ _).
- intros spec J;split;[now rewrite Dom0|].
apply Slots;apply in_app_or in J as[J|[<-|[]]];[exact(Yiwk spec J)|now right].
- clear;induction rows0 as[|r l IH];constructor;[repeat split;reflexivity|exact IH]. }
assert(Snap:forall y,account_snapshot s t bs y).
{ intros y;exact(YUy s t bs y h rows0 RowsS ReadyRowsS CellsT(fun r I=>KeepQ r(in_or_app _ _ _(or_introl I))(ReadyZ r I))). }
assert(Low88:88<=w2n bs)by exact Bs88.
refine(Yls6 _ _ _ _ _ _ top bufr d m cp _).
refine(Yls9 start s t bo arr pl rows n bs cell raw stable rcs hp top bufr d m cp Loop Step T Span Ra(eq_trans BufT Kbr)_ _ _ _ _).
- intros c l a J W;destruct(RowsA c l J)as(G1&_&G3&_);exact(High c l G1 G3 a W).
- intros x Px _;pose proof(OnlyT x Px)as ->.
exact(YjzW _ start s t bo arr pl rows n bs cell hp top M H T Span Altop KeyLo BsArr Dom Byte Frame Keys Cat Cache0 Arch).
- destruct BaseT as(_&_&_&Seed&_);eexists;exact Seed.
- refine(Yl2S s t hp top dir bo arr pl rows n bs cell _ M H T(proj1 Span)Dom Byte BalT IdxFalse _ Cat(proj1 BaseT)(Snap hp)_ RegionR).
+exists parts,rec2,zones2,ix;refine(conj Dir(conj NameI(conj ReadyI _))).
intros c l[J|J]a W;[exact(KeepD c l J a W)|exact(KeepI c l a J W)].
+intros c l J;destruct(RowsA c l J)as(G1&_&G3&_);split;[lia|split;[rewrite(proj1 J);clear;lia|exact G3]].
- exact(Yl2T s t hp top arr ws item _ H T Live LiveT CacheR).
Qed.
Theorem YlsJ(start s t:S)bo arr pl rows n bs cell raw stable rcs rv:mapped s ->w2n pl+64<=w2n bo ->w2n(YD bs)<=w2n bo ->w2n bs+80<=w2n(YD bs) -> (forall idx,YFl s bo arr idx ->w2n idx<8) ->(forall hp,Yn s hp ->aligned 3 hp) ->(forall hp,Yn t hp ->aligned 3 hp) ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Y0J s bo arr ->Ynq start s bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs s ->YOP start bo arr pl rows n bs cell raw stable rcs s t ->YYH bo arr bs cell raw s ->YYH bo arr bs cell raw t.
Proof.
intros M PlBefore KeyBo KeyLo Bound Al0 Al1 Run Sides(Base&_&_)Loop Step Ks.
pose proof(Yj8j start s t bo arr pl rows n bs cell rv M PlBefore ltac:(lia)Bound Al0 Run Base)as BaseT.
pose proof Base as(Cat&_).
pose proof Cat as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&Room&_&KeyEnd&_).
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Small.
pose proof(YcxG _ _ _ _ Journal)as Output.
pose proof Journal as(h0&key0&log0&bs0&tab0&Old&_&_&_&_&_&_&BoArr&Out&_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Out as(_&_& (q0&Q0&Fit&Hi) &_);rewrite H in Q0;injection Q0 as<-.
destruct(YedF s t hp bo arr idx rv M H Output Small Run)as(top&Gl&Grow&_&Foot).
pose proof(YedH s t hp bo arr idx rv M H Output Small Run)as Keep.
assert(T:Yn t top)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yl2Y start bo arr pl rows n bs cell raw stable rcs s hp Loop H)as Span.
pose proof(w2n_lt hp)as HpFit.
assert(Slot:w2n(arr+idx*n2w 16)%w=w2n arr+16*w2n idx).
{ unfold word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
assert(Slot8:w2n((arr+idx*n2w 16)+n2w 8)%w=w2n arr+16*w2n idx+8)by(rewrite Yo by(rewrite Slot;lia);lia).
assert(Cell64:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yo;lia).
refine(YlsI start s t bo arr pl rows n bs cell raw stable rcs hp top M H T ltac:(lia) (Al1 top T) (Al0 hp H)KeyLo ltac:(lia)ltac:(lia)Dom Byte _ _ Base BaseT Loop Step Ks).
- intros a L E W;refine(Keep a 8 E _ _ a _);[| |unfold YA;lia].
all:unfold YU;lia.
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[exfalso|reflexivity].
first[subst k|rewrite<-Eq in In|rewrite Eq in In];revert In;vm_compute;intuition discriminate.
Qed.
End Qea5.
Module Qea6.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QcC QbW Qew Qat QT Qag QQ Qaf QJ QG Qay QdS Q1U Q6v Qae Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qlz Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qlr Qda Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Qda.
Import Q6M Q2P Qci0 QN3 Q9x Qlr QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QgK QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW Q0P QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import Qah Qaw.
Import QcR.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qan Qma QQ Qaf Qc0 QJ QN QjB QEx Qau Qar Qiq Qb7 Qat QG QY Qcx Qae Qai QaT QdV Qvq QDo Quo QPI QXl Qlz Qns QdS QZD QWL Q1N QsG Q1T QcC Qa7.
Import Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QeF QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qfk Qm9.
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
Import QcC QT Qag QU Qan QKZ QQ Qai Qaf QJ Qab QeF QY Qar Qau QG Qae Qa7 Qcx.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac QbW.
Local Opaque evaluate guestAst.
Import QDo QeF Qew QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qb7 Qan Qag QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF Qcx QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Qcu QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Qvq QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG QjB Qc0 Qma.
Import alist.
Import Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QeF QcC Qda QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QcC QT Qag QU Qan Qah QQ QbO Qac Qai Qaf QJ QnN QY QN Qar QG Qae QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QeF QaN QcmM QcmK Qcx Qfk QaT Qay Qat Qau QdS Qha QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Qew Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QdS QaT Qan Qcs3 Qcs6 QTP Qcb QaJ Qcmt Qciu Qcms Qlz Qcmu Qns Qmi Qac QDb QTu QfD Q9G Qfk QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qda Qtf QXg QLt Qlr Qar.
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
Import QcC Qb7 QbW Qew Qat QfA QT QU Qan QJv QcR Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG Qay QAj Qae QdS QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr Qcx QE3 QVS QUD QXX QXf QaT QYk QdV QUE QPq Qtm Qh6 Qfk QrH Qayc Qag Qaf QY QI2 QS1 Q4U QjQ Qlr QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QcC QT Qag QU Qcb Qan Quo Qma QqC QQ Qai Qaf Qc0 QJ Qvq QeF QN Qau QG QjB Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 Qar QaP QaN QY QJ Qab QQ Qac Qw9 QiG QzE Qaf.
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
Import QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qlz Qmi QrH QcC Qrv QzZ Qsf Qew QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qcx Qb7 Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QaN Qb2 Qcb Qpl QcU QJ Qab QeF QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qc0 QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3 Qlr.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qb7 Qan Qag QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF Qcx QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Qcu QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Qvq QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG QjB Qc0 Qma.
Import alist.
Import Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QeF QcC Qda QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE Qew QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QgK QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW Q0P QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import QcR.
Import ffi.
Import QKQ.
Import QYx Qew QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qcb Qan Qma QQ Qaf Qc0 QJ QN QjB QEx Qau Qar Qiq Qb7 Qat QG QY Qcx QeF Qa7 Qae Qai QaT QdV QcC QsG Qvq QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qlz Qns QdS QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T QeF QcC Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qdz QbX QqP Qma Qc0 Qcb Qvt QCW Qae QeS QwK QiG QcqB QcqC.
Import QPS QdV Qcb QjB Qc0 QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qev Qay QkZ Que QfD Qw9 Qew Qb2 Qf3.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qb7 Qan Qag QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QeF Qcx QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Qcu QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Qvq QcC Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG QjB Qc0 Qma.
Import alist.
Import Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh Qew QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qsa Qcq8.
Import QN QT QJ Qaf QaN Qag ProtectedGlobal.
Import QQ QY QgK Qah QaT QG Qaw QU Qac QaX QeS QdT QeO Qab Qdz Qc0 QaJ Qai QaNV QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2 Qcq4.
Import Qdr QfR Qfk Qb7 Qew QEz Qc3c Qc3G Qc3X QaYh Qc3Y Qcb QcHt Qayc QRa QdV QcR Qcq5 QWL Qvq QeF QcY3 Qmi Qlz QcYH QjB Qcu QQ1 Qrv Qsf Q0r Qc3b QcXP Qda Qtf QciI QciJ QciC Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc.
Local Opaque evaluate Yi guestAst.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Import QdSb QdSc QdSd QdzL Qea2 Qea4.
Local Opaque evaluate Yi guestAst.
  Theorem YlsK input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell nib target raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out checked s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl -> (forall q,FLOOKUP(globals(YcG start))YaF=Some(ValWord q) ->w2n q+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YD bs) ->Ya s(strlit "target")target ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->w2n nib+64<=w2n target ->aligned 3 target ->YLo s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs+80<=w2n bo ->Ynq start s bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs s ->YOP start bo arr pl rows n bs cell raw stable rcs s t ->Ynq start t bo arr pl rows n bs cell ->YYH bo arr bs cell raw s ->YYH bo arr bs cell raw t.
Proof.
intros D start Out Site U P SpPl NibPl CellBs KeyLo Tg Nib NibT AlT Direct Visit Run Cut BsBo State Loop Step StateT Ks.
destruct(Yls5 _ _ _ _ _ _ Ks)as(hr&bufr&d&m&cp&Ra).
pose proof Ra as(Hr&_&Kbr&_&_&_&_&_&RowsA&_&ClearS&RegionR&CacheR).
pose proof State as((Cat&Cache&Link&Seed&Buffer) &Arch&AddrK).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as ExtAt.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(Yay _ _ _ _ Visit)as Ce.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YhQy start s e lower bo arr pl rows n bs cell M Base U P ltac:(lia)Root Direct Cat CellBs)as(tx&log&buf&dir&floor&target' &J&BufName&Floor&ArrBuf&AlB&High&Target&Addr&Ge&Ce0).
unfold Ya in Tg,Target;rewrite Tg in Target;injection Target as<-.
pose proof(YhR0 start s target M Base Root Tg)as Sp.
destruct(YcvA input ctxt s0 k s target D Root Tg)as(hdr&Name&Near).
pose proof(proj1(proj1 Cat))as Bs;rewrite Bs in Name;injection Name as<-.
let c:=base_const in assert(Spm:c<=w2n YG)by(vm_compute;discriminate).
let c:=base_const in assert(S96:96<=c)by(vm_compute;discriminate).
pose proof Cat as(_&_&_&h9&d9&parts9&records9&zones9&keybuf9&top9&_&_&_&_&_&KeyEnd&_).
assert(CatT:YbR t bo arr pl rows n bs cell).
{ refine(YhR7 input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P SpPl NibPl CellBs Cat Direct Visit Run Cut _).
destruct Direct as(mid0&ls0&rt0&Fr&En& ->).
refine(Yx4 mid0(set_locals ls0(dec_clock mid0))bo arr pl rows n bs cell(YI _ _ _ _ Fr Ms)eq_refl _).
refine(Ye9z start s mid0 lower bo arr pl rows n bs cell M Base U P _ _ Fr Cat); [change(clock(set_locals ls0(dec_clock mid0)))with(clock mid0-1)in Ct;lia|eapply reached_child;[exact Root|apply seq_left_run]]. }
pose proof(YhR6 s e t rv Ms Direct Run)as Globs.
destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
set(e:=set_locals ls(dec_clock mid))in*.
assert(Ts0:lower<=clock s)by lia.
assert(FreshAt:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YHC bs pl rows n bo arr tx log buf cell dir floor e mid eq_refl(conj Ge Ce0))as(Gm&Cm).
pose proof(YhZO start s mid lower bs pl rows n bo arr tx log buf cell dir floor(Yc0(Yh3 s))Seed M Base FreshAt U P Ts0 Fresh Cat Gm Cm)as Early.
destruct(YibJ bs pl rows n bo arr tx log buf cell dir floor(Yc0(Yh3 s)tx)CellBs High ltac:(lia)KeyEnd ltac:(lia)input ctxt s0 k out e t target lower rv(fun _=>True)D Out ExtAt(YibF bs pl rows n bo arr tx log buf cell dir floor(Yc0(Yh3 s)tx)mid e eq_refl(conj Gm Early))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Addr U P(fun _ _ _ _=>Logic.I)Logic.I(fun _ _ _ _ _ _ _ _=>Logic.I)Run Cut)as((Gt&WithinT) &_).
pose proof Gt as(ht&oldt&fresht&Ht&Alt&Hit&_&TxT&BsT&TsT&BlT&TxRows&_&GrT&_).
assert(Gmbs:FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx))by(pose proof Gm as(_&_&_&_&_&_&_&_&B9&T9&_);exact(conj B9 T9)).
  assert(Links:Yaw mid).
{ apply(Yhpy start s mid lower M Base FreshAt U P Ts0 Fresh);intros block h1 Bg Hh;rewrite Bs in Bg;injection Bg as<-.
split;[lia|split;[|exact Link]].
destruct(Ytq start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&H&TsMid&_).
pose proof Gm as(_&_&_&_&_&_&BsEnd0&_&_&Tm&_).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;rewrite Tm in TsMid;injection TsMid as<-;exact BsEnd0. }
assert(LinksT:Yaw t).
{ exact(Yiqr input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt Ge Ce0 ltac:(lia)Nib NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(lia)Near Addr U P(Ycb mid e eq_refl Links)Run Cut). }
pose proof(proj2(proj2(LinksT bs tx BsT TsT)))as LinkT.
  pose proof Cache as(h0&world0&item0&H0&Work0&Wc0&Place0&Gap0).
destruct(prior_cache_allocate start s mid lower bs pl rows n bo arr tx log buf M Base U P FreshAt Ts0 Fresh(catalog_entry_prior input ctxt s0 k out _ s bs bo arr pl rows n cell log D Out Site Cat J Cache)Gm)as(world&item&Work&Ready&Place&Gap&Layout).
pose proof Gm as(_&_&_&_&_&_&_&_&_&TsM&_).
pose proof(Yj8w start s mid lower tx world item M Base U P Ts0 FreshAt Fresh TsM Work Ready)as LiveS.
let c:=base_const in assert(Wlo:c<=w2n world)by(pose proof(proj1 Work);lia).
assert(Query:Yibh bs target(Yop world item))by(left;lia).
destruct(Yj8p input ctxt s0 k out e t lower bs pl rows n bo arr tx log buf world item target rv(Yop world item) (fun _ _ H=>H)D Out ExtAt U P Cut KeyLo ltac:(lia)Work Ready Place(fun b len Seg=>proj1(Gap b len Seg))Layout Addr Query Run)as((_&_&Apart) &ReadyT&PlaceT).
assert(WcT:YbY t ht world item).
{ exact(YzS t t tx ht world item ReadyT ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(LiveT:Yaz t world item)by(exists ht;exact(conj Ht(conj Alt(conj Hit(conj Wlo WcT))))).
assert(Same:world0=world/\item0=item).
{ destruct LiveS as(h1&H1&A1&C1&L1&W1).
refine(live_cache_unique s world0 item0 world item _(ex_intro _ h1(conj H1(conj A1(conj C1(conj L1 W1)))))).
unfold Yn in H0,H1;rewrite H0 in H1;injection H1 as<-.
exists h0;split;[exact H0|split;[exact A1|split;[exact C1|split;[pose proof(proj1 Work0);lia|exact Wc0]]]]. }
destruct Same as(-> & ->).
pose proof Gm as(hm&_&_&_&_&_&_&TxHm&_).
destruct(Ytq start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&Hb&TsMid&_&DomM&ByteM&KeepM).
rewrite TsM in TsMid;injection TsMid as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
assert(Low:88<=w2n bs)by lia.
assert(BsTx:w2n bs+80<=w2n tx)by lia.
assert(TxHt:w2n tx<=w2n ht)by(pose proof Gt as(h7&_&_&P7&_&_&_&F7&_);unfold Yn in P7,Ht;rewrite Ht in P7;injection P7 as<-;lia).
pose proof(YiZI s mid bs pl rows n bo arr tx(proj1(proj2(proj2 Cat)))Hb Low BsTx DomM ByteM KeepM)as SnapM.
pose proof(Yd3 s mid e bs tx eq_refl SnapM)as SnapE.
assert(Snap:account_snapshot s t bs tx).
{ refine(Ycg s e t bs tx SnapE _).
exact(Yiqt input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt Ge Ce0 ltac:(lia)Nib NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(lia)Near Addr U P(Ycb mid e eq_refl Links)Run Cut). }
assert(Tar:Yj8q s t bs tx arr).
{ intros q Clear c len x Seg Cell.
pose proof(target_ext_code s q input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt(Yiqp e bs pl rows n bo arr tx log buf target Ge ltac:(lia)Near)Ce0 ltac:(lia)Nib ltac:(lia)ltac:(lia)NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear SnapE(proj1(Ycb mid e eq_refl Links bs tx(proj1 Gmbs)(proj2 Gmbs)))Run Cut c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg);unfold YA in Cell.
exact(eq_trans Same(KeepM x ltac:(lia)ltac:(lia))). }
assert(Fields:Yb6 t tx)by exact(proj1(LinksT bs tx BsT TsT)).
assert(AlTx:aligned 3 tx)by(destruct(fresh_tx_site_heap start s Qc0.fresh_tx_call M Base eq_refl FreshAt)as(h8&P8&_&_&A8);unfold Yn in Hb,P8;rewrite Hb in P8;injection P8 as<-;exact A8).
assert(hr=tx)by(unfold Yn in Hr,Hb;rewrite Hr in Hb;now injection Hb);subst hr;clear Hr.
assert(KeyBo:w2n(YD bs)+64<=w2n bo/\w2n bo+88<=w2n arr).
{ pose proof Cat as((Bs1&_) & (idx&h9' &key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(YoU input ctxt s0 k out checked s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-;lia. }
set(X:=fun b len=>(YpN s bo b len \/low_region bo arr b len) \/YOi s d m b len).
pose proof(YlsF s bs tx arr _ _(Yl2e start s bo arr pl rows n bs cell raw stable rcs(YoU input ctxt s0 k out checked s D Out Site) (ex_intro _ world(ex_intro _ item LiveS))KeyLo Loop tx Hb) (YlsE start s tx bo arr pl rows n bs cell(YOi s d m)Cache(ex_intro _ world(ex_intro _ item LiveS))Hb Cat RegionR CacheR ltac:(lia)ltac:(lia)ltac:(intros b0 len J1;destruct(RowsA b0 len J1)as(G1&_&G3&_);split;[exact G1|split;[rewrite(proj1 J1);clear;lia|exact G3]])tx Hb))as ClearX;fold X in ClearX.
assert(KeepX:Ycd X s t).
{ intros c len x Seg Cell.
pose proof(Qd3M.target_ext_code s X input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt(Yiqp e bs pl rows n bo arr tx log buf target Ge ltac:(lia)Near)Ce0 ltac:(lia)Nib ltac:(lia)ltac:(lia)NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P ClearX SnapE(proj1(Ycb mid e eq_refl Links bs tx(proj1 Gmbs)(proj2 Gmbs)))Run Cut c len x Seg Cell)as Same.
pose proof(proj1 ClearX c len Seg);unfold YA in Cell.
exact(eq_trans Same(KeepM x ltac:(lia)ltac:(lia))). }
pose proof(ClearS tx Hb AlTx)as ClearA.
pose proof ClearA as(w1&i1&b1&last1&h1&dir1&or1&pk1&rg1&rn1&rc1&zn1&X1&Liv1&_&_&Sav1&_&_&Clr1&_).
pose proof Sav1 as(_&_&_&_&_&_&_&_&Bal1&_).
pose proof(Yj8r s t bo arr pl rows n bs cell tx dir1 _ Cat Hb Bal1 Seed KeyLo(Clr1 tx Hb)Tar)as Kept1.
assert(Names:forall k0,List.In k0 Yha ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0).
{ intros key In;destruct(Globs key In)as(A&B);first[exact(eq_trans B A)|congruence]. }
assert(NamesB:forall k0,List.In k0(Yaf true::Yha) ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0).
{ intros key[<-|In];[|exact(Names key In)].
refine(eq_trans(Yap _ _(YT1 true)(ext,e)(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out ExtAt))(proj2 Yj8v)_ _ Run)_).
exact(Yap _ _(YT1 true)(Qc0.fresh_tx_call,s)(proj1 Ms)(proj1 Yj8v)_ _ Fresh). }
assert(BufT:FLOOKUP(globals t)Ybt=FLOOKUP(globals s)Ybt)by(apply Names;unfold Yha;cbn[List.In];tauto).
assert(BalT:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Names;unfold Yha;cbn[List.In];tauto).
assert(IdxT:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Names;unfold Yha;cbn[List.In];tauto).
refine(Yls6 _ _ _ _ _ _ ht bufr d m cp _).
refine(Yls9 start s t bo arr pl rows n bs cell raw stable rcs tx ht bufr d m cp Loop Step Ht ltac:(lia)Ra(eq_trans BufT Kbr)_ _ _ _ _).
- intros b0 len0 a0 Jv0 Wv0;exact(KeepX b0 len0 a0(or_intror Jv0)Wv0).
- intros hf Hf Alf0;assert(hf=ht)by(unfold Yn in Hf,Ht;rewrite Ht in Hf;now injection Hf);subst hf.
refine(Yl2U _ s t bo arr pl rows n bs cell tx ht Ms Hb Ht ltac:(lia)KeyLo(eq_trans DomT DomM)(eq_trans ByteT ByteM)NamesB Cat Seed _ Snap Tar _ ClearA).
+intros w0 q0 Lq0;destruct(live_cache_unique s world item w0 q0 LiveS Lq0)as(<- & <-);exact LiveT.
+intros w0 q0 Inner0 Lq0 Reg0;destruct(live_cache_unique s world item w0 q0 LiveS Lq0)as(<- & <-).
refine(Yj8s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)tx world item Inner0 Hb eq_refl(eq_trans DomT DomM)(eq_trans ByteT ByteM)LiveS Reg0 Snap Tar Gt Fields Low KeyLo ltac:(lia)ltac:(lia)_).
exact Apart.
- destruct StateT as((_&_&_&SeedT&_) &_);eexists;exact SeedT.
- refine(Yl2S s t tx ht dir1 bo arr pl rows n bs cell _ Ms Hb Ht TxHt(eq_trans DomT DomM)(eq_trans ByteT ByteM)BalT IdxT Kept1 Cat CatT Snap _ RegionR).
intros c l J1;destruct(RowsA c l J1)as(G1&_&G3&_);split;[lia|split;[rewrite(proj1 J1);clear;lia|exact G3]].
- exact(Yl2T s t tx ht arr world item _ Hb Ht LiveS LiveT CacheR).
Qed.
End Qea6.
Module Qea7.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbW Qat QT Qag QQ Qaf QJ QG Qay Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qby Qgj QgK QaX Qax QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW Q0P QhS Qms Qhi Qgq Qj0 Qh8.
Import Qay.
Import Qah Qaw QaD.
Import QhD.
Import QKQ.
Import QdM QYx QSx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qma QQ Qaf Qc0 QJ QN Qaz QEx Qau Qiq QcD QZ Qat QG QY Qae Qai QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3T Qc3H QagX Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT Qag QU QKZ QQ Qai Qaf QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac QbW.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag QU Qah QQ QbO Qac Qai Qaf QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qaz QaN QcmM QcmK QaT Qay Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOy QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import QbW Qat QfA QT QU QJv Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG Qay QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qayc Qag Qaf QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag QU Qcb Quo Qma QqC QQ Qai Qaf Qc0 QJ QN Qau QG Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QY QJ Qab QQ Qac Qak Qad QaD Qw9 QiG QzE Qaf.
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
Import QaD QZ QaN QQ QbO Qac QJ Qfn QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW Qay QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QcD QGd Qaw Qah QuX Qm9 QI2 QXZ QOy QMq Qk4 QAy Qby Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QZ QaN Qb2 Qcb Qpl QcU Qak QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qc0 QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz Qk4 QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal Qby Qgj QgK QaX Qax QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW Q0P QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QG Qaz QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ QaD Qev QcD.
Import alignment.
Import QhD.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QdM QYx QSx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag QU Qcb Qma QQ Qaf Qc0 QJ QN Qaz QEx Qau Qiq QcD QZ Qat QG QY Qa7 Qae Qai QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QcD QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak Qdz QbX QqP Qma Qc0 Qcb Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC QEm.
Import QPS Qcb Qc0 QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QcD QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qaf Qac Qad Qag Qev Qay QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae Qax.
Import QZ Qag QbX Qak Qac Qc4 Qgv QaN Qab QWS QdM QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QaD QbO Qfn Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qc0 Qma.
Import alist.
Import Qaz Qdz QeO Qo4.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qr3 Qsa Qcq8.
Import QN QT QJ Qaf QaN Qag ProtectedGlobal.
Import Qaz QQ QY Qby QgK Qad Qah QaT QG Qaw QU Qax Qac Qak QaX QeS QdT QeO Qab Qdz Qc0 QaJ Qai QaYU QaNV QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R Qc3P.
Import Qaaq Qc3C QEm Qc39 Qc3E Qc3D Qc3I Qc3W QZ Qke Qc4 Qc3V QcD.
Import Qk4 QdM Qfn Qat2 QaD Q6D Qp8 QKZ QwK Qc3d Qc3T Qc3H Qh6 QcvM QXm QcqA QPS Qcq9 QcU QAy QdEN QdEM QUF Qgj QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3c Qc3G Qc3X Qc3Y Qcb Qayc QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qc3b Qtf Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe.
Local Opaque evaluate Yi guestAst.
Import QaZJ Qax Q7m.
Local Definition sourceBase:N:=ltac:(let c:=base_const in exact c).
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import QdSf QdzL Qea2 Qea4 Qea5 Qea6.
Local Opaque evaluate Yi guestAst.
  Section Kept.
Context(start:S)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
  Definition band_state(s:S):=Ynq start s bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s0 s/\YYH bo arr bs cell raw s.
Local Abbreviation R s:=(band_state s).
Lemma band_state_frame(s t:S):mapped s ->Yl t=Yl s ->R s ->R t.
Proof.
intros M E(A&St&Kr);destruct Geo as(KeyLo&BoLo&L&_).
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E A(proj1 St))as(B&St2).
split;[exact B|split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s t L St St2)|]].
exact(Yls8 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t M E(conj A(proj1 St))Kr).
Qed.
Local Abbreviation level s:=(forall hp,Yn s hp ->aligned 3 hp).
Lemma alloc_band_state s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->R t.
Proof.
intros M Arg Al Run(Cat&St&Kr);destruct Geo as(KeyLo&BoLo&L&_).
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(YdU s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(T:Yn t(Yac h(n2w 8)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Span:w2n h<=w2n(Yac h(n2w 8))<=w2n Yy)by(specialize(Grow Hi);lia).
assert(Lev:aligned 3(Yac h(n2w 8)) ->aligned 3 h)by(intros _;exact(Al h H)).
assert(Keep:YY7 s t h bs)by(intros a _ _ _;exact(f_equal(fun m=>m a)Mem)).
assert(Keys:forall k,List.In k(strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name Member;rewrite G,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
destruct(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h _ M H T Span Lev D B Keep Keys Cat(proj1 St))as(X1&X2).
split;[exact X1|split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s t L St X2)|]].
exact(Yls7 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s t h _ M H T Span Lev D B Keep Keys(conj Cat(proj1 St))Kr).
Qed.
Lemma checked_ready_forward_band ready wrapper:mapped ready ->level ready ->follows_route Y9i YNd ready YU9 wrapper ->R ready ->R wrapper.
Proof.
intros M Al Route Cat;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq YcvL YcvM)ready YcvM mid)in Step;inversion Step;subst.
match goal with H:evaluate(YcvL,_)=(None,_) |- _=>apply YcvN in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YO8)ready YO8 wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(band_state_frame ready en M eq_refl Cat));pose proof(alloc_band_state en fin rv M eq_refl Al Run Se)as Last;eapply(band_state_frame fin _(YI _ _ _ _ Run M));[reflexivity|exact Last]end.
Qed.
Definition ext_keeps_band s lower:=forall e fin rv,YLo s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->R fin/\level fin.
Theorem checked_prefix_band s sys lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band s lower ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->R sys.
Proof.
intros M B U P Ext At Visit Cut Cat.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhPx s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhQA wrapper sys(YJ _ _(proj1 Ms)_ _(YdG _ _ _ _ _ Way))Last)as Exit.
pose proof(Yay _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Y9i) (Seq Qo4.fresh_tx_call YcuN)s YU9 wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YNd)mid YNd z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc0.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdG _ _ _ _ _ Rest)as W.
pose proof(Yay _ _ _ _ W);pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YLo s en)by(unfold YLo;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(band_state_frame fin ready Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(checked_ready_forward_band ready wrapper Mr Level Rest Rc)as Wc;exact(band_state_frame wrapper sys(path_mapped _ _ _ _ Mr(YdG _ _ _ _ _ Rest))Exit Wc)end end.
Qed.
End Kept.
Theorem checked_return_band input ctxt d0 k entry t lower v bo arr pl rows n bs cell raw stable rcs s0 cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some d0 ->let start:=set_clock k d0 in phase_start start s0 bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start checked entry ->evaluate(checked,entry)=(Some(panSem.Return v),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->ext_keeps_band start bo arr pl rows n bs cell raw stable rcs s0 entry lower -> (forall en fin rv,reached checked entry unchecked en ->evaluate(unchecked,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Ysi en bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 en ->Ysi fin bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 fin) ->Ysi entry bo arr cap ->band_state start bo arr pl rows n bs cell raw stable rcs s0 entry ->Ysi t bo arr cap/\band_state start bo arr pl rows n bs cell raw stable rcs s0 t.
Proof.
intros D start Geo Root Run Cut U P Ext Return(idx&Small&Table)C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst d0 D)|exact(YQ guestAst _ d0 D)]).
destruct(YhQ5 entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdG _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhQx w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(reached_trans _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:band_state start bo arr pl rows n bs cell raw stable rcs s0 en).
{ exact(checked_prefix_band start bo arr pl rows n bs cell raw stable rcs s0 Geo entry en lower M(Yab _ _ _ D)U P Ext Root Reach ltac:(lia)C). }
pose proof(YhQ7 input ctxt d0 k entry w last v bo arr idx lower D Root Way Body ltac:(lia)U P Table)as Ordered.
rewrite<-forward_site_shape in Way.
pose proof(YhPq input ctxt d0 k entry w lower bo arr idx D Root Way ltac:(pose proof(evaluate_clock _ _ _ _ Body);lia)U P Ordered)as Tw.
assert(Te:Ysi en bo arr cap).
{ exists idx;split;[exact Small|].
exact(Ye5m w en bo arr idx(f_equal memory EntryFrame)(f_equal globals EntryFrame) (f_equal memaddrs EntryFrame)(f_equal be EntryFrame)Tw). }
destruct(Return en fin rv Reach Eval ltac:(lia)Te Ce)as(Tf&Cf).
assert(Final:Yl t=Yl fin)by(now rewrite Frame).
split;[exact(counted_same bo arr fin t cap(f_equal memory Final)(f_equal globals Final)(f_equal memaddrs Final)(f_equal be Final)Tf)|].
exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo fin t(YI _ _ _ _ Eval(path_mapped _ _ _ _ Mw Local))Final Cf).
Qed.
Definition only_memcpy(f:mlstring):=bool_decide(f=strlit "memcpy").
Lemma memcpy_heap:forallb(entry_ok(strlit "heap_ptr")only_memcpy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap:keeps_key(strlit "heap_ptr")only_memcpy QaZJ.Ycwu=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma append_leaves_aligned(s t:S)ret:mapped s ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return ret),t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros M Run hp Hp.
change(evaluate(DecCall(strlit "blob")One(strlit "alloc")[QaZJ.Ycws]QaZJ.Ycwu,s)=(Some(panSem.Return ret),t))in Run.
destruct(Qax.Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Payload& ->).
cbn[extra.OPT_MMAP]in Args.
destruct(eval s QaZJ.Ycws)as[size|]eqn:Sz;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
assert(Word:exists w,size=ValWord w).
{ revert Sz;unfold QaZJ.Ycws;clear;intro Sz;cbn[eval extra.OPT_MMAP]in Sz;repeat match type of Sz with context[match ?x with _=>_ end]=>destruct x;try discriminate Sz end;injection Sz as<-;eexists;reflexivity. }
destruct Word as(w& ->).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z w val(proj1 M)eq_refl Call)as(p&_&_&_&_&_&Gb)end.
set(b:=set_var(strlit "blob")val(set_locals(locals s)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Call M)).
pose proof(Yap(strlit "heap_ptr")only_memcpy memcpy_heap(QaZJ.Ycwu,b)(proj1 Mb)payload_heap _ _ Payload)as Kh.
cbn[snd]in Kh;unfold Yn in Hp.
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Kh in Hp;change(globals b)with(globals z)in Hp;rewrite Gb,FLOOKUP_UPDATE in Hp.
injection Hp as<-;exact(Qlf.Yl7 _ _).
Qed.
  Lemma guarded_append_aligned(s t:S)bo arr cap g args:mapped s ->cap<8 ->Ysi s bo arr cap ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip,s)=(None,t) ->forall hp,Yn t hp ->aligned 3 hp.
Proof.
intros Ms _ _ Al Run hp Hp.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(Al hp Hp)].
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
exact(append_leaves_aligned(set_locals ls(dec_clock s))z rv Ms Body hp Hp).
Qed.
Section Walk.
Context(start:state 64 HostMemory.HostMemory)(lower:N)(bo arr pl rows n bs cell raw stable rcs:word 64)(s0:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Hypothesis BlockLow:w2n(YD bs)<=w2n bo.
Hypothesis PlBo:w2n pl+64<=w2n bo.
Hypothesis Geo:phase_start start s0 bo arr pl rows n bs cell raw stable rcs.
Local Abbreviation K s:=(band_state start bo arr pl rows n bs cell raw stable rcs s0 s).
Local Abbreviation counted s cap:=(Ysi s bo arr cap).
Lemma k_frame(s t:state 64 HostMemory.HostMemory):mapped s ->Yl t=Yl s ->K s ->K t.
Proof. exact(band_state_frame start bo arr pl rows n bs cell raw stable rcs s0 Geo s t). Qed.
Lemma count_frame(s t:state 64 HostMemory.HostMemory)cap:Yl t=Yl s ->counted s cap ->counted t cap.
Proof. intros E;exact(counted_same bo arr s t cap(f_equal memory E)(f_equal globals E)(f_equal memaddrs E)(f_equal be E)). Qed.
  Lemma guarded_append_band(s t:state 64 HostMemory.HostMemory)cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in mapped s ->cap<8 ->counted s cap ->(forall hp,Yn s hp ->aligned 3 hp) ->K s ->evaluate(If g call panLang.Skip,s)=(None,t) ->K t.
Proof.
intros call Ms Cap Count Al(A&St&Kr)Run.
pose proof(guarded_append_aligned s t bo arr cap g args Ms Cap Count Al Run)as AlT.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exact(conj A(conj St Kr))].
unfold call in Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:counted en cap)by exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count).
assert(Bound:forall idx,YFl en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhQu en bo arr cap idx EnCount J);lia).
pose proof(k_frame s en Ms eq_refl(conj A(conj St Kr)))as(Aen&Sen&Ken).
pose proof(Yl2d start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen))as St2.
pose proof(YlsJ start en z bo arr pl rows n bs cell raw stable rcs rv Ms PlBo BlockLow KeyLo Bound Al AlT Body(phase_apart start s0 en bo arr pl rows n bs cell raw stable rcs Geo Sen)Aen(proj1 Sen)St2 Ken)as Kz.
pose proof(Yj8k start en z bo arr pl rows n bs cell rv Ms PlBo BlockLow KeyLo Bound Al Body Aen)as Az.
refine(k_frame z(set_locals(locals s)z)(YI _ _ _ _ Body Ms)eq_refl(conj Az(conj _ Kz))).
exact(YXv _ _ _ _ _ _ _ _ _ _ _ s0 en z(proj1(proj2(proj2 Geo)))Sen St2).
Qed.
Definition tail_ok cap(p:prog 64):=forall(s t:state 64 HostMemory.HostMemory)v,reached QG.entry_call start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s cap ->K s ->K t.
Lemma tail_guard cap g args q:cap<8 ->tail_ok(cap+1)q ->tail_ok cap(Seq(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaE(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)q s t v eq_refl Run)as(u&First&Rest).
assert(AtG:reached QG.entry_call start(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(AtQ:reached QG.entry_call start q u)by(eapply reached_child;[exact At|apply seq_right_run;exact First]).
refine(Tail u t v AtQ Rest Cut(YhQB s u bo arr cap g args Ms Small C First) (guarded_append_band s u cap g args Ms Small C _ V First)).
exact(Yj96 start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)AtG).
Qed.
Hypothesis Checked:forall cap(s t:state 64 HostMemory.HostMemory)rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->K s ->counted t cap/\K t.
Lemma tail_checked cap k args q:cap<=4 ->tail_ok cap q ->tail_ok cap(DecCall k One(strlit "process_checked_system_transaction")args q).
Proof.
intros Small Tail s t v At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&rv&mid&last&Args&Look&AtC&Body&AtQ&Rest&Fr&Cl).
assert(Fn:FLOOKUP Yi(strlit "process_checked_system_transaction")=Some([(strlit "target",One)],(checked_body,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Tm:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest)as Q;change(clock last<=clock mid)in Q;lia).
destruct(Checked cap _ mid rv Small AtC Body Tm(count_frame s(set_locals ls(dec_clock s))cap eq_refl C)(k_frame s(set_locals ls(dec_clock s))Ms eq_refl V))as(Cm&Vm).
pose proof(YI _ _ _ _ Body Ms)as Mm.
pose proof(Tail _ last v AtQ Rest ltac:(lia)(count_frame mid(set_var k rv(set_locals(locals s)mid))cap eq_refl Cm)(k_frame mid(set_var k rv(set_locals(locals s)mid))Mm eq_refl Vm))as Vl.
exact(k_frame last t(YI _ _ _ _ Rest Mm)Fr Vl).
Qed.
Lemma tail_return cap e:tail_ok cap(panLang.Return e).
Proof.
intros s t v At Run Cut C V;exact(k_frame s t(path_mapped _ _ _ _ M At)(Yj6 _ _ _ _ Run)V).
Qed.
Lemma tail_requests:tail_ok 0 Ysl.
Proof.
let p:=eval vm_compute in Ysl in change Ysl with p.
repeat first[apply tail_guard;[lia|]|apply tail_checked;[lia|]|apply tail_return].
Qed.
Lemma request_body_keeps_band(s t:state 64 HostMemory.HostMemory)v:reached QG.entry_call start Yg4 s ->evaluate(Yg4,s)=(Some(panSem.Return v),t) ->lower<=clock t ->counted s 0 ->K s ->K t.
Proof.
intros At Run Cut C V;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Run)as(x1&z1&_&A1&E1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 E1)as(x2&z2&_&A2&E2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 E2)as(x3&z3&_&A3&E3& ->).
lazymatch type of A3 with reached _ _ _ ?st=>set(s1:=st)in*end.
assert(Ms1:mapped s1)by exact Ms.
assert(V1:K s1)by exact(k_frame s s1 Ms eq_refl V).
assert(C1:counted s1 0)by exact(count_frame s s1 0 eq_refl C).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ A3 E3)as(vs&pc&ls&rt&value&fin&last&Args&Look&_&Body&AtQ&Rest&Fr&Cl).
change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(LsN:FLOOKUP ls(strlit "n")=Some(ValWord(n2w 8))).
{ unfold lookup_code in Look;rewrite(proj1 Ms1),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _;reflexivity|discriminate Look]. }
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?e)=_=>destruct(YdU e fin(n2w 8)value(proj1 Ms1)LsN Body)as(hp&H&Grow&Hi& -> &Mem&G)end.
pose proof V1 as((((_& (idx&Journal) &_) &_) &_) &St1&Kr1).
pose proof Journal as(old&key&lg&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s1 hp)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ AtQ Rest)as(y1&w1& [= <-] &B1&F1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B1 F1)as(y2&w2& [= <-] &B2&F2& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ B2 F2)as(y3&w3& [= <-] &B3&F3& ->).
lazymatch type of B3 with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M B3).
assert(Inv:Yd2c s1 en hp).
{ exists hp,(n2w 0),(n2w 0),(Yac hp(n2w 8)).
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
change(evaluate(Seq QaYo.request_loop Ysl,en)=(Some(panSem.Return v),w3))in F3.
assert(Split:exists u,evaluate(QaYo.request_loop,en)=(None,u) /\evaluate(Ysl,u)=(Some(panSem.Return v),w3)).
{ rewrite evaluate_eqn in F3;cbn[evaluate_body]in F3;rewrite fix_clock_evaluate in F3.
destruct(evaluate(QaYo.request_loop,en))as[[x|]u]eqn:Loop in F3.
- pose proof(YfQ QaYo.request_loop ltac:(vm_compute;reflexivity)_ _ _ Loop)as Flow;injection F3 as -> <-;exact(False_rect _ Flow).
- exists u;exact(conj Loop F3). }
destruct Split as(u&Loop&Tail).
destruct(YhQk HostMemory.HostMemory s1 en u hp Men Inv Loop)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Loop)as(Dom&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Body)as(DomA&_&ByteA&_).
assert(AtU:reached QG.entry_call start Ysl u)by(eapply reached_child;[exact B3|apply seq_right_run;exact Loop]).
assert(DomU:memaddrs u=memaddrs s1)by exact(eq_trans Dom DomA).
assert(ByteU:be u=be s1)by exact(eq_trans Byte ByteA).
assert(Cu:counted u 0).
{ destruct C1 as(j&Small&State);exists j;split;[exact Small|].
apply(Yd2d s1 u bo arr j hp next H State Frame);[destruct Bounds;lia|exact DomU|exact ByteU]. }
destruct Frame as(Globals&Keep).
assert(Top:Yn u next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 hp)by(lazymatch type of A3 with reached _ _ ?site _=>exact(Yj96 start s1 site M Base ltac:(vm_compute;reflexivity)A3 hp H)end).
assert(Vu:K u).
{ pose proof Geo as(_&BoLo&L&_).
assert(Span:w2n hp<=w2n next<=w2n Yy)by(destruct Bounds;lia).
assert(KeepB:YY7 s1 u hp bs)by(intros a _ Below _;exact(Keep a Below)).
assert(Keys:forall k,List.In k(strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals u)k=FLOOKUP(globals s1)k).
{ intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence. }
destruct(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top Span(fun _=>Alv)DomU ByteU KeepB Keys(proj1 V1)(proj1 St1))as(X1&X2).
split;[exact X1|split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ s0 s1 u L St1 X2)|]].
exact(Yls7 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s1 u hp next Ms1 H Top Span(fun _=>Alv)DomU ByteU KeepB Keys(conj(proj1 V1)(proj1 St1))Kr1). }
assert(Cw:lower<=clock w3)by(change(lower<=clock z3)in Cut;rewrite Cl in Cut;exact Cut).
pose proof(tail_requests u w3 v AtU Tail Cw Cu Vu)as Vw.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M AtU))as Mw.
refine(k_frame w3 _ Mw _ Vw);exact Fr.
Qed.
End Walk.
Theorem YlsL input ctxt s0 k high b s t v bo arr pl rows n bs cell raw stable rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2P start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b Yg4 s ->evaluate(Yg4,s)=(Some(panSem.Return v),t) ->high+1<=clock t ->Yj s bo 64=panSem.Word(n2w 0) ->Ynq start s bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs s ->Y0J s bo arr ->YYH bo arr bs cell raw s ->Ynq start t bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs s t/\YYH bo arr bs cell raw t.
Proof.
intros D start U0 P0 Seeds VecAt Rb0 Path Run Cut Zero State Loop Apart Kr.
pose proof(YwP input ctxt s0 k high D U0 P0 Seeds)as Systems.
pose proof(Yl2h input ctxt s0 k high D U0 P0 Seeds)as Vectors.
pose proof(YlsH input ctxt s0 k high D U0 P0 Seeds)as RecordsS.
destruct VecAt as(Places&first&Rfirst&CatFirst&Praw&Pstable&Prcs).
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(Yfl start b b1(proj1 M)Rb0 Rb)as<-.
pose proof(Yfl start b first(proj1 M)Rb0 Rfirst)as<-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yay _ _ _ _ Path);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YnR input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Dim:w2n(YD bs)+64<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&K3&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(YoU input ctxt s0 k out Yg4 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
split;[lia|exact PlB]. }
destruct Dim as(G1&G3).
assert(Geo:phase_start start s bo arr pl rows n bs cell raw stable rcs)by exact(conj KeyLo(conj BoLo(conj Loop Apart))).
assert(Ks:band_state start bo arr pl rows n bs cell raw stable rcs s s)by exact(conj State(conj(Yl2O _ _ _ _ _ _ _ _ _ _ _ _ Loop)Kr)).
destruct(fun Checked=>request_body_keeps_band start(high+1)bo arr pl rows n bs cell raw stable rcs s M Base KeyLo ltac:(lia)ltac:(lia)Geo Checked s t v At Run Cut(YhR8 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks)as(St&Wt);[|exact(conj St Wt)].
intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(checked_return_band input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell raw stable rcs s cap D Geo AtC RunC CutC U P _ _ Ce Ke).
- intros x y w Direct Visit RunX CutX(Sx&Lx&Kx).
destruct(YUI start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(YhQy start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yay _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj8y start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
destruct(Yl2f input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx))as(Sy&Ly&Vy).
split;[|exact Ly].
split;[exact Sy|split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ s e y Loop Lx Vy)|]].
exact(YlsK input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target raw stable rcs D Out Site U P SpPl Order Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX BoLo Sx(proj1 Lx)Vy Sy Kx).
- intros q g w Vq Eq Tq Cq(Sq&Lq&Kq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj8h input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
split;[|split;[exact Sg|]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YO7 g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(YedO q bo arr idx Out))).
+destruct(Y0g q g w(YJ _ _(proj1 M)_ _ Rq)Eq)as(target&Target).
destruct(Y0u input ctxt s0 k q high target D Rq Target ltac:(pose proof(evaluate_clock _ _ _ _ Eq);lia)U0 P0)as(b2&B2&Path2&_).
pose proof(Yfl start b b2(proj1 M)Rb B2)as<-.
pose proof(Vectors bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs Path2 Eq Tq Sq(proj1 Lq))as Vq2.
split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ s q g Loop Lq Vq2)|].
exact(RecordsS bo arr pl rows n bs cell raw stable rcs b q g w Places Rb CatFirst Praw Pstable Prcs Path2 Eq Tq Sq(proj1 Lq)Vq2 Kq).
Qed.
End Qea7.
Module Qea8.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbW Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QcR.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qak QcT Qac QaJ QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT QU Qma QQ QJ QN Qaz QEx Qau Qiq Qat QG QY Qae Qai QaT QdV QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT QU QKZ QQ Qai QJ Qab QY Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac QbW.
Local Opaque evaluate guestAst.
Import QDo QQ Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT QU Qah QQ QbO Qac Qai QJ QnN QY QN QG Qae QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qaz QaN QcmM QcmK QaT Qat Qau Qha QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QbW QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP Qcb QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt.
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
Import QbW Qat QfA QT QU QJv QcR Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QdV QUE QPq Qtm Qh6 QrH QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT QU Qcb Quo Qma QqC QQ Qai QJ QN Qau QG Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QaP QaN QY QJ Qab QQ Qac Qak Qw9 QiG QzE.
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
Import QaN QQ QbO Qac QJ QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QbW QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QaN Qb2 Qcb Qpl QcU Qak QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QbW QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG Qaz QQ QY Qdk.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import QcR.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qak QcT Qac QaJ QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT QU Qcb Qma QQ QJ QN Qaz QEx Qau Qiq Qat QG QY Qa7 Qae Qai QaT QdV QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QcqG QG QJ QN QT QU QQ Qac QY Qah Qai QcT QaJ Qak Qdz QbX QqP Qma Qcb Qvt QCW Qae QeS QwK QiG QcqB QcqC.
Import QPS QdV Qcb QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QbW QqC QJ Qae QaJ Qai Qab QQ QG QN QT Qac Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qcb QiG QwK Qa7 Qau QaT QbW Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QcT QeN QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import QbX Qak Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qaz Qdk Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import Qaz QQ QY Qdk Qah QaT QG QU Qac Qak QaX QeS QdT QeO Qab Qdz QaJ Qai QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X Qcb QdV QcR QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import QdSg QdSc QdzL Qea2 Qea3 Qea7.
Local Opaque evaluate Yi guestAst.
  Theorem YlsM input ctxt s0 k high b last e bo arr pl rows n bs cell raw stable rcs nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2Q start(high+1) ->Yl2P start bo arr pl rows n bs cell raw stable rcs ->reached QG.entry_call start YaO b ->reached YaO b YfA last ->Ya last(strlit "pl")pl ->FLOOKUP(globals last)YaF=Some(ValWord nib) ->FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n nib+64<=w2n pl ->Y43 start last bo arr pl rows n bs cell ->YvI start bo arr pl rows n bs cell raw stable rcs last ->Y0J last bo arr ->YYH bo arr bs cell raw last ->lreach YfA last Yxh e ->high+1<=clock e ->exists z,reached YaO b YuW z/\lreach YuW z Yxh e/\ Ynq start z bo arr pl rows n bs cell/\YOP start bo arr pl rows n bs cell raw stable rcs last z/\YYH bo arr bs cell raw z.
Proof.
intros D start U0 P0 Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Kl Way Cut.
pose proof VecAt as(Places&_).
pose proof Places as(b1&_&_&_&_&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
rewrite tail_shape in Way,At,Tail.
destruct(past_leaf YHF _ _ _ ltac:(vm_compute;reflexivity)Way)as(s1&E1&W1).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W1)as(s2&E2&W2).
destruct(past_leaf YiG _ _ _ ltac:(vm_compute;reflexivity)W2)as(s3&E3&W3).
destruct(past_leaf panLang.Skip _ _ _ ltac:(vm_compute;reflexivity)W3)as(s4&E4&W4).
destruct(past_leaf YvK _ _ _ ltac:(vm_compute;reflexivity)W4)as(z&E5&W5).
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;injection E2 as<-.
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;injection E4 as<-.
assert(T1:reached YaO b(Seq panLang.Skip(Seq YiG(Seq panLang.Skip(Seq YvK YuW))))s1)by(eapply reached_child;[exact Tail|apply seq_right_run;exact E1]).
assert(T2:reached YaO b(Seq YiG(Seq panLang.Skip(Seq YvK YuW)))s1)by(eapply reached_child;[exact T1|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T3:reached YaO b(Seq panLang.Skip(Seq YvK YuW))s3)by(eapply reached_child;[exact T2|apply seq_right_run;exact E3]).
assert(T4:reached YaO b(Seq YvK YuW)s3)by(eapply reached_child;[exact T3|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(T5:reached YaO b YuW z)by(eapply reached_child;[exact T4|apply seq_right_run;exact E5]).
assert(Cz:high+1<=clock z)by(pose proof(Yay _ _ _ _(Yaa _ _ _ _ W5));lia).
pose proof(evaluate_clock _ _ _ _ E5)as C5.
assert(M1:mapped s1)by exact(YI _ _ _ _ E1 Ml).
assert(M3:mapped s3)by exact(YI _ _ _ _ E3 M1).
  pose proof(Yk5H start bo arr pl rows n bs cell BoLo KeyLo last s1 Ml E1 Count)as Count1.
assert(Pl1:Ya s1(strlit "pl")pl)by(unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(YHF,last)eq_refl _ _ E1(or_introl eq_refl))Pl)).
assert(G1:exists v,s1=set_global(strlit "bal_index")v last).
{ change YHF with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in E1.
rewrite evaluate_eqn in E1;cbn[evaluate_body]in E1;destruct(eval last(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in E1;[|discriminate E1].
destruct(is_valid_value _ _ _ _)in E1;[injection E1 as<-;exists v;reflexivity|discriminate E1]. }
destruct G1 as(v1&G1).
assert(Keys1:forall key,List.In key(YaF::strlit "heap_ptr"::strlit "ws"::Yaf true::Yha) ->FLOOKUP(globals s1)key=FLOOKUP(globals last)key).
{ assert(No:~List.In(strlit "bal_index")(YaF::strlit "heap_ptr"::strlit "ws"::Yaf true::Yha))by(vm_compute;intuition discriminate).
intros key In;rewrite G1;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst key;contradiction|reflexivity]. }
pose proof(Yjxu _ _ _ _ _ _ _ _ _(proj1 Count))as State0.
assert(Step1:YOP start bo arr pl rows n bs cell raw stable rcs last s1).
{ destruct(Yk5E start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(proj2(Yl2a start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _ State0 Loop)).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
assert(Kl1:YYH bo arr bs cell raw s1).
{ destruct(Yk5E start bo arr pl rows n bs cell BoLo KeyLo last Count)as(hp&H&Lim&_).
refine(Yls7 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo last s1 hp hp Ml H _(conj(N.le_refl _)Lim)(fun A=>A)_ _ _ _(conj State0 Loop)Kl).
- unfold Yn in*;rewrite(Keys1 _(or_intror(or_introl eq_refl)));exact H.
- rewrite G1;reflexivity.
- rewrite G1;reflexivity.
- intros a _ _ _;rewrite G1;reflexivity.
- intros key In;exact(Keys1 key(or_intror(or_intror In))). }
pose proof(eq_trans(Keys1 _(or_introl eq_refl))Nib)as Nib1.
  assert(At3:reached QG.entry_call start YiG s1)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Rb T2)|apply seq_left_run]).
assert(ArrLo:w2n bs+80<=w2n arr).
{ pose proof(proj1(proj1 State0))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia. }
destruct(Yj9I start s1 bo arr pl rows n bs cell ArrLo(Yjxu _ _ _ _ _ _ _ _ _(proj1 Count1)))as(_&Cat48&Cat56).
destruct(Yjz8 input ctxt s0 k s1 s3(high+1)bo arr pl rows n bs cell nib D U P At3 E3 ltac:(lia)Pl1 Sw Low Nib1 Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56(proj1 Count1))as(Q3&Z3&_).
assert(Count3:Y43 start s3 bo arr pl rows n bs cell)by exact(conj Q3(eq_trans Z3(proj2 Count1))).
pose proof(Withdraw bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 Nib0 NibC NibPl Count1 Count3(proj1 Step1))as Step3.
pose proof(YlsD input ctxt s0 k high D U0 P0 bo arr pl rows n bs cell raw stable rcs nib s1 s3 VecAt At3 E3 ltac:(lia)Pl1 Nib1 NibC NibPl Count1 Count3(proj1 Step1)Step3 Kl1)as Kl3.
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last s1 s3 Loop Step1 Step3)as Upto3.
pose proof(Yjxu _ _ _ _ _ _ _ _ _ Q3)as State3.
  assert(Pos:clock s3<>0)by exact(Ykw _ _ _ _ E5).
pose proof E5 as Run5.
destruct(YbM _ _ _ _ _ Run5 Logic.I)as(vs&pc&ls&rt&v&y&Vals&Look&Body&_&Ez).
assert(Fn:exists ps rt0,FLOOKUP Yi(strlit "process_general_purpose_requests")=Some(ps,(Yg4,rt0)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rt0&Fn);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M3)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s3))in*.
assert(Path:reached YaO b Yg4 en).
{ eapply reached_child;[eapply reached_child;[exact T4|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;exact(conj Vals(conj Look Pos)). }
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl State3(proj1 Step3))as(StateE&StepE).
pose proof(Yls8 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo s3 en M3 eq_refl(conj State3(proj1 Step3))Kl3)as KlE.
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last s3 en Loop Upto3 StepE)as UptoE.
assert(ApartE:Y0J en bo arr).
{ exact(phase_apart start last en bo arr pl rows n bs cell raw stable rcs(conj KeyLo(conj BoLo(conj Loop Apart)))UptoE). }
assert(Cy:high+1<=clock y)by(rewrite Ez in Cz;exact Cz).
destruct(YlsL input ctxt s0 k high b en y v bo arr pl rows n bs cell raw stable rcs D U0 P0 Seeds VecAt Rb Path Body Cy(proj2 Count3)StateE(proj1 StepE)ApartE KlE)as(StateY&StepY&KlY).
pose proof(YXv _ _ _ _ _ _ _ _ _ _ _ last en y Loop UptoE StepY)as UptoY.
assert(My:mapped y)by exact(YI _ _ _ _ Body M3).
destruct(Yl2b start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)StateY(proj1 StepY))as(StateZ&StepZ).
exists z;split;[exact T5|split;[exact W5|split;[exact StateZ|]]].
split;[exact(YXv _ _ _ _ _ _ _ _ _ _ _ last y z Loop UptoY StepZ)|].
exact(Yls8 start bo arr pl rows n bs cell raw stable rcs BoLo KeyLo y z My ltac:(rewrite Ez;reflexivity)(conj StateY(proj1 StepY))KlY).
Qed.
End Qea8.
Module Qea9.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qat QT QQ QJ Q29 Q3w QN Qar Qau QG Q1U.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6v Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3w Qab Q1U Q6v Qae Q2P Qc9O Qa7 Q2Q QAj Qlr QS1 Q3J Q29 QuX Qmi QZa Q9x Qau QL9 QZA QN QaT Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qar QXE QQy Qm9 QA8 QkZ QJ QWD QVE QBi QrH QXq Qns QE3 QVS QUD QXX QYk Qci0 QN3 QfA Q6M QQ QcnW Qcnh Qcj1 Qciz QTu QXg Qeg QaN Qc4 ProtectedGlobal QaX QgU Qfq Qbb QJw QBq QhS Qms Qhi Qgq Qj0 Qh8 QQE QT QG Qat QtL QKQ QEx QYx QY3 QZk QPI QZu QZJ QqC QbX QaP Qiq QZD QXl QU1 QWL Q1r Q1N QzZ QQ1 Qcni Qcpl Qcpj Qcpk Qcpo Qcpq Qcpu Qcj3 QdBx Q4H QdBv.
Open Scope N_scope.
Import Qzg Qzh QvO Qd3I Qd3a Qd3F QBQ Qd3K Que Q8B QdC1 QdEV QdEU QdSa QET Qtm Q4H.
Open Scope N_scope.
Import QdIP QdIO QdBl QdEo.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdSx QdBv QdzL Qea2.
Local Opaque evaluate Yi guestAst.
  Theorem YlsN(start u z x y:S)ls v bo arr pl rows n bs c raw stable rcs(vs:list(panSem.v 64))p ls1 rt rv hp buf d m cp:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start listbody(set_locals ls(dec_clock u)) ->evaluate(listbody,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->Yl x=Yl z ->lookup_code Yi(strlit "validate_block_access_list_gas_limit")vs=Some(p,(ls1,rt)) ->reached QG.entry_call start p x ->evaluate(p,x)=(Some(panSem.Return rv),y) ->2701131776<=w2n bs ->w2n bs+80<=w2n bo ->aligned 3 hp ->YvI start bo arr pl rows n bs c raw stable rcs u ->Yls4 bo arr bs c raw hp buf d m cp u ->Ycd(YOi u d m)u y.
Proof.
intros M Base At Run Frame Eq Ax Rv Low Bo Al State(H&Lim&_&_&_&_&_&_&RowsA&_&Clear&_).
destruct State as((rd&rn&rc&sd&sn&sc&Rc&Sc&_&top&_&Vec&_) &_).
pose proof Vec as(Ht&Cat&_).
assert(top=hp)by(unfold Yn in H,Ht;rewrite H in Ht;now injection Ht);subst top.
pose proof Cat as(_& (i&h&key&log&hdr&tab&_&_&_&_&_&_&_&Order&_) &_).
destruct(Clear hp H Al)as(ws&item&buf1&last&hp1&dir&origin&packet&registry&regions&records&zones&X&Live&K&Header&Saved&Facts&Rd&Scan&Away&Reg).
pose proof(Saved)as(w&p1&m1&_&_&_&_&_&Name&_).
pose proof(eq_trans(Yl3M start x y vs p ls1 rt rv M Eq Ax Rv)Frame)as Y.
intros b l a J Ca;refine(eq_trans(f_equal(fun z=>memory z a)Y)_).
destruct(RowsA b l J)as(G1&_&G3&_).
destruct(Away b l(or_intror J))as(Apart&Seed&_).
assert(Fit:24<=l/\w2n b+l<=w2n hp)by(split;[rewrite(proj1 J);clear;lia|exact G3]).
refine(proj2(proj2(YkLP start u z ls v bo arr pl rows n bs c bo b l M Base At Run Cat _))a Ca).
refine(YkLF last u origin bs arr item buf1 hp1 hp dir packet registry regions records zones X bo pl rows n c bo b l Saved Facts Rd H Al Lim(Scan hp H)Cat Low _ _ _ _ _ _ _(Seed hp dir H Name));try lia.
intros p0 k J0;pose proof(Apart p0 k J0);unfold YU in*;tauto.
Qed.
End Qea9.
Module QeaA.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qat QT Qag QQ Qaf QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf Qlr Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x Qlr QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qci Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT Qag QU Qan Qma QQ Qaf QJ QN Qaz QEx Qau Qar Qiq Qat QG QY Qae QaT Qad QnX QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I Qcb.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QT Qag QU Qan QKZ QQ Qaf QJ Qab QY Qar Qau QG QnX Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qaf Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae.
Import Qan Qag QbX Qak Qac Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qma QwC.
Import alist.
Import Qaz Qdk Qdz QeO QnX.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QT Qag QU Qan Qah QQ QbO Qac Qaf QJ QY QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qaz QaN QcmM QcmK QaT Qat Qau Qha Qad QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP Qcb Qcmt Qciu Qcms Qcmu Qns Qmi Qak Qac QDb QTu QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt Qlr Qar.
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
Import Qat QfA QT QU Qan QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qag Qaf QY QI2 QS1 Q4U QjQ Qlr QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QT Qag QU Qcb Qan Quo Qma QqC QQ Qaf QJ QN Qau QG Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 Qar QaP QaN QY QJ Qab QQ Qac Qak Qad Qw9 QiG QzE Qaf.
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
Import QaN QQ QbO Qac QJ QN QG Qak Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qk4 Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QY QkH.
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
Import QG QN QQ QaN Qb2 Qcb Qpl QcU Qak QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n Qci QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qaf Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3 Qlr.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae.
Import Qan Qag QbX Qak Qac Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qma QwC.
Import alist.
Import Qaz Qdk Qdz QeO QnX.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz Qk4 QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qcb Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qci Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU QG Qaz QQ QY Qdk.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qcb Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qak Qac QeS Qev Qdr Qab Qdk Qdz QeO QdT QaP QT Qag QU Qcb Qan Qma QQ Qaf QJ QN Qaz QEx Qau Qar Qiq Qat QG QY Qa7 Qae QaT Qad QnX QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qak Qdz QbX QqP Qma Qcb Qvt QCW Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS Qcb QCW Qvt QqP QwC Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaw Qab Qan QQ QG QN QT Qaf Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar Qcb QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf Qah QR4 QeN QJ SiteTracker QU QG QQ QN QT QY Qaw Qb6 Qad Qae.
Import Qan Qag QbX Qak Qac Qc4 Qgv QaN Qab QdL QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal Qcb.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA QfR Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 Qk4 QdT QYH Quo QsG Qma QwC.
Import alist.
Import Qaz Qdk Qdz QeO QnX.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F QnX Qcq8.
Import QN QT QJ Qaf QaN Qag ProtectedGlobal.
Import Qaz QQ QY Qdk Qad Qah QaT QG Qaw QU Qac Qak QaX QeS QdT QeO Qab Qdz QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan Qke Qc4 QwC Qc3V.
Import Qk4 Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QfR QEz Qc3G Qc3X Qcb QWL QcY3 Qmi QcYH QQ1 Qrv Qsf Q0r Qtf Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import QagH QR4 Qhf Qss Qpc QdL QdEm Qb6.
Import QdSh.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation rootbody:=(Yh guestFn_compute_state_root).
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).
Import QdSi QdzL Qea2 Qea9.
Local Opaque evaluate Yi guestAst.
  Theorem YlsO input ctxt s0 k b(z e:S)bo arr pl rows n bs cell raw stable rcs hz buf d m cp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start -> (forall b,reached QG.entry_call start YaO b ->YlG YaO b(Yjb start)Y8b) -> (forall entry,reached QG.entry_call start builder entry ->YdPl start entry) ->Yl2n start ->YkX start bo pl bs cell ->reached QG.entry_call start YaO b ->reached YaO b YuW z ->Yn z hz ->YvI start bo arr pl rows n bs cell raw stable rcs z ->Yls4 bo arr bs cell raw hz buf d m cp z ->lreach YuW z Yxh e ->reached QG.entry_call start Yxh e/\ (exists he,Yn e he/\w2n hz<=w2n he/\w2n he<=w2n Yy) /\ (forall a,w2n bo<=w2n a ->w2n a+8<=w2n arr+128 ->memory e a=memory z a) /\ Ycd(YpN z bo)z e/\Ycd(YOi z d m)z e.
Proof.
intros D start Pairs Calls Inputs List Places Rb From Hz Loop Ra Way.
pose proof Ra as(_&_&_&_&_&_&_&_&RowsA&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Rb From)as At.
pose proof(path_mapped _ _ _ _ M At)as Mz.
destruct Places as(b1&Rb1&_&WsB&_&Sw&Low&_&_&BoLo).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
assert(SpN:2701131776<=w2n YG)by(vm_compute;discriminate).
assert(Cat:YbR z bo arr pl rows n bs cell).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_&Cat&_) &_) &_);exact Cat. }
pose proof(proj1(proj1 Cat))as Bs.
assert(HzB:w2n hz<=w2n Yy/\w2n arr+128<=w2n hz/\w2n bo+88<=w2n arr).
{ destruct Cat as(_& (idx&hj&kj&lj&bj&tj&Hj&_&_&_&_&_&_&Gj& (_&_& (q&Q&Fit&Hi) &_) &_) &_&hd&dir&pa&re&zo&kb&fl& (Hd&_) &_&_&Fl&_).
unfold Yn in Hz,Hd,Hj;rewrite Hz in Hd,Q;injection Hd as<-;injection Q as<-.
repeat split;first[exact Hi|exact Gj|lia]. }
destruct HzB as(HzL&ArrHz&BoArr).
set(X:=fun a:word 64=>(w2n bo<=w2n a/\w2n a+8<=w2n arr+128) \/exists b len,(YpN z bo b len \/YOi z d m b len) /\YA b len a).
assert(Xs:forall a,X a ->w2n bo<=w2n a/\w2n a+8<=w2n hz).
{ intros a[J|(b0&len& [J|J] &W)];[lia| |destruct(RowsA b0 len J)as(G1&_&G3&_);unfold YA in W;lia].
pose proof(Yl2Y start bo arr pl rows n bs cell raw stable rcs z hz Loop Hz b0 len J)as(Lo&_&Hi);unfold YA in W;lia. }
assert(Keys:forall a,X a ->Y0t start a).
{ intros a J;exact(Yl2x input ctxt s0 k z bs a D At Bs ltac:(pose proof(Xs a J);lia)). }
set(F:=Yl2w X(memory z)).
enough(G:reached QG.entry_call start Yxh e/\(exists he,Yn e he/\w2n hz<=w2n he/\w2n he<=w2n Yy) /\holds F(memory e)).
{ destruct G as(G1&G2&G3);split;[exact G1|split;[exact G2|split;[|split]]].
- intros a L T;exact(G3 a(or_introl(conj L T))).
- intros b0 len a J W;exact(G3 a(or_intror(ex_intro _ b0(ex_intro _ len(conj(or_introl J)W))))).
- intros b0 len a J W;exact(G3 a(or_intror(ex_intro _ b0(ex_intro _ len(conj(or_intror J)W))))). }
destruct after_shape as(bsh&va&Shape);rewrite Shape in Way,At,From.
destruct(past_leaf panLang.Skip _ _ _ eq_refl Way)as(z0&E0&W0).
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;injection E0 as<-.
match type of W0 with lreach ?p _ _ _=>assert(F0:reached YaO b p z)by(eapply reached_child;[exact From|apply seq_right_run;rewrite evaluate_eqn;reflexivity])end.
pose proof(reached_trans _ _ _ _ _ _ Rb F0)as A0.
assert(AlZ:aligned 3 hz).
{ assert(In:YgD z).
{ refine(YCA list_site list_site_writers list_site_init ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start z _ M Base _ A0).
unfold list_site;apply(proj2(bool_decide_spec _));reflexivity. }
destruct In as(q&Hq&_&_&Al).
unfold Yn in Hz;rewrite Hz in Hq;injection Hq as<-;exact Al. }
destruct(Yl2q(strlit "bal")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)W0)as(lb&ls&rt&v&y&En&Run&Sh&Srt&W1).
match type of W1 with lreach ?p ?s _ _=>assert(F1:reached YaO b p s)by(eapply reached_child;[exact F0|eapply continuation_run;eassumption]);set(s1:=s)in*end.
pose proof(reached_trans _ _ _ _ _ _ Rb F1)as A1.
assert(Lb:lb=listbody).
{ destruct En as(vs&_&Look&_).
assert(Fn:exists ps rs,FLOOKUP Yi(strlit "build_block_access_list_rlp")=Some(ps,(listbody,rs)))by(vm_compute;do 2 eexists;reflexivity).
destruct Fn as(ps&rs&Fn);exact(Yak _ _ _ _ _ _ _ _ _(proj1 Mz)Fn Look). }
subst lb.
assert(Al:reached QG.entry_call start listbody(set_locals ls(dec_clock z)))by(eapply reached_child;[exact A0|eapply bound_run;exact En]).
pose proof(YI _ _ _ _ Run Mz)as My.
assert(Ms1:mapped s1)by exact My.
destruct(past_leaf(panLang.Call(Some(None,None))(strlit "validate_block_access_list_gas_limit")[va])_ _ _ eq_refl W1)as(s2&E2&W2).
match type of W2 with lreach ?p _ _ _=>assert(F2:reached YaO b p s2)by(eapply reached_child;[exact F1|apply seq_right_run;exact E2])end.
pose proof(Ykw _ _ _ _ E2)as Pos.
destruct(YbM _ _ _ _ _ E2 Logic.I)as(vs&pc&ls1&rt1&rv&w&Vals&Look&Body&_&Es2).
assert(Ax:reached QG.entry_call start pc(set_locals ls1(dec_clock s1))).
{ eapply reached_child;[eapply reached_child;[exact A1|apply seq_left_run]|].
apply called_run with(rt:=rt1);exists vs;exact(conj Vals(conj Look Pos)). }
rewrite(proj1 Ms1)in Look.
destruct(List z y(set_locals ls1(dec_clock s1))w ls v bo arr pl rows n bs cell raw stable rcs vs pc ls1 rt1 rv hz Al Run eq_refl Look Ax Body ltac:(lia)BoLo Hz AlZ Loop)as(Rec&Area&Floor).
pose proof(YlsN start z y(set_locals ls1(dec_clock s1))w ls v bo arr pl rows n bs cell raw stable rcs vs pc ls1 rt1 rv hz buf d m cp M Base Al Run eq_refl Look Ax Body ltac:(lia)BoLo AlZ Loop Ra)as AreaR.
assert(M2:mapped s2)by exact(YI _ _ _ _ E2 Ms1).
assert(H2:holds F(memory s2)).
{ rewrite Es2;intros a[J|(b0&len& [J|J] &W)];[exact(Rec a(proj1 J)(proj2 J))|exact(Area b0 len a J W)|exact(AreaR b0 len a J W)]. }
assert(Fl2:exists h,Yn s2 h/\w2n hz<=w2n h/\w2n h<=w2n Yy).
{ destruct Floor as(h&Hh&B);exists h;split;[rewrite Es2;exact Hh|lia]. }
destruct Fl2 as(h2&Hp2&Lo2&Li2).
destruct(past_leaf panLang.Skip _ _ _ eq_refl W2)as(s3&E3&W3).
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;injection E3 as<-.
match type of W3 with lreach ?p _ _ _=>assert(F3:reached YaO b p s2)by(eapply reached_child;[exact F2|apply seq_right_run;rewrite evaluate_eqn;reflexivity])end.
  destruct(Yl2v "root" _ s2 e h2 ltac:(vm_compute;reflexivity)M2 Hp2 Li2 W3)as(s4&P4&W4&M4&O4&Mem4&Hp4&Up4&Li4).
pose proof(reached_trans _ _ _ _ _ _ F3(Yaa _ _ _ _ P4))as F4.
destruct(past_leaf(panLang.Call(Some(None,None))(strlit "compute_state_root")[Var Local(strlit "root")])_ _ _ eq_refl W4)as(s5&E5&W5).
match type of W5 with lreach ?p _ _ _=>assert(F5:reached YaO b p s5)by(eapply reached_child;[exact F4|apply seq_right_run;exact E5])end.
pose proof(Ykw _ _ _ _ E5)as Pos5.
destruct(YbM _ _ _ _ _ E5 Logic.I)as(vs5&pc5&ls5&rt5&rv5&w5&Vals5&Look5&Body5&_&Es5).
assert(Fn5:FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(rootbody,One)))by(vm_compute;reflexivity).
assert(V4:extra.OPT_MMAP(eval s4)[Var Local(strlit "root")]=Some[ValWord h2])by(cbn[extra.OPT_MMAP eval];rewrite O4;reflexivity).
rewrite V4 in Vals5;injection Vals5 as<-.
pose proof Look5 as Look6.
unfold lookup_code in Look5;rewrite(proj1 M4),Fn5 in Look5;destruct(_&&_)%bool in Look5;[injection Look5 as<- <- <-|discriminate Look5].
lazymatch type of Body5 with evaluate(_,?st)=_=>set(en5:=st)in*end.
assert(Fr:reached YaO b rootbody en5).
{ eapply reached_child;[eapply reached_child;[exact F4|apply seq_left_run]|].
apply called_run with(rt:=One);exists[ValWord h2];exact(conj V4(conj Look6 Pos5)). }
destruct(Yk6o input ctxt s0 k en5 w5 rv5 D Pairs(reached_trans _ _ _ _ _ _ Rb Fr)Body5 Calls)as(ws&lo&hi&bs1&storage&upper&cache&_&Out&_&Lay&Floor5&Same).
assert(Eu:upper=h2).
{ assert(O:Ya en5(strlit "out")h2)by(unfold en5,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
unfold Ya in O,Out;rewrite Out in O;injection O as O;exact O. }
subst upper.
assert(M5:mapped s5)by exact(YI _ _ _ _ E5 M4).
assert(HiBo:hi<=w2n bo).
{ destruct Lay as(_&_&_&HiWs&_&Wsn&_).
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)YaO b rootbody en5(YJ _ _(proj1 M)_ _ Rb)ltac:(vm_compute;reflexivity)Fr))as Kw.
rewrite Kw,WsB in Wsn;injection Wsn as<-;lia. }
assert(H5:holds F(memory s5)).
{ rewrite Es5;intros a J;pose proof(Xs a J)as(Lo&Hi).
refine(eq_trans(Same a ltac:(lia)ltac:(lia))_).
refine(eq_trans(f_equal(fun m=>m a)Mem4)_);exact(H2 a J). }
destruct Floor5 as(h5&Hh5&B5).
assert(Hp5:Yn s5 h5)by(rewrite Es5;exact Hh5).
destruct(past_leaf panLang.Skip _ _ _ eq_refl W5)as(s6&E6&W6).
rewrite evaluate_eqn in E6;cbn[evaluate_body]in E6;injection E6 as<-.
match type of W6 with lreach ?p _ _ _=>assert(F6:reached YaO b p s5)by(eapply reached_child;[exact F5|apply seq_right_run;rewrite evaluate_eqn;reflexivity])end.
pose proof(reached_trans _ _ _ _ _ _ Rb F6)as A6.
  assert(Trie:forall key ex ey q(s:S)h,bool_decide(strlit key=strlit "bloom")=false ->reached QG.entry_call start(YdRZ key 32(Seq(YdRa[ex;ey;loc key])q))s ->lreach(YdRZ key 32(Seq(YdRa[ex;ey;loc key])q))s Yxh e ->mapped s ->Yn s h ->w2n hz<=w2n h ->w2n h<=w2n Yy ->holds F(memory s) ->exists t h1,reached QG.entry_call start q t/\lreach q t Yxh e/\mapped t/\Yn t h1/\w2n hz<=w2n h1/\w2n h1<=w2n Yy/\holds F(memory t)).
{ intros key ex ey q s h Off As Ws Ms Hs Lo Li Held.
destruct(Yl2v key _ s e h Off Ms Hs Li Ws)as(u&Pu&Wu&Mu&Ou&Memu&Hu&Upu&Liu).
pose proof(reached_trans _ _ _ _ _ _ As(Yaa _ _ _ _ Pu))as Au.
destruct(past_leaf(YdRa[ex;ey;loc key])_ _ _ eq_refl Wu)as(t&Et&Wt).
assert(Ac:reached QG.entry_call start(YdRa[ex;ey;loc key])u)by(eapply reached_child;[exact Au|apply seq_left_run]).
destruct(YdRv input ctxt s0 k u t ex ey(strlit key)h(Yac h(n2w 32))F D Pairs Ac)as(Ht&Pt).
- intros lsb Enter;apply Inputs;eapply reached_child;[exact Ac|apply called_run with(rt:=One);exact Enter].
- exact Ou.
- exact Hu.
- pose proof(w2n_lt(Yac h(n2w 32)));lia.
- intros a J;change(X a)in J;pose proof(Xs a J)as(La&Ha).
split;[lia|split;[lia|split;[exact(Keys a J)|left;lia]]].
- rewrite Memu;exact Held.
- exact Et.
- exists t,(Yac h(n2w 32));split;[eapply reached_child;[exact Au|apply seq_right_run;exact Et]|].
split;[exact Wt|split;[exact(YI _ _ _ _ Et Mu)|split;[exact Pt|split;[lia|split;[exact Liu|exact Ht]]]]]. }
destruct final_execution_builder_shapes as(Tx&Rc&_).
rewrite Tx in A6,W6.
destruct(Trie "txroot" _ _ _ s5 h5 ltac:(vm_compute;reflexivity)A6 W6 M5 Hp5 ltac:(lia)ltac:(lia)H5)as(s7&h7&A7&W7&M7&Hp7&Lo7&Li7&H7).
rewrite Rc in A7,W7.
destruct(Trie "rroot" _ _ _ s7 h7 ltac:(vm_compute;reflexivity)A7 W7 M7 Hp7 Lo7 Li7 H7)as(s8&h8&A8&W8&M8&Hp8&Lo8&Li8&H8).
pose proof(Yl2u _ _ W8)as ->.
split;[exact A8|split;[exists h8;exact(conj Hp8(conj Lo8 Li8))|exact H8]].
Qed.
End QeaA.
Module QeaB.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qat QT Qag QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ Qaa Qar.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj Qbv QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qma QQ QJ QN QEx Qau Qar Qiq QZ Qaa Qat QG QY Qae Qai QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT Qag Qaa QKZ QQ Qai QJ Qab QY Qar Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT Qag Qah QQ QbO Qac Qai QJ QY QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qf4 Qab Qd2f Qd2g Qd2h QvO Qzg Qzh Que QTR QcF Qbv QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ Qar.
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
Import Qat QfA QT QJv Qai QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE Qbv QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH Qag QY QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT Qag Quo Qma QqC QQ Qai QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 Qar QZ QaP QaN QY QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qah QuX Qm9 QI2 QXZ QMq Qag Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qgs Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QaJ QY QkH.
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
Import QG QN Qai QQ QZ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 Qdl ProtectedGlobal QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ Qf4 QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT Qag Qma QQ QJ QN QEx Qau Qar Qiq QZ Qaa Qat QG QY Qa7 Qae Qai QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QQ Qac QY Qah Qai QaJ Qdz QbX QqP Qma Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa QaJ Qai Qab QQ QG QN QT Qac Qad Qag Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import Qar QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u Qf4.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QR4 QeN QJ SiteTracker QG QQ QN QT QY Qai Qb6 Qad Qae.
Import QZ Qgs Qag Qaa QbX Qac Qdl Qc4 Qgv QaN Qab QdL QWS Qf4 QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Qag Q1o Q2I Qar Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh Qf4 QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN Qag Qdl ProtectedGlobal.
Import QQ QY Qad Qah QaT QG Qaa Qac QaX QeS QdT QeO Qab Qdz QaJ Qai QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W QZ Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF Qgs QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import QR4 Qhf Qss Qpc QdL Qb6.
Import QdSh QdSi Qdl Qc4.
Import QdSj QdTF QdT5 QdSc QdzL Qea2 Qea8 QeaA Qdzt.
Local Opaque evaluate Yi guestAst.
  Theorem YlsP input ctxt s0 k high b last e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yl2Q start(high+1) ->Yg3 start -> (forall b,reached QG.entry_call start YaO b ->YlG YaO b(Yjb start)Y8b) -> (forall entry,reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->YdPl start entry) ->Yl2n start ->Ylrr start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b YfA last ->lreach YfA last Yxh e ->high+1<=clock e ->exists bo raw data m cap he,reached QG.entry_call start Yxh e/\Yn e he/\w2n he<=w2n Yy/\ FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) /\m<=8388608/\Yl2i e bo raw data m cap/\ forall i w,i<m ->Yj e data(8*i)=Word w ->few_topics e w.
Proof.
intros D start U P Seeds Withdraw Pairs Calls Inputs List Exit Rb Tail Way Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Rb Tail)as At.
pose proof(path_mapped _ _ _ _ M At)as Ml.
assert(Cl:clock e<=clock last)by exact(Yay _ _ _ _(Yaa _ _ _ _ Way)).
destruct(Exit b last Rb Tail ltac:(lia))as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&VecAt&Pl&Nib&Nib0&NibC&NibPl&Count&Loop&Apart&Small&Rows&Kl).
destruct(YlsM input ctxt s0 k high b last e bo arr pl rows n bs c raw stable rcs nib D U P Seeds Withdraw VecAt Rb Tail Pl Nib Nib0 NibC NibPl Count Loop Apart Kl Way Cut)as(z&Rz&Wz&Req&Step&Kz0).
destruct(Yls5 _ _ _ _ _ _ Kz0)as(hz&bufz&dz&mz&cz&Ra).
pose proof(proj1 Ra)as Hz.
pose proof Step as(Lz&Kz).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rb Rz))as Mz.
pose proof Rows as(hl&Hl&Raw&RawLo& ((V0&V8&V16) &Pos&Fit&Room&Lim) &Each).
destruct(YlsO input ctxt s0 k b z e bo arr pl rows n bs c raw stable rcs hz bufz dz mz cz D Pairs Calls Inputs List(proj1 VecAt)Rb Rz Hz Lz Ra Wz)as(Ae& (he&He&_&Le) &Rec&Area&AreaR).
assert(Floor:exists h,FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord h) /\w2n hl<=w2n h<=w2n Yy).
{ refine(YpF bloom_binding YfA last e Yxh(w2n hl)bloom_binding_writers(proj1 Ml)tail_floor _(Yaa _ _ _ _ Way)_).
- exists hl;split;[exact Hl|lia].
- vm_compute;reflexivity. }
destruct Floor as(h1&H1&Lo&_);unfold Yn in He;rewrite He in H1;injection H1 as<-.
assert(BoL:FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n arr).
{ destruct Loop as((rd&rn&rc&sd&sn&sc&_&_&_&top&_& (_& (_& (idx&hj&kj&lj&bj&tj&_&_&_&_&_&_&_&Gj& (B&_) &_) &_) &_) &_) &_);exact(conj B Gj). }
destruct BoL as(BoL&BoArr).
exists bo,raw,data,m,cap,he;split;[exact Ae|split;[exact He|split;[exact Le|split]]].
{ rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)YfA last Yxh e(proj1 Ml)ltac:(vm_compute;reflexivity)(Yaa _ _ _ _ Way)));exact BoL. }
assert(Big:w2n Yy+4096<dimword 64)by(vm_compute;reflexivity).
destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ last Loop)as(d1&n1&k1&e1&m1&q1&B1).
destruct(Yl2W _ _ _ _ _ _ _ _ _ _ _ z Lz)as(d2&n2&k2&e2&m2&q2&B2).
assert(Same:d1=data/\k1=cap).
{ pose proof B1 as(h&_&_&_& ((A0&_&A16) &_&_&P2&P3) &_).
rewrite V0 in A0;rewrite V16 in A16;split;[congruence|].
assert(X:n2w cap=(n2w k1:word 64))by congruence.
apply(f_equal w2n)in X;rewrite !w2n_n2w,!N.mod_small in X by lia;now symmetry. }
destruct Same as(-> & ->).
assert(Keep:forall b len a,YpN last bo b len ->YA b len a ->memory e a=memory last a).
{ intros b0 len a J W;refine(eq_trans(Area b0 len a _ W)(Kz b0 len a J W)).
exact(proj1(Yl2X _ _ _ _ _ _ _ _ _ _ _ last z Loop Step b0 len)J). }
assert(Raws:YpN last bo raw 24)by exact(proj2(Ypb last _ _ _ _ _ _ _ _ _ raw 24 B1)(or_introl(conj eq_refl eq_refl))).
assert(Datas:YpN last bo data(8*cap))by exact(proj2(Ypb last _ _ _ _ _ _ _ _ _ data(8*cap)B1)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(RawHi:w2n raw+24<=w2n Yy)by lia.
split;[exact Small|].
assert(RowsE:Yl2i e bo raw data m cap).
{ refine(Yl2j last e bo raw data m cap hl he Hl He(conj Lo Le)_ _ _ Rows).
- destruct B1 as(_&_& (_&E1) &_);destruct B2 as(_&_& (_&E2) &_).
refine(eq_trans _(eq_trans E2(eq_sym E1))).
assert(BoH:w2n bo+88<=w2n Yy)by(pose proof(proj1(Yl2Y start bo arr pl rows n bs c raw stable rcs last hl Loop Hl raw 24 Raws));lia).
apply Rec;rewrite Yo by lia;lia.
- intros q Q;apply(Keep raw 24 _ Raws);unfold YA;rewrite Yo by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia.
- intros i I;apply(Keep data(8*cap)_ Datas);unfold YA;rewrite Yo by lia;lia.
}
split;[exact RowsE|].
intros i w Ii Cell.
pose proof RowsE as(he1&He1&_&_& (WordsE&_&FitE&_& (_&LimE)) &_).
pose proof Ra as(_&LimZ&_&WordsZ&FitZ&_&HdZ&EdZ&RowsZ&_).
pose proof(w2n_lt hz)as SmallZ;pose proof(w2n_lt Yy)as SmallL.
assert(RawZ:YpN z bo raw 24)by exact(proj2(Ypb z _ _ _ _ _ _ _ _ _ raw 24 B2)(or_introl(conj eq_refl eq_refl))).
assert(Kr:forall o,o+8<=24 ->Yj e raw o=Yj z raw o).
{ intros o O;refine(Area raw 24 _ RawZ _);unfold YA;rewrite Yo by lia;lia. }
assert(WordsZe:Ye4 e raw dz mz cz)by(unfold Ye4 in*;rewrite !Kr by lia;exact WordsZ).
assert(Same2:dz=data/\cz=cap).
{ exact(words_same e raw dz mz cz data m cap WordsZe WordsE ltac:(lia)ltac:(lia)). }
destruct Same2 as(-> & ->).
assert(mz=m).
{ destruct WordsZe as(_&Q1&_);destruct WordsE as(_&Q2&_);rewrite Q1 in Q2.
apply(f_equal(fun o:word_lab 64=>match o with Word w=>w end))in Q2.
exact(count_same mz m Q2 ltac:(lia)ltac:(lia)). }
subst mz.
assert(Ex:d2=data/\k2=cap).
{ pose proof B2 as(h2&_&_&_& (Wz2&_&_&_& (_&_)) &_).
destruct(words_same z raw data m cap d2 n2 k2 WordsZ Wz2 ltac:(lia)ltac:(pose proof B2 as(h3&_&_&_& (_&_&_&_& (E3&E4)) &_);lia))as(Q1&Q2);split;[now symmetry|now symmetry]. }
destruct Ex as(-> & ->).
assert(DataZ:YpN z bo data(8*cap))by exact(proj2(Ypb z _ _ _ _ _ _ _ _ _ data(8*cap)B2)(or_intror(or_introl(conj eq_refl eq_refl)))).
assert(CellZ:Yj z data(8*i)=Word w).
{ refine(eq_trans(eq_sym(Area data(8*cap)_ DataZ _))Cell);unfold YA;rewrite Yo by lia;lia. }
assert(J:YOi z data m w 40)by(split;[reflexivity|exists i;exact(conj Ii CellZ)]).
destruct(RowsZ w 40 J)as(_&_&G3&G4).
unfold few_topics,Qbv.Y8 in*.
rewrite(AreaR w 40(w+n2w 16)%w J);[exact G4|unfold YA;rewrite Yo by lia;lia].
Qed.
End QeaB.
Module QeaC.
Import Q3w Qab.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qat QT QQ QJ QG Q1U Q6v Qae Q2P Qa7 Q3w Qad QAj QS1 Q3J Q2Q Q29 QuX Qmi QZa Q9x QL9 QZA QN QaT Qc9O QW2 Qau Qdr Qsf Qcpp Qcpv Qcpi Qcpw Qcq6 Qcq3 Qrv Q9h QPS Qcq8 QXm QdBk QdBl QdBm QdBw QLt Qtf QZ Qaa.
Import HostMemory.
Import QRy QXE QQy QWD QVE QAj Qbv QXq QLt QrH QA8 QBi.
Import QVS QXX QXf QJv QGZ QYk Q6v.
Import Q9d.
Import Q6M Q2P Qci0 QN3 Q9x QcnW Qcnh Qciz QTu QXg Q3w.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QaY Qah Qaw.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG Qae QaT Qad QDo Quo QPI QXl Qns QZD QWL Q1N QsG Q1T Qa7.
Import Qc3I.
Import Qcpl Qcpj Qcpk.
Import Qcpo Qcpq QUD QE3 QU1 Qcpu Q1U Qcj3 Qcni Qcj1 QL9 QW2 Qcpw Qcq0 Qcq2 Q1r QQE QtL Qcq3 Qcpi Qcpv Qcpp Qsf Q9G QQ1 QzZ QqC Qtf QS1 Q3J QQm Q2Q QZa QuX Qc9O Q29 Qqx Q75 Qm9.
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
Import QZ QT QU Qan Qaa QKZ QaY QQ QJ Qab Qau QG Qae Qa7.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QDo QcXv QX6 Qac.
Local Opaque evaluate guestAst.
Import QDo QQ Qad Qsf Q0r Qcph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import QZ Qan Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq.
Local Opaque evaluate Yi guestAst.
Import Qcra Qau.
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
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QZ QT QU Qan Qah QQ QbO Qac QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h QaN QcmM QcmK QaT Qat Qau Qha Qad QnN QjQ QccS Qab QZQ.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QcmS QaN.
Import Q6W Qcrc Qcrd QvH Qab Qd2f Qd2g Qaw Qd2h QvO Qzg Qzh Que QTR QcF Qbv QN Q4U QFD QHI QVT Qd2m QET Qd2n Q7A Qd3E Qae Qau QPr Qcso Q6d Qcs7 QaT Qan Qcs3 Qcs6 QTP QaJ Qcmt Qciu Qcms Qcmu Qns Qmi Qac QDb QTu Qaa QfD Q9G QQ QOk Qpl QuX QcnT QcnU QMq Qsf Qtf QXg QLt QZ.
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
Import Qat QfA QT QU Qan QJv QJ Qab Qqx QrH QQy QA8 QGZ QRy QBi QN Qau QG QAj Qae QIH QJd QAM QaX.
Import extra.
Import QXE Qm9 QkZ QWD QVE Qbv QXq Qa7 QL9 QCx Qdr QE3 QVS QUD QXX QXf QaT QYk QUE QPq Qtm Qh6 QrH QI2 QS1 Q4U QjQ QDb Qtf Qsf Q1U Qcon Qab QET.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QI2 QFD Qcso QUE QDb Qae Qcs8 Q6d QEB Qan Qcs3 Qcs6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QZ QT QU Qan Quo Qma QqC QQ QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QsG Qau Qa7 QZ QaP QaN QJ Qab QQ Qac Qad Qw9 QiG QzE.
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
Import QZ QaN QQ QbO Qac QJ QN QG Q1Q.
Open Scope N_scope.
Import Qh6 Qtm QVF QDb QPq Qns Qqx Qmi QrH Qrv QzZ Qsf QGd Qaw Qah QuX Qm9 QI2 QXZ QMq Qb2 QfD Qcri QIC QVG Qcrg QDa QAM Qaa Qpl QOk QPr Qcrt QcsA Qcrs QOJ QtM QdT QSE Qcsn Qcsh Que QFD QzS QbV QaJ QkH.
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
Import QG QN QQ QZ QaN Qb2 Qpl QcU QJ Qab QzE QBQ Q9y QEe QVT QvO Q7T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrv QtM Qaw Qah Qac QcvD QcvE QAv QIC QOJ QUE Qh6 Qtm QfD QVG QDa Qd2c QPr Qd2d Qd3F Qd3E Q7A Qd2b Q4H Q8B Q81 Qd3I QHI QBQ Que QvO Qzg Qzh Qd2n QET QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import QZ Qan Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Import QBQ Que Qzh QvO Qzg Qd3J QGd.
Open Scope N_scope.
Import QtM Qf3 Qfq Qd3K Qd3Y QUF Qh6 Qrv QPS QXm QKZ QbV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3Z QBQ Que QYH Qd3K Q9R QSV Qh6 QOJ QUK Qdz QSE QbV QcI0 Q63 QtM Qtm Qrv QdT QeO Qac QQ.
Import QfA QZs QCx QL7 QWR Qeg QZt QY0 QUW QaN Qc4 ProtectedGlobal QaX Qax QgU Qit Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qm9 Qmi QJw QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU QG QQ QaY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QOS QZu QfD QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qan Qma QQ QJ QN QEx Qau Qiq QZ Qaa Qat QG Qa7 Qae QaT Qad QsG QDo QqC Quo.
Import HostMemory.
Import QtL QPI QXl Qns QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 QcqF QG QJ QN QT QU QQ Qac Qaw Qah QaJ Qdz QbX QqP Qma Qvt QCW QZ Qae Qad QeS QwK QiG QcqB QcqC.
Import QPS QCW Qvt QqP Qrv Q0r Qcq8.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdr QqC QJ Qae Qaa Qaw QaJ Qab Qan QQ QG QN QT Qac Qad Qev QkZ Que QfD Qw9 Qb2 Qf3.
Open Scope N_scope.
Import QZ QiG QwK Qa7 Qau QaT Q1R QA1 QFP Q2u.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qah QeN QJ SiteTracker QU QG QQ QN QT Qaw QcH Qb6 Qad Qae Qax.
Import QZ Qan Qaa QbX Qac Qc4 Qgv QaN Qab QWS QFP QaP QYP QYT.
Import QYu ProtectedGlobal.
Import HostMemory.
Import Q1o Q2I Qau QA1 QDa Q2t.
Import QZL Qat QHZ QHn QMa QjQ Q39 Q3z QMr QNh QbO Qbs Q1w QTd Qdc QnN Q4n Q4a Q4p ReceiptHistoryRelocationStep Q2r ReceiptHistoryCoveredDestroy Q3b QcF QjA Q2e QZ7 QEJ QT4 Q3P Q3I Q3Q QTR Q4V Qzg QvO Qzh.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q4A Q4G Q4y Q4k Q2s QD1 Q38 Q4z Q1b Q36 QVt Q4l Qdu QHI.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q46 Qpl QEB.
Import panLang.
Import Q5s Q4x.
Import panLang.
Import QbV Q22 QER Qyl QQg QSP QiH QcU QmM Qpv QUJ Qlf QJq Q2V QYm QR1 QZq QEe QtM QH3 QdT QYH Quo QsG Qma.
Import alist.
Import Qdz QeO.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd3F Qd2m Que Qzh QkH Qd2d Q81 Qd3c QBQ QET Qh6 Qtm QSV QFD QcU.
Import Qd3h Q7A Qd3e Qd3d Qd3b Qd3a Qd3Z Q4H Q8B Qd3I Qd3K QvO Qzg Qd3J Q9h QcvM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdBy QdBu QdEV QdEd Qd3i QdEU Qd3D Qd3I Qzg QR1 QZq Qzh Qd3a QdBm QdBv QdBz QdC0 QdC1 Qc3F Qcq8.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ Qad Qah QaT QG Qaw QU Qax Qaa Qac QaX QeS QdT QeO Qab Qdz QaJ QaYm Qma.
Import QaYo QqP.
Import Qc3S.
Import Qc3U Qc3Q QaZU QhZ QaY7 Qae Qev Qc3R.
Import Qc3C Qc39 Qc3E Qc3D Qc3I Qc3W Qan QZ Qke Qc4 Qc3V.
Import Qp8 QKZ QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QdEN QdEM QUF QdEO QdEP QdFw Qcq3 QzZ QqC Qb2.
Import Qdr QEz Qc3G Qc3X QaY QWL QcY3 Qmi QQ1 Qrv Qsf Q0r Qtf Qcq7 QdBx Qcq6 Qcpi QdSa QdSb QdSc QdSd QdSe QdSf QdSg.
Local Opaque evaluate Yi guestAst.
Import Qax.
Import QdEU QdEV SiteTracker Qag7 QbX QqP.
Import Qafa Qss Qb6.
Import QdSh QdSi Qc4.
Import QEb.
Import Qgp QaR Qcw Qao Qbr QaX.
Import Qqm QU Qab.
Import QaMx Qaw QcH Qa5.
Import QfP QaI Qer Qa3 QQ QG QT QN QJ Qah Qg1 Qb6 Qmo Qb2.
Import QC5 QahF Qafa.
Import QcN QcO QzR Qfe Qgr IRBackCapBuilderShift QaJ SiteTracker Qahk QagT QdSj QdzJ.
Import QcrH Qcr6 Qcr5 QdOy QdSk QdSr QdSw QdSx QaA Qap.
Local Opaque evaluate Yi guestAst source_work.
Import Qea0 QcrA Qea1 QdzL Qdzt QeaB.
Local Opaque evaluate Yi guestAst.
  Definition bloom_price:N:=Eval vm_compute in Yls0 1048576.
Lemma YlsQ:bloom_price=Yls0 1048576.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_lookup:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YCI(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma no_bloom_body f ps p sh:FLOOKUP Yi f=Some(ps,(p,sh)) ->YCI p=false.
Proof.
intro D;unfold Yi in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yi.
  Definition at_call(s:S)(p:prog 64)(u:S):=(p=YvU/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YF YvU+bloom_price.
Lemma call_quote:Qbe.normal_quote_using(fun _ _=>None)bloom_only YvU=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S): (forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->Qb5.Ybr(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YCI _(fun _ _=>None)bloom_only _ YvU bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold YvU,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps YvU sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YCI p))(Qch.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlsR(s t:S)bo raw data n cap out:Yn s out ->Yl2i s bo raw data n cap ->(forall i w,i<n ->Yj s data(8*i)=Word w ->few_topics s w) -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n out ->memory t a=memory s a) ->Ylru t raw(YrL YG out)1048576.
Proof.
intros Top Rows0 Few Keep;pose proof Rows0 as(h&Hh&_&Low& ((V0&V8&_) &Pos&Fit&Room&End) &Rows).
destruct(Yl2l s t bo raw data n cap out Top Rows0 Keep)as(Nt&Dt&A&B&C&_).
assert(h=out)by(unfold Yn in Hh,Top;rewrite Top in Hh;now injection Hh);subst h.
change(w2n Yy)with 2952790016 in End.
assert(Off:forall(b:word 64)i,w2n b+i<=w2n out ->w2n(b+n2w i)%w=w2n b+i)by(intros b i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[exact A|split;[exact B|split;[exact C|]]].
rewrite Nt,Dt;cbv zeta;intros i I;destruct(Rows i I)as(w&W&Lo&Hi).
assert(Row:Yp3 t data i=w).
{ unfold Yp3,Y8;rewrite(N.mul_comm i 8),Keep by(rewrite Off by lia;lia);unfold Yj in W;now rewrite W. }
rewrite Row;unfold YrL,Y3G.
split;[rewrite Off by lia;lia|split;[rewrite Off by lia;lia|]].
pose proof(Few i w I W)as F;unfold few_topics,Qbv.Y8 in*.
rewrite Keep by(rewrite Off by lia;lia);exact F.
Qed.
  Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start Yxh e ->reached QG.entry_call start YvU s ->Yn e he ->w2n he<=w2n Yy ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Yl2i e bo raw data m cap ->(forall i w,i<m ->Yj e data(8*i)=Word w ->few_topics e w) ->lreach Yxh e YvU s ->Qb5.Ybr s YvU bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows Few R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdST start s YvU M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(QeN.Yl2 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn e p)in Hp;unfold Yn in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(QeN.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(QeN.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qch.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yac he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
assert(Mb:memory b=memory e)by exact Mem.
assert(Bb:FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo))by(rewrite Gb,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Bo]).
assert(Raw:memory b(bo+n2w 40)%w=panSem.Word raw)by(rewrite Mb;destruct Rows as(h&_&X&_);exact X).
apply bloom_call_work;[|exact Ms].
intros q ls rt(vs&Vals&Look&_).
assert(Vs:vs=[ValWord raw;ValWord he]).
{ assert(Ad:eval b(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)])=Some(ValWord(bo+n2w 40)%w)).
{ cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Bb;reflexivity. }
change(match eval b(panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]))with Some x=>match match eval b(loc "bloom")with Some y=>Some[y]|None=>None end with Some l=>Some(x::l)|None=>None end|None=>None end=Some vs)in Vals.
destruct(eval b(panLang.Load One _))as[x|]eqn:Ld;[|discriminate Vals].
rewrite(loaded_value b _ _ _ x Ad Raw Ld)in Vals.
assert(Lo:eval b(loc "bloom")=Some(ValWord he))by exact Lb.
rewrite Lo in Vals;injection Vals as<-;reflexivity. }
subst vs.
pose proof bloom_lookup as Fn.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qb5.Ybr ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yn entry(Yac he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yac he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YM7 entry(Yac he(n2w 256))he Yc2 Yc1 YG).
{ unfold YM7;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Yl2l e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
pose proof(YlsR e entry bo raw data m cap he He Rows Few(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as Layout.
rewrite YlsQ.
refine(Yls1 entry _ he _ _ _ raw 1048576 ltac:(apply N.le_refl)Setup L Layout _).
rewrite Count;exact Small.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>YgB d s0 k ->Ylrr(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjq YvU bloom_call_price.
Proof.
intros Two Exits;refine(YkjK d _ _ _).
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YkKl(Yae _ _ YeR Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:YdXm start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(YdyI input ctxt s0 k D Roots Next)as Records.
destruct(YhrV input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdXj input ctxt s0 k D Sites Entries)as Inputs.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl33 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkjL d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Rest))as Z;lia. }
destruct(YlsP input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl3K input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl3N start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B) (Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows&Few).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Few Rest r t j E Ok W).
Qed.
End QeaC.
Module QeaD.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO.
Import ast.
Import Qae QagP Qad Qcm QaP QagQ QagR Qph QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5.
Import QdOy QdP QdOz Qbu Qlf Qap QaA.
Local Abbreviation row:=QagS.bloom_log_row.
Local Abbreviation rows:=QagS.bloom_rows.
Import QdP0 Qyf Qb5 QhL QsF QB1 QdJB QdK3 QdW.
Definition clear_bloom:=YGo(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match Yh guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@Yb9 F YF clear_bloom 1000000.
Proof.
refine(YqD F sharp_log_table 4 _[]_(sharp_log_table_ok F)_).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,YGo,loc;open_step;gwalk;try solve[settle|few_bytes].
all:YYm;unfold after in*;lia.
Qed.
Lemma bloom_return F:@Yb9 F YF(panLang.Return(Const(n2w 0)))2.
Proof.
refine(YqD F[]2 _[]_ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qcr7.
Lemma count_by_budget {F}(s:state 64 F)logs:64*Ylc s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,YQp.
generalize(Yl0 s logs)as d;intro d.
generalize(Ylc s logs)as n;intro n.
rewrite<-(N2Nat.id n)at 1.
induction(N.to_nat n)as[|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn[row_prefix];unfold YjE6;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:YM7 s hp out st pad front ->Ya s(strlit "logs")logs ->YEl s logs(YrL front out) ->receipt_budget s logs<=w2n Yy ->Qb5.Ybr s(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=56000000000000000000-2000000).
assert(Q:Qb5.Ybr s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply YyC;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQd s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Preserve:forall a,YrL front out a ->memory u a=memory s a).
{ intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(Y3I s u _ _ Data Preserve)as(Layout&Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n Yy)with 2952790016 in Budget.
apply YTJ;intros n Nv p Pv i[= <-].
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh u _ _(n2w 8)Lu)(Qbv.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh d _ _(n2w 0)Ld)(Qbv.loaded_word _ _)Pv)as PE.
change(p=ValWord(Yl0 u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(Yl0 u logs))d)).
assert(Init:row_inv head hp out st pad front logs(Ylc u logs)(Ylc u logs)).
{ assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ylc;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(YyC rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YF rows)with 4 in B;pose proof(proj1(proj1(proj2(proj2 Layout))))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YI _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End QeaD.
Module QeaE.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO.
Import ast.
Import Qae QagP Qad Qcm QaP QagQ QagR QagS Qagt.
Import Qagu QcrE QcrG Qcr7 QcrD QcrA.
Import QcrH Qcr6 Qcr5.
Import SiteTracker QJ Qagt Qagu.
Import QdOx QeaD QdOy Qb5.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->Qb5.Ybr(set_locals ls(dec_clock en))p 56000000000000000000.
Import Qcr7.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->w2n buf<=w2n hp ->Ya s(strlit "logs")logs ->YEl s logs(YrL front buf) ->receipt_budget s logs<=w2n Yy ->lreach(YdUR g yes no)s YdUQ en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(Ykrq s en(strlit "bloom")(Const(n2w 256))_ 256 hp M H Fit ltac:(vm_compute;reflexivity)eq_refl R)as(b&Mb&L&Mem&Hb&Room&Top&Body&G).
pose proof(Ykrr _ _ _ _ _ Body)as ->.
assert(Ob:Ya en(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:Ya en(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:Yb5 en st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh(vs&Args&Look&_).
cbn[OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match goal with|- Qb5.Ybr ?e _ _=>set(entry:=e)end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
refine(priced_bloom entry _ hp st pad front logs(conj Mb(conj O(conj Hb(conj Layout(conj Top(conj(N.le_trans _ _ _ Fit Cap)Room))))))B _ _).
all:destruct(Y3I s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D&C&Bounds&Cells) &Same).
2:rewrite Same;exact Budget.
assert(Shift:forall a,YrL front buf a ->YrL front hp a).
{ intros a(Hi&Free);split;[exact Hi|unfold Y3G in*;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P&A&Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QeaE.
Module QeaF.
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
Import QN QT QU QQ Qbb QYI Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP QagN.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO QaO.
Import ast.
Import Qae QagP Qad Qcm QaP QagQ QagR QagS Qagt Qagu QagN Qags.
Import QcrH Qagv QcrD Qcr7 QcrA.
Import QcrI QdOx QeaE SiteTracker.
Theorem lexical_fields {F}(s t:state 64 F)buf hp st pad front guard g yes no logs:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YEl s logs(YrL front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->lreach(receipt_fields guard g yes no)s YdUQ t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yo;lia).
destruct(QeN.lreach_seq _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Status&Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QeN.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Bad|(v&Advance&Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(YjEf s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdS9 "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yo;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QeN.lreach_seq _ _ _ _ _ Tail2)as[(Bad&_)|[Bad|(x&Word&Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QeN.lreach_seq _ _ _ _ _ Tail3)as[(Bad&_)|[Bad|(y&Inc&Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(Y05(loc "cumulative_gas"),v)=(None,y))by(exact(YdUW _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEJ v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yo;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybf(strlit "start")(Y05(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybf(strlit "logs")(Y05(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,YrL front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y3G in Free;rewrite Area by lia;apply W;lia. }
destruct(Y3I s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout(proj1 Room)Ly DataY ltac:(rewrite Eq;lia)Scope).
Qed.
End QeaF.
Module QeaG.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdP.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagO.
Import ast.
Import Qae QagP Qad Qcm QaP QagQ QagR QagS Qagt Qagu Qags Qagv Qbf.
Import QVt QcrI QcrD Qcr7 QcrH QcrA.
Import QdOx QeaE QeaF SiteTracker QJ.
Theorem receipt_reached_bloom {F}(s t:state 64 F)hp st pad front logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb5 s st pad front ->Ya s(strlit "logs")logs ->YEl s logs(YrL front hp) ->lreach(Yh guestFn_encode_receipt)s YdUQ t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QeN.Yl2 _ _ _ _ _ _ _ _ Run)as[(Bad&_)|(pc&ls&sh&val&mid& (vs&Args&Look&_) &Bound&_&Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb2 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y3I s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YjEI entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdUY=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdUY;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Ykrq b t(strlit "buf")YdUY _(receipt_budget s logs+400)hp Mb Hb Fit Small Sz Alloc)as(c&Mc&Lc&Mcb&Hc&Room&Top&Body&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(QqW.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad&_)|(start&Read&Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybh _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(QqW.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad&_)|(p&Read&Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybh _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(QqW.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad&_)|(w&_&Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(YdUZ "succeeded")(YdUZ "tx_type")YdUa YdUb)head YdUQ t)in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,YrL front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y3I s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields).
Qed.
End QeaG.
Module QeaH.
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
Import QN QT QQ QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qkg Qac Qbb.
Import Qc4 Qdn ProtectedGlobal Qd4.
Import QEB QVt QaP.
Import QAs QcrK QcrH QcrD.
Import QcrP QdOw QeaG QeaE.
Theorem receipt_bloom_bound {F}(s en:state 64 F)out:mapped s ->Yj9(Ylb(w2n out+96))s ->YdTu s out ->reached Yb3 s(Yh guestFn_encode_receipt)en ->YjF9 en ->forall t,reached(Yh guestFn_encode_receipt)en(Yh guestFn_logs_bloom)t ->Qb5.Ybr t(Yh guestFn_logs_bloom)56000000000000000000.
Proof.
intros M Floor(Physical&Layout)At Inputs t Path.
destruct(YdUx s out M Floor en At)as(hp&H&Low&Hi).
pose proof(YdUw s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(Ykrp en t(proj1 Me)Path)as(u&ls&rt&Lex&Ent& ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QeaH.
Module QeaI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW QhL QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
Import QrR.
Definition finish_steps(vs:list(panSem.v 64)):N:=match vs with[panSem.Val(Word d);panSem.Val(Word p)]=>800+YiH(w2n(p-(d+n2w 9))%w)|_=>800 end.
Definition YlsS(vs:list(panSem.v 64))(v:panSem.v 64):Prop:=match vs,v with|[panSem.Val(Word d);panSem.Val(Word p)],panSem.Val(Word x)=>exists h:word 64,1<=w2n h/\w2n h<=9/\ x=(h+(p-(d+n2w 9)))%w|_,_=>False end.
Theorem finish_list_spec F:@spec_ok F(strlit "rlp_finish_list") (priced finish_steps YlsS).
Proof.
eapply(body_ok F[(strlit "rlp_list_header_len",_);(strlit "memcpy",_);(strlit "rlp_encode_list_header",_)]20);[tables;[exact(Yhw7 F)|exact(Y7V F)|exact(YhwD F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr];destruct vs as[|[[d]|?|? ?] [|[[p]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
cbn[finish_steps]in Hx,Hr;unfold guestFn_rlp_finish_list;walk.
all:repeat match goal with H:_<=YiH ?a|-_=>progress change a with(w2n(p-(d+n2w 9))%w)in H end.
all:try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|cbn[YlsS];eexists;split;[|split;[|reflexivity]];unfold YEB in*;lia]].
Qed.
Definition enc_table:specs:=[(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yss(w2n n)|_=>0 end)YMW);(strlit "rlp_finish_list",priced finish_steps YlsS)].
Lemma enc_table_ok F:@specs_ok F enc_table.
Proof. unfold enc_table;tables;[exact(YhwG F)|exact(finish_list_spec F)]. Qed.
Lemma pushed_end(d p h:word 64): ((d+(h+(p-(d+n2w 9))))+n2w 9)%w=(p+h)%w.
Proof.
rewrite(WORD_ADD_COMM d), <-!WORD_ADD_ASSOC,WORD_SUB_ADD,WORD_ADD_COMM. reflexivity.
Qed.
Lemma YlsT(d p h:word 64):9<=w2n(d+n2w 9)%w/\ w2n(d+n2w 9)%w<=w2n p ->w2n p<=Yco+100 ->1<=w2n h ->w2n h<=9 ->w2n(d+(h+(p-(d+n2w 9))))%w+9=w2n p+w2n h.
Proof.
intros A B C D.
destruct(YhvL(d+(h+(p-(d+n2w 9))))%w(n2w 9))as[E|E];rewrite pushed_end,sum_value, (Y1y 9)in E by(unfold wrap,Yco in*;lia).
- lia.
- destruct(YhvL d(n2w 9))as[L|L];rewrite(Y1y 9)in L by(unfold wrap;lia).
+unfold Yco,wrap in*;pose proof(Ykd(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
+unfold Yco,wrap in*;pose proof(Ykd(d+(h+(p-(d+n2w 9))))%w);unfold wrap in*;lia.
Qed.
End QeaI.
Module QeaJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QdJB Qrj.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work Y6H.
Import QrR QeaI.
Definition enc_price:N:=60000000000000.
Definition enc_state p n logs dst(a0:N) (l:env) (_:world)a:=exists i q,inside p(8*i) /\ l=[(strlit "i",ValWord(n2w i));(strlit "q",ValWord q);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord dst);(strlit "logs",ValWord logs)] /\a<=a0+10000*i+200*N.min(w2n(q+n2w 9)%w) (Yco+200).
Definition topics_state p n lg d i q log r nt a(l:env) (_:world)b:=exists j t w,l=[(strlit "j",ValWord j);(strlit "nt",ValWord nt);(strlit "t",ValWord t); (strlit "tstart",ValWord r);(strlit "w",ValWord w);(strlit "r",ValWord r); (strlit "log",ValWord log);(strlit "i",ValWord(n2w i));(strlit "q",ValWord q); (strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "dst",ValWord d);(strlit "logs",ValWord lg)] /\ w2n t<=Yco+100/\w2n r+9<=w2n t/\b+100*w2n r<=a+2000+100*w2n t.
Ltac enc_reduce:=cbn[vc turn panSem.ValWord ev evs word_of words_of op_word fresh YeA str_eqb Ascii.eqb Bool.eqb andb assoc upd drop_name entry_env Yh panLang.body ZIP map List.map fst snd List.app rev List.rev Yhrh Ydwp priced returns Yfq pcost ecost ecosts Pos.add Pos.succ Pos.add_carry];lazy[pcost ecost ecosts Pos.add Pos.succ Pos.add_carry].
Local Opaque goes.
Ltac decomp_cost:=repeat match goal with|- _/\ _=>split| |- forall _,_=>intro end.
Lemma short_copy n:YiH n<=1000000000000.
Proof. unfold YiH,Yhb;lia. Qed.
Lemma short_string n:Yss n<=1000000000000.
Proof. unfold Yss,Yhb;lia. Qed.
Lemma short_finish vs:finish_steps vs<=1100000000000.
Proof. unfold finish_steps;repeat match goal with|- context[match ?v with _=>_ end]=>destruct v end;try lia.
match goal with|- 800+YiH ?n<=_=>pose proof(short_copy n);lia end.
Qed.
Ltac tail_pay Cost Small Rest Pay:=unfold after,enc_price,Yco in*;repeat match goal with|H:?c<=finish_steps ?vs|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_finish vs))as B;clear H|H:?c<=Yss ?n|-_=>let B:=fresh in pose proof(N.le_trans c _ _ H(short_string n))as B;clear H end;repeat match goal with|H:?c<=1100000000000|- _=>revert H|H:?c<=1000000000000|- _=>revert H end;clear - Cost Small Rest Pay;intros;lia.
Theorem enc_work F:@Yb9 F YF(Yh guestFn_encode_logs)enc_price.
Proof.
refine(YqD F enc_table 6 _[strlit "dst";strlit "logs"]_(enc_table_ok F)_).
intros vs w L;destruct vs as[|d[|lg[|? ?]]];try discriminate L;clear L.
set(kx:=fun k:N=>k<=enc_price);set(kr:=fun(_:panSem.v 64) (_:world) (k:N)=>k<=enc_price).
assert(Hx:forall k,k<=enc_price ->kx k)by(intros k H;exact H).
assert(Hr:forall v w' k,k<=enc_price ->True ->kr v w' k)by(intros ? ? k H _;exact H).
change(fun(_:env) (_:world) (k:N)=>k<=enc_price)with(fun(_:env) (_:world)=>kx).
clearbody kx kr.
destruct lg as[[lg]|?|? ?];destruct d as[[d]|?|? ?];unfold guestFn_encode_logs,enc_table;open_step;gwalk;try solve[apply Hx;unfold after,enc_price;lia].
generalize(Ygo w(lg+n2w 0)%w) (Ygo w(lg+n2w 8)%w);intros p n.
apply(Ye0(enc_state p n lg d 100)).
{ exists 0,(d+n2w 9)%w;split;[left;reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u a(i&q&In& -> &Pay);reduce;pose proof(Y5r _ _ In)as Top;unfold Yhb in Top.
assert(Rest:a<=46000000000000)by(unfold Yco in*;lia).
split;[apply Hx;unfold after,enc_price;lia|split;intro G].
2:{ gwalk;apply Hx;unfold after,enc_price in*;try match goal with H:?c<=finish_steps ?vs|-_=>pose proof(N.le_trans c _ _ H(short_finish vs));clear H end;lia. }
split;[apply Hx;unfold after,enc_price;lia|intro D].
pose proof(next_cell p i In D)as In'.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,Yss,Yhb in*;lia].
values.
match goal with|- goes ?T(Datatypes.S ?m) ?p ?l ?w ?a ?kx ?kb ?kn ?kr=>refine(YhvP T m p l w a kx kb kn kr eq_refl _)end.
match goal with|- context[Seq(While _ _) ?q] =>set(tail:=q)end.
enc_reduce.
decomp_cost.
all:try solve[apply Hx;unfold after,enc_price,Yss,Yhb in*;lia].
change(w2n(n2w 20:word 64))with 20 in*.
cbn[YMW]in H3.
destruct H3 as(L&_&_&Hi&Fit).
apply(Ye0(topics_state p n lg d i q(Ygo u(p+n2w i*n2w 8)%w) (q+n2w 9+w0)%w(Ygo w' (Ygo u(p+n2w i*n2w 8)%w+n2w 16)%w)a)).
{ exists(n2w 0),(q+n2w 9+w0+n2w 9)%w,w0;split;[reflexivity|split].
- rewrite sum_value;change(w2n(n2w 9:word 64))with 9;rewrite sum_value;unfold wrap,Yco in*;lia.
- pose proof(Y1y 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap,Yco in*;lia))as Early.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap,Yco in*;lia))as Later.
unfold after,Yss in*;lia. }
intros l v b(j&t&old& -> &Small&Grow&Cost);unfold turn;enc_reduce.
split;[apply Hx;unfold after,enc_price,Yco in*;lia|split;intro Test].
- decomp_cost. all:try solve[apply Hx;unfold after,enc_price,Yco,Yss,Yhb in*;lia].
destruct v0 as[[x]|?|? ?];cbn[YMW]in H6;try solve[tauto].
destruct H6 as(_&_&Lo&_&Safe).
change(w2n(n2w 32:word 64))with 32 in*.
enc_reduce;split;[apply Hx;unfold after,Yco,enc_price,Yss in*;lia|].
exists(j+n2w 1)%w,(t+x)%w,x;split;[reflexivity|].
rewrite sum_value by(unfold wrap,Yco in*;lia).
split;unfold after,Yss in*;lia.
- unfold tail;enc_reduce.
repeat first[progress values|unknown|match goal with|- _/\ _=>split| |- forall _,_=>intro end];try exact I;try solve[apply Hx;tail_pay Cost Small Rest Pay].
exists(i+1),(q+w3)%w;split;[exact In'|split;[rewrite word_add_n2w;reflexivity|]].
cbn[YlsS]in H5,H11;destruct H5 as(h&A&B&Eq);destruct H11 as(g&C&Dg&Eg).
cbn[YMW]in H9;destruct H9 as(_&_&Data&_&Room).
clear - Pay Fit Cost Grow Small H3 H8 H10 A B Eq C Dg Eg Data Room.
unfold Yco in*.
pose proof(Y1y 9 ltac:(unfold wrap;lia))as Nine.
pose proof(sum_value(q+n2w 9)%w w0 ltac:(unfold wrap;lia))as E0.
pose proof(sum_value(q+n2w 9+w0)%w(n2w 9)ltac:(unfold wrap;lia))as E1.
assert(E2:w2n(q+n2w 9+w0+w1)%w+9=w2n t+w2n h).
{ rewrite Eq;apply YlsT;unfold Yco;lia. }
pose proof(sum_value(q+n2w 9+w0+w1)%w w2 ltac:(unfold wrap;lia))as E3.
rewrite Eg,pushed_end,(sum_value _ g)by(unfold wrap;lia).
cbn[finish_steps panSem.ValWord]in H3,H10.
unfold YiH in H3,H10.
rewrite sub_value in H3,H10 by lia.
unfold after,Yss in*;lia.
Qed.
End QeaJ.
Module QeaK.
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
Import QaA Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC Qa7 Qw9 QiG Q1Q Qtm Qmi QzZ QMq Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu QbBM QahO ProtectedGlobal Qcrw QbO Qac Qbg QaT Qat Qau Qha QnN Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqy Qcqz Qcr0 Q9S Q6W Qcrc Qcrd.
Import QN QT QG QJ QY QaN QcB QaV Qav QAY Qa4 Qkg Q6d Qaf Qcqp.
Import Basic HostMemory.
Import QcO Qgr Qdq Qfe IRBackCapBuilderShift.
Import QdOs QeaH QeaJ QdPF QdOq QfV Qxz QcB Qav Qbg QaV QY Qkg Qa4 QAY QdFR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Definition receipt_price:N:=Eval vm_compute in match YmK(YiL receipt_table)2 enc with Some n=>n|None=>0 end.
Lemma receipt_computed:YmK(YiL receipt_table)2 enc=Some receipt_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qb5.Ybr t(Yh guestFn_logs_bloom)56000000000000000000) ->Yb0 enc en enc receipt_price.
Proof.
intro Bloom;refine(YUn enc en _ 2(Yz1 enc en receipt_table _)enc _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply YdP,enc_work.
Qed.
  Definition enc_name(f:funname):=bool_decide(f=strlit "encode_receipt").
Definition enc_header(p:prog 64):bool:=match p with DecCall k _ f _ _=>bool_decide(k=strlit "bound" /\f=strlit "logs_encoded_bound")|_=>false end.
Definition enc_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>enc_name f|_=>false end.
Definition out_mark(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "used_before_refund")|_=>false end.
Definition calls_no_enc f:=negb(enc_name f).
Definition later_calls f:=Yyy f&&negb(enc_name f).
Lemma encoder_checks: (forallb(Yrh enc_header enc_name)(functions guestAst)=true/\forallb(YaG(Yij enc_header(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij enc_header(fun _=>false))(fun _=>true)QG.entry_call=true/\enc_header enc=true/\enc_header QG.entry_call=false) /\ (forallb(cut_entry out_mark enc_call calls_no_enc)(functions guestAst)=true/\Yft out_mark enc_call calls_no_enc QG.entry_call=true) /\ YeI out_mark QG.entry_call=[Yd0] /\ (forallb(YaG enc_call later_calls)(functions guestAst)=true/\ forallb(fun p=>excludes_site enc_call later_calls p)(YeI YJt QG.entry_call)=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem encoder_caller(start en:state 64 HostMemory.HostMemory):panSem.code start=Yi ->reached QG.entry_call start enc en ->exists caller,reached QG.entry_call start Yd0 caller/\reached Yb3 caller enc en.
Proof.
intros C At;destruct encoder_checks as((D&P&Top&Hit&Off) & (Closed&Init) &Only&Ex&Tail).
destruct(Ygd enc_header(fun _=>false)enc_name D P QG.entry_call start en enc C Top Off At Hit)as(site&v&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
assert(Mk:enc_call site=true)by(destruct site;try contradiction;destruct Here as(-> &_);exact N).
assert(Bad:Yft out_mark enc_call calls_no_enc site=false).
{ pose proof N as N0;unfold enc_name in N0;apply bool_decide_spec in N0;subst f.
destruct site as[| | | | | | | | | | | |kind g xs|k sh g xs b| | | | | | |];try contradiction;destruct Here as(-> &_).
- destruct kind as[[dst[[tag[key h]]|]]|];reflexivity.
- reflexivity. }
destruct(Yfz _ _ _ Closed QG.entry_call start site v C Init Bad Path)as(q&u&Cut&Ru&Way).
pose proof(Yc3 _ _ _ _ _ C Ru Cut)as In;rewrite Only in In;destruct In as[<-|[]].
exists u;split;[exact Ru|].
pose proof(YJ _ _ C _ _ Ru)as Cu.
destruct(Yk92 YJt _ _ _ _ Way)as[(site1&R1&K1)|(m&t&Mm&R1&R2)].
- specialize(K1 f args Here);refine(reached_child _ _ _ _ _ _ R1 _);rewrite E;exact(Qj6.call_child _ _ _ _ _ _ _ K1 En).
- exfalso;pose proof(reached_trans _ _ _ _ _ _ Ru R1)as Rm.
pose proof(Yc3 _ _ _ _ _ C Rm Mm)as Im;rewrite forallb_forall in Tail;specialize(Tail m Im).
pose proof(YaS enc_call later_calls Ex _ _ _ _(YJ _ _ C _ _ Rm)Tail R2);congruence.
Qed.
Theorem covered_receipt:Yjq enc receipt_price.
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(YksC YcE YeR)));intros input ctxt s0 k(Facts&Callers).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
refine(receipt_work en _ en r t j(reached_root _ _)Me E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QeaK.
Module QeaL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr.
Open Scope N_scope.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ QBV.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QAb.
Import Qxu Q2v QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS Q4q.
Import Qdes Q4q.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QAb Qww QJ Qfc Qf5 Qdeq QdgZ Qdhc.
Import Qdeu SiteTracker QdMI QiX QcK.
Import panSem.
Import Qdhl QdfH Qdf5 QdfG Qdhk QTw Qdeu.
Import panSem.
Local Opaque evaluate Yi source_work.
  Import Qdhp Qdhr QdiW QdjM.
Local Abbreviation isb:=(Yh guestFn_is_warm_address).
Import QdjN.
Definition dry_pre_row:YbU:=Yeu QdjV.dry_pre.
Definition dry_table T X P:=fold_live lean_rate T X P 200(List.app Qdhm.extra_plan read_set_plan) (dry_pre_row::Qdhm.write_row::Qdhi.scan_row::copy_row::zero_row::code_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition dry_call_rows:list YbU:=Eval vm_compute in List.map(fun f=>(f,([]:list rng,match tested_walk dry_table f with Some n=>n|None=>0 end)))test_names.
Print dry_call_rows.
Local Opaque test_spine read_set_table op_rows op_loops few_paid lwalk hcall fold_live set_rows read_rows.
Local Opaque dry_table.
End QeaL.
Module QeaM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QmN.
Open Scope N_scope.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import QJ QY QBV.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QdP QG5 QAZ QBo QgA Qac QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QnM Qch Qnr QTw.
Import QY QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS QmN Q4q.
Import Qdes Q4q QdgG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeq QdgZ Qdhc.
Import Qdeu SiteTracker QdMI QiX Qv0 QcK.
Import panSem.
Import Qdhl QdfH Qdf5 QdfG Qdhk QTw Qdeu.
Import panSem.
Local Opaque evaluate Yi source_work.
  Import Qdhp Qdhr QdiW Qdiu QdjM.
Local Abbreviation isb:=(Yh guestFn_is_warm_address).
Import QdjN.
Import QeaL QdgG QdkT QdkQ QdkU.
Import HostMemory.
Import panSem.
  Definition low_table T X P:=QdkK.YlSd::Qdfq.fold_live lean_rate T X P 200(List.app Qdhm.extra_plan read_set_plan) (Qdka.ds_row::dry_pre_row::Qdhm.write_row::Qdhi.scan_row::QdjR.zero_row::copy_row::zero_row::store_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition code_call_rows:list YbU:=Eval vm_compute in List.map(fun f=>(f,([]:list rng,match tested_walk low_table f with Some n=>n|None=>0 end)))test_names.
Print code_call_rows.
Lemma code_call_checked:List.forallb(fun a:YbU=>List.existsb(YeA(fst a))test_names&&(match fst(snd a)with[]=>true|_=>false end&&Yei(tested_walk low_table(fst a)) (snd(snd a))))code_call_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque test_spine read_set_table op_rows op_loops few_paid lwalk hcall fold_live set_rows read_rows.
Lemma low_table_hold(root:prog 64)(start:state 64 HostMemory.HostMemory):walk_facts root start ->Ycq lean_rate root start dry_pre_row ->Ybx lean_rate root start Qdka.ds_row ->Ybx lean_rate root start Qdhi.scan_row ->slab_reads root start ->Q4b.YjK root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->priced_stores root start ->List.Forall(Ybx lean_rate root start) (low_table(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intros W Dry Des Scan Rd St Hcode(Hst&Exp);pose proof W as(Given&Pre&Hot).
unfold low_table;constructor;[exact(Exp lean_rate)|];apply Qdfq.fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact Des|].
constructor;[exact(YH1 _ _ _ _ Dry)|].
constructor;[exact(Qdhm.write_row_alive root start)|].
constructor;[exact Scan|].
constructor;[exact(QdjR.YlRa lean_rate root start)|].
pose proof(memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(store_code_alive root start W St Hcode Hst)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Local Opaque low_table.
Theorem code_call_rows_alive(root:prog 64) (start:state 64 HostMemory.HostMemory):walk_facts root start ->Ycq lean_rate root start dry_pre_row ->Ybx lean_rate root start Qdka.ds_row ->Ybx lean_rate root start Qdhi.scan_row -> (forall f,List.In f test_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z/\Q4b.YjK(bodyof f)z/\ (forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e) /\priced_stores(bodyof f)z/\YlRN(bodyof f)z) ->List.Forall(Ybx lean_rate root start)code_call_rows.
Proof.
intros W Dry Des Scan Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)code_call_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(YdD f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity);subst body.
pose proof(walk_facts_at root start(bodyof f)s W At)as Wg;pose proof Wg as(Given&Pre&Hot).
pose proof(op_rows_hold(bodyof f)s more_extras Given)as Ts.
destruct(Rd f Ig s At)as(Sl&Se&Co&Sr&Te).
pose proof(YeG _ _ Q3)as Q4;unfold tested_walk in Q4;cbv zeta in Q4.
assert(D2:Ycq lean_rate(bodyof f)s dry_pre_row)by(intros ps' b sh' D' x vs' Ax;exact(Dry ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(E2:Ybx lean_rate(bodyof f)s Qdka.ds_row)by(intros ps' b sh' D' x vs' Ax;exact(Des ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(S2:Ybx lean_rate(bodyof f)s Qdhi.scan_row)by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
refine(YlRZ lean_rate(op_rows more_extras)op_loops _ _ test_row hcall(bodyof f)s Ts(op_loops_hold _ _) (few_paid_hold(bodyof f)s Given Pre Hot) (low_table_hold(bodyof f)s Wg D2 E2 S2 Sl Se Co Sr)_ 60(bodyof f) []n s Q4(lr0 _ _)M H(knows_none _ s)).
intros x sh0 g args q y b ls rt Mi L En.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as My.
pose proof(Te _ _ ls Mi L)as Ok.
assert(g=strlit "is_warm_address")as ->.
{ Local Transparent hcall.
unfold hcall in Mi;destruct args as[|[] [|]];try discriminate Mi;repeat match type of Mi with context[match ?v with _=>_ end]=>destruct v;try discriminate Mi end;apply andb_true_iff in Mi as[Mi _];apply bool_decide_spec in Mi;exact Mi. }
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "is_warm_address")=isb)by(vm_compute;reflexivity).
rewrite Bg in Eb;subst b.
exact(test_row_alive(set_locals ls(dec_clock y)) (proj1 My)Ok).
Qed.
End QeaM.
Module QeaN.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import QJ QY QyV QBV QfM.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import QdW Qf5 QcL QGX QJl QFx Qxu Qq0 QHt.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qdu QcL QfM.
Import Qka QtJ QI3 Qfg QfM QOK Qxu Q7J.
Import QHt QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QY QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v Qdkf QmN Q4q Qxu Qden Qder.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5 Qdf6 QdfF Qdhp.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(Ya9 YR s)Yfe ->Yb0 YR s(Yh guestFn_destroy_storage)YiB ->List.Forall(Ya9 YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(Ya9 YR s)Yfe ->Yb0 YR s(Yh guestFn_destroy_storage)YiB ->List.Forall(Ya9 YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers).
Proof. intros At E f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Q2v QTw QnM Qch Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz Qat QT QJ Qab QnN QN QaT Qau Qkr QmN QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QnM Q4q QQz.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Q2v QTw QnM Qch Qdes Q4q Qdeu Qdev Qdf5 Qdf6 QdfG.
Import Qdkh.
Import Qdki QdgG QdkT QdkQ QdkU.
Import HostMemory.
Import panSem.
  Definition read_table T X P:=fold_live lean_rate T X P 200(List.app((strlit "access_gas_cost",[top])::Qdhm.extra_plan) (List.app read_set_plan[(strlit "stack_push_word",[top]);(strlit "op_extcodesize",[])])) (warm_row::Qdhm.write_row::Qdhi.scan_row::copy_row::zero_row::store_row::List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition code_read_rows:list YbU:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_table T X P in List.map(fun f=>(f,([],plain_fee R f)))reader_names).
Print code_read_rows.
Lemma code_read_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=read_table T X P in List.forallb(fun a:YbU=>List.existsb(YeA(fst a))reader_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))code_read_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Under.
Context(root:prog 64) (start:state 64 HostMemory.HostMemory).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma read_table_hold:Ybx lean_rate root start Qdhi.scan_row ->slab_reads root start ->Q4b.YjK root start -> (forall e,reached root start(Yh guestFn_get_code)e ->code_here e) ->warm_tests root start ->ready_stores root start ->List.Forall(Ybx lean_rate root start) (read_table T op_loops P).
Proof.
intros Scan Rd St Hcode Wt Hst;unfold read_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(test_row_here root start Wt)|].
constructor;[exact(Qdhm.write_row_alive root start)|].
constructor;[exact Scan|].
pose proof(memory_rows_hold root start)as Mem.
constructor;[exact(List.Forall_inv Mem)|].
constructor;[exact(List.Forall_inv(List.Forall_inv_tail Mem))|].
constructor;[exact(store_code_alive root start(conj Given(conj Pre Hot))St Hcode Hst)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem code_read_rows_alive(root:prog 64) (start:state 64 HostMemory.HostMemory):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->Ybx lean_rate root start Qdhi.scan_row -> (forall f,List.In f reader_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z/\Q4b.YjK(bodyof f)z/\(forall e,reached(bodyof f)z(Yh guestFn_get_code)e ->code_here e) /\warm_tests(bodyof f)z/\ready_stores(bodyof f)z) ->List.Forall(Ybx lean_rate root start)code_read_rows.
Proof.
intros Given Pre Hot Scan Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)code_read_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(YdD f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s/\Q4b.YjK body s/\(forall e,reached body s(Yh guestFn_get_code)e ->code_here e) /\warm_tests body s/\ready_stores body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(Ya9 body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate body s(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu Qddu.witness_rate body s(QfM.Ybu Qddx.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
assert(S2:Ybx lean_rate body s Qdhi.scan_row)by(intros ps' b sh' D' x vs' Ax;exact(Scan ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
exact(proj1(List.Forall_forall _ _)(read_table_hold body s G2 P2 H2 S2(proj1 Rs)(proj1(proj2 Rs))(proj1(proj2(proj2 Rs)))(proj1(proj2(proj2(proj2 Rs))))(proj2(proj2(proj2(proj2 Rs)))))(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End QeaN.
Module QeaO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QmN.
Open Scope N_scope.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import QJ QY.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QdP QG5 QAZ QBo QgA Qac QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qaq Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QnM Qch Qnr QTw.
Import QY QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS QmN Q4q.
Import Qdes Q4q QdgG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeq QdgZ Qdhc.
Import Qdeu SiteTracker QdMI QiX Qv0 QcK.
Import panSem.
Import Qdhl Qdhn Qdf5 QdfG Qdhk QTw Qdeu.
Import panSem.
Local Opaque evaluate Yi source_work.
Import Qdho Qdkl.
Import panSem.
Local Opaque evaluate Yi source_work.
  Local Abbreviation deb:=(Yh guestFn_op_selfdestruct).
  Definition move_plan:list(mlstring*list rng):=let top:=(0,18446744073709551615)in[(strlit "destroy_account",[top]);(strlit "modify_state_commit",[top;top]);(strlit "move_ether",[top;top;top])].
Definition drop_table T X P:=Qdfq.fold_live lean_rate T X P 200 move_plan(Qdka.ds_row::read_set_table T X P).
Definition drop_walk:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in arm_spine lean_rate T X P(Qdkp.test_row::drop_table T X P)scratch_row 60[]deb.
Definition drop_fee:=Eval vm_compute in match drop_walk with Some n=>n|None=>0 end.
Print drop_fee.
Lemma drop_checked:Yei drop_walk drop_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition drop_row:YbU:=(strlit "op_selfdestruct",([],drop_fee)).
Lemma check_row {F}(root:prog 64)(start:state 64 F):ready_checks root start ->Ybx lean_rate root start Qdkp.test_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd Qdkp.test_row]in*.
assert(Ds:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",panLang.One)],(Yh guestFn_is_warm_address,panLang.One)))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct(Ok s At)as(ev&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ex&Links&Ru).
exact(Qdkq.YlSx lean_rate s ev bs pl rows n bo arr tx log builder msg fence first M H Ex Links Ru).
Qed.
Theorem drop_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Ybx lean_rate root start Qdka.ds_row -> (forall z,reached root start deb z ->slab_reads deb z/\Q4b.YjK deb z/\(forall e,reached deb z(Yh guestFn_get_code)e ->code_here e) /\YlR9 z/\ready_checks deb z) ->Ybx lean_rate root start drop_row.
Proof.
intros W Des Rd ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd drop_row]in*.
assert(D0:exists p sh0,FLOOKUP Yi(strlit "op_selfdestruct")=Some(p,(deb,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct D0 as(p0&s0&D0);rewrite D0 in D;injection D as<- <- <-.
pose proof(walk_facts_at root start deb s W At)as Wg;pose proof Wg as(Given&Pre&Hot).
pose proof(op_rows_hold deb s more_extras Given)as Ts.
destruct(Rd s At)as(Sl&Se&Co&De&Ch).
assert(Tab:List.Forall(Ybx lean_rate deb s)(drop_table(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops))).
{ unfold drop_table;apply Qdfq.fold_live_ok;[exact Ts|apply op_loops_hold|exact(few_paid_hold deb s Given Pre Hot)|].
constructor;[|exact(read_set_table_hold deb s Given Pre Hot Sl Se Co)].
intros ps' b sh' D' x vs' Ax;exact(Des ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax)). }
refine(arm_spine_ok lean_rate(op_rows more_extras)op_loops _ _ scratch_row deb s Ts(op_loops_hold _ _) (few_paid_hold deb s Given Pre Hot) (List.Forall_cons _(check_row deb s Ch)Tab)_ 60 deb[]drop_fee s(YeG _ _ drop_checked) (lr0 _ _)M H(knows_none _ s)).
intros args y b ls rt L En;change(fst scratch_row)with(strlit "htab_set")in L,En.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "htab_set")args:prog 64)(strlit "htab_set")args)by(split;reflexivity).
pose proof(De _ _ _ _ _ _ L Here En)as Ok.
pose proof(entry_code y _ args b ls rt(proj1 My)En)as Eb.
assert(Bg:bodyof(strlit "htab_set")=Yh guestFn_htab_set)by(vm_compute;reflexivity).
rewrite Bg in Eb;subst b.
exact(scratch_row_alive(set_locals ls(dec_clock y)) (proj1 My)Ok).
Qed.
End QeaO.
Module QeaP.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qc6 Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh QMm QtJ.
Import Qcn Qc6 QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr Qwv QuZ Qa3 QkB Qki Qdu Qc6 QcL QfM Ql7.
Import QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 QAb Q2v Q4q QdjN Qxu Qden Qder Qdev Qdf6.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdfF Qdhp.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk op_rows op_loops Yff YgQ fold_live grow.
  Import QeaM.
Definition reduced_rows:=List.app QeaN.code_read_rows(List.app[QdkR.tstore_row;QdkR.tload_row;QdkR.self_row]open_rows).
  Inductive part:=Whole|Quiet|Opening.
Definition tags(m:part):list N:=match m with Whole=>[241;242;244;250;255;49;63;59;60;71;93;92]|Quiet=>[255;49;63;59;60;71;93;92]|Opening=>[241;242;244;250]end.
Definition ranges_for m:=List.map(fun k=>(k,k))(tags m).
Definition tested(m:part):=match m with Quiet=>[]|_=>code_call_rows end.
Definition cost m:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(List.app(List.app(tested m) (QeaO.drop_row::reduced_rows)) (transient_mid T X P))) (ranges_for m).
Definition cases:=Eval vm_compute in(match cost Whole with Some n=>n|None=>0 end,match cost Quiet with Some n=>n|None=>0 end,match cost Opening with Some n=>n|None=>0 end).
Definition mid_for(m:part):=match m with Whole=>fst(fst cases)|Quiet=>snd(fst cases)|Opening=>snd cases end.
Print cases.
Lemma dry_checked m:Yei(cost m) (mid_for m)=true.
Proof. destruct m;vm_cast_no_check(eq_refl true). Qed.
Definition focal_price:=Eval vm_compute in 139+N.max(mid_for Whole)(mid_for Quiet).
Definition opening_price:=Eval vm_compute in 139+mid_for Opening.
Print focal_price.
Print opening_price.
Section Round.
Variable active:part.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
  Hypothesis Calls:List.Forall(Ybx lean_rate root start) (List.app(tested active) (QeaO.drop_row::reduced_rows)).
Lemma low_ranges:List.forallb(fun v=>List.existsb(fun a=>insideb a v) (ranges_for active)) (tags active)=true.
Proof. destruct active;vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a(ranges_for active) ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->YcR lean_rate s dispatcher(mid_for active).
Proof.
intros Ia Site M H Kn.
destruct(YDW _ _ _ a(YeG _ _(dry_checked active))Ia)as(j&Q&Le).
exact(YjG _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (proj2(List.Forall_app _ _ _) (conj Calls(transient_mid_hold root start Given Pre Hot)))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem lower_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k -> ~YbE s t k ->forall b0 i0,List.In(w2n b0) (tags active) ->YpW s t b0 i0 ->k+lean_rate*room t<=139+mid_for active+lean_rate*room s.
Proof.
intros At M Heap Run W NC b0 i0 Seen(pc0&Pc0&F0&_).
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
pose proof low_ranges as All.
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
pose proof(QuZ.YgI s pc0 pc b0 b Pc0 Pc F0 Byte)as Eq.
rewrite Eq in Seen.
pose proof(proj1(List.forallb_forall _ _)All(w2n b)Seen)as Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);lia.
Qed.
End Round.
End QeaP.
Module QeaQ.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ QyV QfM.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0 QHt.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QfM QpF.
Import Qka QsT QI3 Qfg QfM QtG QOK QPG Qxu QGD Q7J.
Import QHt QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb QdjN Qdkf QmN Q4q QWf Qxu Qden Qder.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev QdfD Qdf5 QdfE Qdf6 QdfF Qdhp.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Lemma extras_from {F} (s:state 64 F):List.Forall(Ya9 YR s)Yfe ->Yb0 YR s(Yh guestFn_destroy_storage)YiB ->List.Forall(Ya9 YR s)extras.
Proof.
intros G Site;unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _ Site);vm_compute;reflexivity|exact(List.Forall_inv_tail G)].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]].
Qed.
Lemma more_from {F} (s:state 64 F):List.Forall(Ya9 YR s)Yfe ->Yb0 YR s(Yh guestFn_destroy_storage)YiB ->List.Forall(Ya9 YR s)more_extras.
Proof. intros G Site;exact(more_given _ _(extras_from s G Site)). Qed.
Lemma hot_inside {F} root(start s:state 64 F):reached root start YR s ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers).
Proof. intros At E f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). Qed.
Section Premises.
Hypothesis Sm:YmA YR(Yh guestFn_destroy_storage)YiB.
Hypothesis Given:YjJ Yfe.
Lemma op_code f:List.In f op_names ->exists c,List.In c YDg/\fst c=f.
Proof.
intro I;unfold op_names in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)|exists(strlit "op_selfbalance",71)|exists(strlit "op_selfdestruct",255)];(split;[unfold YDg;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma set_op_code f:List.In f set_ops ->exists c,List.In c Q4b.YGQ/\fst c=f.
Proof.
intro I;unfold set_ops in I;cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists(strlit "op_call",241)|exists(strlit "op_callcode",242)|exists(strlit "op_delegatecall",244)|exists(strlit "op_staticcall",250)];(split;[unfold Q4b.YGQ;cbn[List.In];tauto|reflexivity]).
Qed.
Theorem calls_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s)open_rows).
Proof.
apply(YPL 3).
refine(Ybn _ _ _(Yae _ _ Qdhi.scan_in_rounds(Yae _ _(Yae _ _(Yae _ _(Yae _ _ rounds_slab rounds_read)Q4b.YlL7) (Yae _ _ rounds_read_sets(Yae _ _(Yae _ _ QdfL.rounds_destruct_sets QdfL.rounds_no_code) (Yae _ _ QdfK.rounds_call_codes QdfK.rounds_read_codes)))) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)) )).
intros input ctxt s0 k(Scan& (((Rd&Rr) &Rs) & (Rt& (Rx&Rn) &Rc&Re)) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(Slab:forall f,List.In f op_names ->forall z,reached YR s(Qch.bodyof f)z ->Qdeu.slab_reads(Qch.bodyof f)z)by(intros f I z Rz;destruct(op_code f I)as(c&Ic& <-);exact(Rd Late s At c Ic z Rz)).
assert(Sets:forall f,List.In f set_ops ->forall z,reached YR s(Qch.bodyof f)z ->Q4b.YjK(Qch.bodyof f)z)by(intros f I z Rz;destruct(set_op_code f I)as(c&Ic& <-);exact(Rs Late s At c Ic z Rz)).
rewrite open_rows_split;apply List.Forall_app;split.
- refine(read_set_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_inv(Scan s t At Run))_);intros f I z Rz.
change(List.In f(List.app reader_names(List.app set_ops[strlit "op_selfdestruct"])))in I;apply List.in_app_iff in I as[I|I];[|apply List.in_app_iff in I as[I|[<-|[]]]].
+apply List.in_map_iff in I as(c& <- &Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(Re Late s At c Ic z Rz))).
+refine(conj(Slab f _ z Rz)(conj(Sets f I z Rz)_));[|destruct(set_op_code f I)as(c&Ic& <-);exact(Rc Late s At c Ic z Rz)].
cbn[set_ops List.map List.In]in I;unfold op_names;cbn[List.map List.In];tauto.
+refine(conj(Slab _ _ z Rz)(conj(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z Rz)_));[unfold op_names;cbn[List.map List.In];tauto|].
intros e Ce;destruct(Rn s At z Rz e Ce).
- exact(rest_rows_alive _ _(slab_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Slab Sets)).
Qed.
End Premises.
Import Q4b QdfK Qdiu.
Theorem call_tests_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s)call_test_rows).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _ Qdhi.scan_in_rounds(Yae _ _(Yae _ _ rounds_slab(Yae _ _ YlL7(Yae _ _ rounds_call_codes YlRV))) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)))).
intros input ctxt s0 k(Scan& (Rs&Rx&Rn&Rt) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(call_test_rows_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Scan s t At Run))_).
intros f I z Rz.
assert(Code:exists k0,List.In(f,k0)YGQ)by(cbn in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn;eauto 6).
destruct Code as(k0&Ic).
exact(conj(Rs Late s At(f,k0) (YlL5 _ Ic)z Rz)(conj(Rx Late s At(f,k0)Ic z Rz)(conj(Rn Late s At(f,k0)Ic z Rz)(Rt Late s At(f,k0)Ic z Rz)))).
Qed.
Section TestPremises.
Hypothesis Sm:YmA YR(Yh guestFn_destroy_storage)YiB.
Hypothesis Given:YjJ Yfe.
Theorem low_quick_given:covered_starts(fun _ _ s0 k=>QdgD.focused_split QG.entry_call(set_clock k s0)lean_rate low_quick_price).
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _(Qdke.destruct_in_rounds Sm Given) (Yae _ _(calls_in_rounds Sm Given) (call_tests_in_rounds Sm Given)))))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Kill&Calls&Test)s t j b i At M Heap Run W NC Seen Op.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(low_opcodes YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run) (List.Forall_cons _(List.Forall_inv(Kill s t At Run)) (Calls s t At Run))))s t j(reached_root _ _)M Heap Run W NC b i Seen Op).
Qed.
End TestPremises.
Print low_quick_price.
End QeaQ.
Module QeaR.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import QkB Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL.
Import QI3 Qfg QOK Qxu Q7C.
Import Q7u QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Qdkf QmN Qxu Qden.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdf5 QdfF.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Lemma dry_rounds root(s:state 64 HostMemory):Qden.pairs_funded root s ->~QdkZ.checked root s ->QdjV.pairs_dry root s.
Proof. intros[B V]ND;split;[exact B|];intros e Re Me u Path;exact(ND(ex_intro _ e(ex_intro _ u(conj Re(conj(V e Re Me)Path))))). Qed.
End QeaR.
Module QeaS.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 Qki Qdu QcL QpF.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu QdgE QnM Qch Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb QdfS QmN QWf.
Import QdfU.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeu Qdeq QdgZ Qdhc QdfU.
Import panSem.
  Local Opaque evaluate Yi guestAst source_work.
Import QdfF QdfD Qdhk Qdkd.
Import QeaO.
  Theorem drop_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s) [drop_row]).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _(Qdka.destroy_in_rounds lean_rate ltac:(vm_compute;discriminate)) (Yae _ _(Yae _ _ rounds_destruct_table(Yae _ _ Qdkl.rounds_destruct_check(Yae _ _ rounds_slab(Yae _ _ QdfL.rounds_destruct_sets QdfL.rounds_no_code)))) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)))).
intros input ctxt s0 k(Des& (Rd&Rk&Rs&Rx&Rn) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(drop_alive YR s(conj Gm(conj(pre_entry _ _ _(Qden.few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (List.Forall_inv(Des s t At Run))_).
intros z Rz.
assert(Eb:Qch.bodyof(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
pose proof(Rs Late s At(strlit "op_selfdestruct",255)ltac:(unfold YDg;cbn[List.In];tauto)z)as Sl.
pose proof(Rx Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z)as Se.
pose proof(Rn s At z)as Co.
pose proof(Rk Late s At(strlit "op_selfdestruct",255) (or_introl eq_refl)z)as Sk.
cbn[fst]in Sl,Se,Sk;rewrite Eb in Sl,Se,Co,Sk.
refine(conj(Sl Rz)(conj(Se Rz)(conj _(conj(Rd Late s At z Rz) (Sk Rz))))).
intros e Ce;destruct(Co Rz e Ce).
Qed.
End QeaS.
Module QeaT.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO QFE Qa3 QkB Qki Qdu QcL QpF.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD Q7C.
Import Q7u QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb Qdkf QmN Qxu Qden.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdfD Qdf5 QdfF.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Import QeaQ QdkV.
Import QeaR QeaM.
Import Q4b QdfK Qdiu.
Theorem code_calls_in_rounds:QddO.first_heads_code ->YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) -> ~QdkZ.checked YR(QFE.more 3 s) ->List.Forall(Ybx lean_rate YR s)code_call_rows).
Proof.
intros First Sm Given;apply(YlSh 3 _ _ _(fun s=>~QdkZ.checked YR s)).
refine(Ybn _ _ _(Yae _ _(Yae _ _(Qdka.destroy_in_rounds lean_rate ltac:(vm_compute;discriminate))Qdhi.scan_in_rounds) (Yae _ _(Yae _ _ rounds_slab(Yae _ _ YlL7(Yae _ _ rounds_call_codes(Yae _ _(QdkQ.rounds_call_stores First)YlRV)))) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)))).
intros input ctxt s0 k((Des&Scan) & (Rs&Rx&Rn&Ro&Rt) & ((G&Pair) &Site&_) &E)Late s t At Run ND.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(code_call_rows_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))) (pre_entry _ _ _(QdjV.dry_precompile_paid _ _(G s At) (dry_rounds _ s(Pair s t At Run)ND))) (List.Forall_inv(Des s t At Run)) (List.Forall_inv(Scan s t At Run))_).
intros f I z Rz.
assert(Code:exists k0,List.In(f,k0)YGQ)by(cbn in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn;eauto 6).
destruct Code as(k0&Ic).
exact(conj(Rs Late s At(f,k0) (YlL5 _ Ic)z Rz)(conj(Rx Late s At(f,k0)Ic z Rz)(conj(Rn Late s At(f,k0)Ic z Rz)(conj(Ro Late s At(f,k0)Ic z Rz)(Rt Late s At(f,k0)Ic z Rz))))).
Qed.
End QeaT.
Module QeaU.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QpF.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb Qdkf QmN QWf Qxu Qden.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdf5 QdfE QdfF.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Import Qdlq Qdkh QeaN.
Section Premises.
Hypothesis First:QddO.first_heads_code.
Hypothesis Sm:YmA YR(Yh guestFn_destroy_storage)YiB.
Hypothesis Given:YjJ Yfe.
Theorem code_reads_in_rounds:covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s)code_read_rows).
Proof.
apply(YPL 3).
refine(Ybn _ _ _(Yae _ _ Qdhi.scan_in_rounds(Yae _ _(Yae _ _(Yae _ _ rounds_read(Yae _ _ rounds_read_tests(Qdls.YlUw First))) (Yae _ _ rounds_read_sets QdfK.rounds_read_codes)) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)) )).
intros input ctxt s0 k(Scan& ((Rr&Rw&Ro) & (Rt&Re)) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
refine(code_read_rows_alive YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (List.Forall_inv(Scan s t At Run))_);intros f I z Rz.
apply List.in_map_iff in I as(c& <- &Ic);exact(conj(Rr Late s At c Ic z Rz)(conj(Rt Late s At c Ic z Rz)(conj(Re Late s At c Ic z Rz)(conj(Rw Late s At c Ic z Rz)(Ro Late s At c Ic z Rz))))).
Qed.
End Premises.
End QeaU.
Module QeaV.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QpF Ql7.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Q2v QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QBs QAb Q2v QdfS QmN QWf.
Import QdfU QdgG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeu Qdeq QdgZ Qdhc.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QpF Ql7.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QBs QAb Q2v QdfS QmN QWf Qxu Qden.
Import QdfU QdgG.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Import QdkR Qdjh QdkS.
  Theorem trans_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s) [tstore_row;tload_row;self_row]).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ rounds_trans Qdjx.YlS8)QdfD.rounds_slab) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment))).
intros input ctxt s0 k(((Tr&Tl) &Sl) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
assert(W:walk_facts YR s)by exact(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))).
constructor;[exact(tstore_alive YR s W(fun z Rz=>Tr Late s At z Rz))|constructor;[exact(tload_alive YR s W(fun z Rz=>Tl Late s At z Rz))|constructor;[|constructor]]].
refine(self_alive YR s W _);intros z Rz.
refine(Sl Late s At(strlit "op_selfbalance",71)_ z Rz);cbn;tauto.
Qed.
End QeaV.
Module QeaW.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO QFE Qa3 QkB Qki Qdu QcL QpF.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD Q7C.
Import Q7u QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb Qdkf QmN Qxu Qden.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdf5 QdfF.
Local Opaque evaluate Yi guestAst evaluate_decls source_work walk awalk lwalk Yb8 low_opcodes.
  Import QeaQ QeaP.
Lemma focal_whole:139+mid_for Whole<=focal_price. Proof. vm_compute;discriminate. Qed.
Lemma focal_quiet:139+mid_for Quiet<=focal_price. Proof. vm_compute;discriminate. Qed.
Section TestPremises.
Hypothesis First:QddO.first_heads_code.
Hypothesis Sm:YmA YR(Yh guestFn_destroy_storage)YiB.
Hypothesis Given:YjJ Yfe.
Theorem lower_split_given:covered_starts(fun _ _ s0 k=>Qdln.focused_split QG.entry_call(set_clock k s0)lean_rate low_quick_price focal_price opening_price).
Proof.
refine(Ybn _ _ _(Yae _ _(low_quick_given Sm Given) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _(QeaS.drop_in_rounds Sm Given) (Yae _ _(calls_in_rounds Sm Given) (Yae _ _(QeaU.code_reads_in_rounds First Sm Given) (Yae _ _(QeaV.trans_in_rounds Sm Given) (QeaT.code_calls_in_rounds First Sm Given))))))))).
intros input ctxt s0 k(Old& (((G&Pair) &Site&_) &E&Kill&Calls&Read&Trans&Test))s t j b i At M Heap Run W NC Seen Op.
pose proof(more_from s(G s At) (Site s At))as Gm.
split.
- pose proof(Old _ _ _ b i At M Heap Run W NC Seen Op)as X.
exact X.
- intro NotPair.
pose proof(List.Forall_cons _(List.Forall_inv(Kill s t At Run)) (proj2(List.Forall_app _ _ _)(conj(Read s t At Run) (proj2(List.Forall_app _ _ _)(conj(Trans s t At Run) (Calls s t At Run))))))as Other.
destruct(classic(QdkZ.checked YR(QFE.more 3 s)))as[Checked|Dry].
+assert(OtherTag:List.In(w2n b)(tags Quiet)).
{ unfold tags;unfold Qdlm.focal_bytes in Seen.
assert(NoCall:~((w2n b=241 \/w2n b=242) \/ (w2n b=244 \/w2n b=250)))by(intro Ca;exact(NotPair(conj Ca Checked))).
cbn[List.In]in Seen|-*;lia. }
split;[|intro X;unfold tags in OtherTag;cbn[List.In]in OtherTag,X;lia].
refine(N.le_trans _ _ _(lower_opcodes Quiet YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)Other s t j(reached_root _ _)M Heap Run W NC b i OtherTag Op) (proj1(N.add_le_mono_r _ _ _)focal_quiet)).
+split.
*refine(N.le_trans _ _ _(lower_opcodes Whole YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run Dry)Other))s t j(reached_root _ _)M Heap Run W NC b i Seen Op) (proj1(N.add_le_mono_r _ _ _)focal_whole)).
*intro Cb;exact(lower_opcodes Opening YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (proj2(List.Forall_app _ _ _)(conj(Test s t At Run Dry)Other))s t j(reached_root _ _)M Heap Run W NC b i Cb Op).
Qed.
End TestPremises.
End QeaW.
Module QeaX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QmN.
Open Scope N_scope.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QAQ QaR QbY QY.
Import Qc6 QJ QY QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import QMm QtJ.
Import Qc6 QdW Qf5 QcL QDP QGX QJl Qn9 Qx8 Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA QyY Qht Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qh6 Qfg QcU QoW Qsd QzS QkH QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb QkB Qki Qaq Qdu Qc6 QcL QfM QJ1 QLh Ql7 Qsk Qtw.
Import Qsk Qtw Qn9 QtJ QI3 QNJ Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K QLS.
Import Qkr QmN QAb QLS.
Import Qxu Qden Qder Q2v QnM Qch Qnr QTw.
Import QLS.
Import QY Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI QkB Qgr QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import Qn9 QAb Q2v QdfS QmN Q4q.
Import Qdes Q4q QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 QdgN QdgR QWF Qdeq QdgZ Qdhc.
Import Qdeu SiteTracker QdMI QiX Qv0 QcK.
Import panSem.
Local Opaque evaluate Yi source_work.
  Fixpoint tally(p:prog 64):N:=match p with Dec _ _ _ q=>1+tally q|DecCall _ _ _ _ q=>1+tally q|Seq a b=>1+tally a+tally b|If _ a b=>1+tally a+tally b|While _ a=>1+tally a|_=>1 end.
Definition fork f(q:prog 64):bool:=negb(tally(bodyof f)=?tally q).
Section Spine.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Variable P R:list YbU.
Variable slab:YbU.
Local Abbreviation lw:=(lwalk C T X P R 200).
Fixpoint spine fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with|Dec x _ e q=>plus(Some(YF p)) (spine fuel(setr x(range l e)l)q) |Seq a b=>if YKI a then lw l p else plus(Some 1) (plus(lw l a) (if gone l a then Some 0 else spine fuel(behind a l)b)) |DecCall x sh f args q=>if fork f q then plus(Some(YF p)) (match Ybu(slab::R)f(List.map(range l)args)with Some n=>plus(Some n) (spine fuel(rdrop x l)q)|None=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(option_map fst(T f(List.map(range l)args))) (option_map(fun n=>n-C*gap_of f l args) (spine fuel(rdrop x l)q))else None end)else lw l p|_=>lw l p end end.
Section Sound.
Context {F:Type} (body:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->Yw6 body start f args out.
Hypothesis Xs:YCW body start X.
Hypothesis Ps:List.Forall(Ycq C body start)P.
Hypothesis Rs:List.Forall(Ybx C body start)R.
Hypothesis Site:forall key sh args q y b ls rt,lreach body start(DecCall key sh(fst slab)args q)y ->QJ.entry_call y(fst slab)args b ls rt ->Ybx C b(set_locals ls(dec_clock y))slab.
Lemma spot_row f es n vs b ls sh(s:state 64 F)l:Ybx C b(set_locals ls(dec_clock s))slab ->Ybu[slab]f(List.map(range l)es)=Some n ->mapped s ->has_heap s ->knows s l ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yi f vs=Some(b,(ls,sh)) ->YcR C(set_locals ls(dec_clock s))b n.
Proof.
intros A Q M H K V L.
exact(row_live C[slab]b(set_locals ls(dec_clock s)) (List.Forall_cons _ A(List.Forall_nil _))f es n vs b ls sh s l Q(reached_root _ _)M H K V L).
Qed.
Theorem spine_ok fuel:forall p l n(s:state 64 F),spine fuel l p=Some n ->lreach body start p s ->mapped s ->has_heap s ->knows s l ->YcR C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Lr M H K;[discriminate Q|cbn[spine]in Q].
pose proof(Yaa _ _ _ _ Lr)as Re.
assert(Lw:forall p0 l0 n0 s0,lw l0 p0=Some n0 ->reached body start p0 s0 ->mapped s0 ->has_heap s0 ->knows s0 l0 ->YcR C s0 p0 n0)by(intros p0 l0 n0 s0;exact(lwalk_ok C T X P R body start Ts Xs Ps Rs 200 p0 l0 n0 s0)).
destruct p as[|y sh e p|vk y e|y op es|d e|d e|d e|p1 p2|e p1 p2|e p| | |kind f args|y sh f args p|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];try exact(Lw _ _ _ _ Q Re M H K).
- apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YXI;intros v V Shp.
refine(IH _ _ _ _ Q(lrs _ _ _ _ _ _ Lr(l_dec _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- destruct(YKI p1)eqn:Cp;[exact(Lw _ _ _ _ Q Re M H K)|].
apply YgF in Q as(x0&y0& [= <-] &Q& ->);apply YgF in Q as(a&b&Qa&Qb& ->).
apply Ykc;[exact(Lw _ _ _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run p1 p2 s))M H K)|intros u E Hu].
destruct(gone l p1)eqn:Gn;[destruct(YkV2 p1 l s u Gn K E)|].
exact(IH _ _ _ _ Qb(lrs _ _ _ _ _ _ Lr(l_seqr p1 p2 s u E)) (YI _ _ _ _ E M)Hu(knows_behind p1 l s u K E)).
- destruct(fork f p)eqn:Fk;[|exact(Lw _ _ _ _ Q Re M H K)].
apply YgF in Q as(x0&y0& [= <-] &Q& ->).
assert(Cont:forall b,spine fuel(rdrop y l)p=Some b ->forall en,child_run(DecCall y sh f args p)s p en ->mapped en ->has_heap en ->(forall x,x<>y ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->YcR C en p b).
{ intros b Qb en Step Me He Oth;refine(IH _ _ _ _ Qb(lrs _ _ _ _ _ _ Lr _)Me He(other_locals l y s en K Oth)).
destruct(YdMW _ _ _ _ Step)as[Ch|(g&as0&ls&rt&Cl&En&_)];[exact Ch|exfalso].
assert(g=f)as ->by(destruct Cl;congruence).
pose proof(entry_code s f as0 p ls rt(proj1 M)En)as Eb.
unfold fork in Fk;rewrite<-Eb,N.eqb_refl in Fk;discriminate Fk. }
destruct(Ybu(slab::R)_ _)as[a0|]eqn:Rt.
+apply YgF in Q as(a&b& [= <-] &Qb& ->);apply Yxy;[exact M| |exact(Cont b Qb)].
intros b1 ls rt En;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
assert(Pick:Ybu[slab]f(List.map(range l)args)=Some a0 \/Ybu R f(List.map(range l)args)=Some a0).
{ clear -Rt;destruct slab as[g[pats k]];cbn[Ybu]in*;destruct(andb _ _);[left;exact Rt|right;exact Rt]. }
destruct Pick as[Ps0|Pr].
*assert(f=fst slab)as Ef.
{ clear -Ps0;destruct slab as[g[pats k]];cbn[Ybu fst]in*;destruct(YdD f g)as[->|];[reflexivity|discriminate Ps0]. }
refine(spot_row f args a0 vs b1 ls _ s l _ Ps0 M H K V L);subst f;exact(Site _ _ _ _ _ _ _ _ Lr En).
*exact(row_live C R body start Rs f args a0 vs b1 ls _ s l Pr(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s b1 ls rt En))M H K V L).
+destruct(floor_ok _)eqn:Fl;[|discriminate Q];apply YgF in Q as(a&b&Qa&Qb& ->).
destruct(T _ _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as<-.
destruct(spine fuel _ p)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as<-.
apply YEE;[exact M|exact H| |exact Fl| |exact(Cont c eq_refl)].
*intros b1 ls rt En r t k E Nt W;pose proof En as(vs&V&L&_);rewrite(proj1 M)in L.
exact(proj1(YGJ body start T Ts _ _ a1 ret _ vs b1 ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s b1 ls rt En))M K eq_refl V L E Nt W)).
*intros b1 ls rt v z En E Fr;unfold gap_of.
destruct(YdD f Qq0.alloc_name)as[->|_];[|lia].
destruct args as[|e0[|? ?]];try lia.
destruct(eval s e0)as[[[w]| |]|]eqn:Ev.
{ pose proof(range_sound s l K _ _ Ev)as Rg;unfold ranged,ValWord in Rg;apply flat_inside in Rg;exact(Qq0.alloc_less _ s e0 w b1 ls rt v z M H Ev(proj1 Rg)En E). }
all:exfalso;clear -En Ev M;destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP]in V;rewrite Ev in V;first[discriminate V|injection V as<-;rewrite(proj1 M)in L;unfold lookup_code in L;rewrite Qq0.alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh;subst;discriminate|discriminate L]].
Qed.
End Sound.
End Spine.
Local Abbreviation crb:=(Yh guestFn_op_create).
Definition slab_inner:YbU:=(gao,([top],slab_account_fee)).
Definition slab_row:YbU:=Eval vm_compute in(strlit "get_account",([top],sub_fee(strlit "get_account") [top] (with_rows[slab_inner]))).
Print slab_row.
Lemma slab_row_checked:sub_ok slab_row(with_rows[slab_inner])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Definition copy_plan:=List.skipn 4 tab_names++ (strlit "ws_get_account_optional",[top])::later_names++YOw.
Definition copy_mid T X P:=Qdfq.fold_live lean_rate T X P 200 copy_plan(Qdfr.setter_row::Qdet.decode_row::low_base T X P).
Definition copy_high T X P:=Qdfq.fold_live lean_rate T X P 200 YFc(copy_mid T X P).
Section Alive.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:QfM.Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Lemma copy_mid_hold:List.Forall(Ybx lean_rate root start) (copy_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold copy_mid;apply Qdfq.fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|constructor;[apply Qdfr.YlPN|];constructor;[apply Qdet.decode_alive|exact(low_base_hold root start Given Pre Hot more_extras Given)]]. Qed.
Lemma copy_high_hold:List.Forall(Ybx lean_rate root start) (copy_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold copy_high;apply Qdfq.fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact copy_mid_hold]. Qed.
End Alive.
Definition create_walk:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in spine lean_rate T X P(copy_high T X P)slab_row 60[]crb.
Definition create_fee:=Eval vm_compute in match create_walk with Some n=>n|None=>0 end.
Print create_fee.
Lemma create_checked:Yei create_walk create_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition create_row:YbU:=(strlit "op_create",([],create_fee)).
Theorem create_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start -> (forall z,reached root start crb z ->forall key sh args q y b ls rt,lreach crb z(DecCall key sh(strlit "get_account")args q)y ->QJ.entry_call y(strlit "get_account")args b ls rt ->slab_reads b(set_locals ls(dec_clock y))) ->Ybx lean_rate root start create_row.
Proof.
intros W Rd ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd create_row]in*.
assert(D0:exists p sh0,FLOOKUP Yi(strlit "op_create")=Some(p,(crb,sh0)))by(do 2 eexists;vm_compute;reflexivity).
destruct D0 as(p0&s0&D0);rewrite D0 in D;injection D as<- <- <-.
pose proof(walk_facts_at root start crb s W At)as Wg;pose proof Wg as(Given&Pre&Hot).
pose proof(op_rows_hold crb s more_extras Given)as Ts.
refine(spine_ok lean_rate(op_rows more_extras)op_loops _ _ slab_row crb s Ts(op_loops_hold _ _) (few_paid_hold crb s Given Pre Hot) (copy_high_hold crb s Given Pre Hot)_ 60 crb[]create_fee s(YeG _ _ create_checked) (lr0 _ _)M H(knows_none _ s)).
intros key sh0 args q y b ls rt L En;change(fst slab_row)with(strlit "get_account")in L,En.
assert(Here:YN(DecCall key sh0(strlit "get_account")args q)(strlit "get_account")args)by(split;reflexivity).
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here En)as Rb.
pose proof(walk_facts_at crb s b _ Wg Rb)as Wb;pose proof(Rd s At key sh0 args q y b ls rt L En)as Rs.
assert(D1:exists p sh1,FLOOKUP Yi(strlit "get_account")=Some(p,(Yh guestFn_get_account,sh1)))by(do 2 eexists;vm_compute;reflexivity).
destruct D1 as(p1&s1&D1).
refine(sub_row b _ slab_row _ p1 _ s1 Wb D1 slab_row_checked _);intros m Am.
destruct(walk_facts_at b _ _ m Wb Am)as(G1&P1&H1).
constructor;[|constructor].
exact(slab_account_row _ m G1 P1 H1(fun e Ae=>Rs e(reached_trans _ _ _ _ _ _ Am Ae))).
Qed.
End QeaX.
Module QeaY.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 Qki Qdu QcL QpF.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN.
Import Q7D.
Import Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QBs QAb QdfS QmN QWf.
Import QdfU.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeu Qdeq QdgZ Qdhc QdfU.
Import Qdkc QeaX.
Import panSem.
  Local Opaque evaluate Yi guestAst source_work.
Theorem create_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s) [create_row]).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _ rounds_create(Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment))).
intros input ctxt s0 k(Rd& ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(create_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_).
intros z Rz key sh args q y b ls rt L En;exact(Rd Late s At z Rz key sh args q y b ls rt L En).
Qed.
End QeaY.
Module QeaZ.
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
Import Qg1 QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qxu Qder Q2v QnM Qnr QTw.
Import QbY QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import Q2v QdfS Q4q.
Import QdgF Qdes Q4q QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr Qww QJ Qfc Qf5 QdgN Qdeu QdgR QdgO QdgK QdgS QWO QdgL QWF QdgW QdgY Qdeq QdgZ Qdhc.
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
Import Qg1 QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QbY QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import Q2v QdfS Q4q Qxu Qder.
Import QdgG.
Import QdgK QdgS Qdhd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjo Qdjb Qdjp Qdjk QdUn Qdjc Qdjd QdgL QdgN QWF Qdhg QWO Qkr.
Import Qdjq QdjM.
  Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation top:=(0,18446744073709551615).
Local Abbreviation hgetb:=(Yh guestFn_htab_get).
Definition get_row:YbU:=(strlit "htab_get",([top;top],get_60)).
Definition get_site(q:prog 64):bool:=match q with DecCall _ _ f _ _=>YeA f(strlit "htab_get")|_=>false end.
Definition jset_look_row:YbU:=Eval vm_compute in(strlit "jset",([top;top;top],sub_fee(strlit "jset") [top;top;top] (with_rows[get_row;Qdhj.copy_row;set_only_row]))).
Definition put_walk:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in test_spine lean_rate T X P(with_rows[account_slab_row;jset_look_row] (low_high T X P))get_row get_site 60[]putb.
Definition put_fee:N:=Eval vm_compute in match put_walk with Some n=>n|None=>0 end.
Definition put_look_row:YbU:=(strlit "set_storage",([top;top;top],put_fee)).
Definition both_store_row:YbU:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[test_row;key_row;look_original_row;put_look_row;look_get_row]))).
Print jset_row. Print jset_look_row. Print jset_put_row. Print put_fee. Print look_store_row. Print both_store_row.
Lemma jset_look_checked:sub_ok jset_look_row(with_rows[get_row;Qdhj.copy_row;set_only_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma put_walk_ok:Yei put_walk put_fee=true. Proof. vm_cast_no_check(eq_refl true). Qed.
End QeaZ.
Module Qeaa.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QBo QgA Qac Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qaq Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN.
Import QdgF Qdes QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 QdgN Qdew Qdeu QdgR QdgO QdgK QdgS QWO QdgL QWF QdgW QdgY Qdeq QdgZ Qdhc.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QBo QgA Qac Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qaq Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN Qxu Qder.
Import QdgG.
Import QdgK QdgS Qdhd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjo Qdjb Qdjp Qdjk QdUn Qdjc Qdjd QdgL QdgN QWF Qdhg QWO Qkr Qdjl Qdjn Qdjq Qdjf Qdlu Qdm0 Qdm2 QeaZ QdjM.
  Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation hgetb:=(Yh guestFn_htab_get).
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2 test_spine.
Lemma get_row_holds {F}(root:prog 64)(start:state 64 F):(forall u,reached root start hgetb u ->set_ok u) ->Ybx lean_rate root start get_row.
Proof.
intros Ok ps body sh D s vs At M H Lo Sh _;cbn[fst snd get_row]in*.
assert(Ds:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",panLang.One);(strlit "key",panLang.One)],(hgetb,Comb[panLang.One;panLang.One])))by(vm_compute;reflexivity).
rewrite Ds in D;injection D as<- <- _.
destruct(Ok s At)as(hp&r&Rd);exact(YW0 lean_rate s hp r Rd H).
Qed.
Theorem put_look_holds {F}(root:prog 64)(z:state 64 F):walk_facts root z ->YlQD root z ->slab_put root z ->ready_put_jsets root z ->YlVF root z ->Ybx lean_rate root z put_look_row.
Proof.
intros W Put Rs Rj Pl ps body sh D e vs Ae M H Lo Sh Rg;cbn[fst snd put_look_row]in*.
assert(D5:exists p sh,FLOOKUP Yi(strlit "set_storage")=Some(p,(putb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D6:exists p sh,FLOOKUP Yi(strlit "jset")=Some(p,(jsetb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D5 as(p5&s5&D5),D6 as(p6&s6&D6);rewrite D5 in D;injection D as<- <- <-.
pose proof(walk_facts_at _ _ _ _ W Ae)as We;pose proof We as(G5&P5&H5);destruct(Pl e Ae)as(Js&Lk).
pose proof(YeG _ _ put_walk_ok)as Q;unfold put_walk in Q;cbv zeta in Q.
refine(YlRZ lean_rate(op_rows more_extras)op_loops _ _ get_row get_site putb e(op_rows_hold putb e more_extras G5) (op_loops_hold _ _) (few_paid_hold putb e G5 P5 H5)_ _ 60 putb[]put_fee e Q(lr0 _ _)M H(knows_none _ e)).
- unfold with_rows;apply List.Forall_app;split;[|exact(low_high_hold putb e G5 P5 H5)].
constructor;[exact(slab_account_row putb e G5 P5 H5(both_reads _ _(Put e Ae) (Rs e Ae)))|constructor;[|constructor]].
refine(sub_row putb e jset_look_row _ p6 jsetb s6 We D6 jset_look_checked _);intros j Aj.
constructor;[exact(get_row_holds jsetb j(fun u Au=>Js j u Aj Au))|constructor;[exact(List.Forall_inv(Qdhj.memory_rows_hold jsetb j))|constructor;[exact(set_row_holds jsetb j(fun u Au=>Rj e Ae j u Aj Au))|constructor]]].
- intros x sh0 g args q y b ls rt Mi L En.
unfold get_site in Mi;destruct(YdD g(strlit "htab_get"))as[->|];[|discriminate Mi].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as My.
assert(Here:YN(DecCall x sh0(strlit "htab_get")args q)(strlit "htab_get")args)by(split;reflexivity).
pose proof(Lk _ y args b ls rt L Here En)as Ok.
assert(Dg:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(hgetb,sh)))by(do 2 eexists;vm_compute;reflexivity);destruct Dg as(pg&sg&Dg).
pose proof(Qhq.lookup_body y _ _ _ _ _ _ _ _(proj1 My)En Dg)as ->.
apply get_row_holds;intros u Au;destruct hget_scopes as((K1&K2) &_).
rewrite(Yp7 hgetb(set_locals ls(dec_clock y))u K2 K1(proj1 My)Au);exact Ok.
Qed.
End Qeaa.
Module Qeab.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Q2v QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 Qdeu Qdeq QdgZ Qdhc.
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
Import Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN Qxu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
End Qeab.
Module Qeac.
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
Import Qg1 Qap QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qap Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY Qap QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI Qap.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QAb.
Import Qxu Qder Q2v QnM Qnr QTw.
Import Qap QbY QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS Q4q.
Import QdgF Qdes Q4q QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QAb Qww QJ Qfc Qf5 QdgN Qdeu QdgR QdgO QdgK QdgS QWO QdgL QWF QdgW QdgY Qdeq QdgZ Qdhc.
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
Import Qg1 Qap QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qki Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qap Qa6 QuP QbY Qab.
Import QMm QtJ.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY Qap QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QAD QdP QG5 QAZ QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI Qap.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import Qap QbY QT QaR QfC QJ QdW Qii QnI Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Qdep.
Import QAb Q2v QdfS Q4q Qxu Qder.
Import QdgG.
Import QdgK QdgS Qdhd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjo Qdjb Qdjp Qdjk QdUn Qdjc Qdjd QdgL QdgN QWF Qdhg QWO Qkr.
Import Qdjq QdjM.
Import Qdjq QeaZ QdjM.
  Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation top:=(0,18446744073709551615).
Definition both_walk:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in test_spine lean_rate T X P(low_high T X P)get_row get_site 60[]storb.
Definition both_fee:N:=Eval vm_compute in match both_walk with Some n=>n|None=>0 end.
Definition get_rest:prog 64:=match get_tail with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example tail_shape:exists sh a rest,get_tail=DecCall(strlit "v")sh(strlit "stor_lookup")(a::rest)get_rest/\a=panLang.Load panLang.One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]).
Proof. do 3 eexists;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Definition rest_walk:option N:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in lwalk lean_rate T X P(with_rows[stor_row;rec_row;world_row] (low_high T X P))200[]get_rest.
Definition rest_fee:N:=Eval vm_compute in match rest_walk with Some n=>n|None=>0 end.
Definition twin_tail:N:=Eval vm_compute in YF get_tail+(both_fee+rest_fee).
Definition twin_get_fee:N:=Eval vm_compute in YF getb+(key_fee+(1+(mark_fee+twin_tail))).
Definition twin_get_row:YbU:=(strlit "get_storage",([top;top],twin_get_fee)).
Definition twin_store_row:YbU:=Eval vm_compute in(strlit "op_sstore",([],sub_fee(strlit "op_sstore") [] (with_rows[test_row;key_row;look_original_row;put_look_row;twin_get_row]))).
Definition push_row:YbU:=Eval vm_compute in(strlit "stack_push",([top],sub_fee(strlit "stack_push") [top] (with_rows[Qdhj.copy_row]))).
Definition push_load_row:YbU:=Eval vm_compute in(strlit "op_sload",([],sub_fee(strlit "op_sload") [] (with_rows[test_row;key_row;look_get_row;push_row]))).
Print both_fee. Print rest_fee. Print twin_get_fee. Print twin_store_row. Print push_row. Print push_load_row.
Lemma both_walk_ok:Yei both_walk both_fee=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma rest_walk_ok:opt_is rest_walk rest_fee=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma twin_store_checked:sub_ok twin_store_row(with_rows[test_row;key_row;look_original_row;put_look_row;twin_get_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma push_checked:sub_ok push_row(with_rows[Qdhj.copy_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma push_load_checked:sub_ok push_load_row(with_rows[test_row;key_row;look_get_row;push_row])=true. Proof. vm_cast_no_check(eq_refl true). Qed.
End Qeac.
Module Qead.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QAZ QBo QgA Qac Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qaq Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qder Q2v QnM Qnr QTw.
Import Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr QQ Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN.
Import QdgF Qdes QdgG QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 QdgN Qdeu QdgR QdgO QdgK QdgS QWO QdgL QWF QdgW QdgY Qdeq QdgZ Qdhc.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QQ QdP QG5 QAZ QBo QgA Qac Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI Qap QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 QkB Qki Qaq Qdu QcL Ql7.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB Qgr QQ Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QAb Q2v QdfS QmN Qxu Qder.
Import QdgG.
Import QdgK QdgS Qdhd.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdjo Qdjb Qdjp Qdjk QdUn Qdjc Qdjd QdgL QdgN QWF Qdhg QWO Qkr Qdjl Qdjn Qdjq Qdjf.
Import Qdlu Qdm0 Qdm2 QeaZ Qeaa Qdm7 Qdm9 Qeac QdjM.
  Local Abbreviation storb:=(Yh guestFn_stor_lookup).
Local Abbreviation hasb:=(Yh guestFn_htab_has).
Local Abbreviation isb:=(Yh guestFn_is_warm_storage_key).
Local Abbreviation getb:=(Yh guestFn_get_storage).
Local Abbreviation origb:=(Yh guestFn_get_storage_original).
Local Abbreviation recb:=(Yh guestFn_record_pre_state_read).
Local Abbreviation storeb:=(Yh guestFn_op_sstore).
Local Abbreviation loadb:=(Yh guestFn_op_sload).
Local Abbreviation wskb:=(Yh guestFn_warm_storage_key).
Local Abbreviation setb:=(Yh guestFn_htab_set).
Local Abbreviation jsetb:=(Yh guestFn_jset).
Local Abbreviation putb:=(Yh guestFn_set_storage).
Local Abbreviation hgetb:=(Yh guestFn_htab_get).
Local Abbreviation row_load:=(fun g c=>panLang.Load panLang.One(Op asm.Add[Var Global g;panLang.Const(n2w c)]):exp 64).
Lemma twin_get_sum:YF getb+(key_fee+((1+(mark_fee+twin_tail))-lean_rate*0))<=twin_get_fee.
Proof. vm_compute;discriminate. Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2 test_spine.
Lemma both_alive {F}(e:state 64 F):walk_facts storb e ->mapped e ->has_heap e ->YlVH e ->YcR lean_rate e storb both_fee.
Proof.
intros(Given&Pre&Hot)M H Inn.
pose proof(YeG _ _ both_walk_ok)as Q;unfold both_walk in Q;cbv zeta in Q.
refine(YlRZ lean_rate(op_rows more_extras)op_loops _ _ get_row get_site storb e(op_rows_hold storb e more_extras Given) (op_loops_hold _ _) (few_paid_hold storb e Given Pre Hot) (low_high_hold storb e Given Pre Hot)_ 60 storb[]both_fee e Q(lr0 _ _)M H(knows_none _ e)).
intros x sh0 g args q y b ls rt Mi L En.
unfold get_site in Mi;destruct(YdD g(strlit "htab_get"))as[->|];[|discriminate Mi].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as My.
assert(Here:YN(DecCall x sh0(strlit "htab_get")args q)(strlit "htab_get")args)by(split;reflexivity).
pose proof(Inn _ y args b ls rt L Here En)as Ok.
assert(Dg:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(hgetb,sh)))by(do 2 eexists;vm_compute;reflexivity);destruct Dg as(pg&sg&Dg).
pose proof(Qhq.lookup_body y _ _ _ _ _ _ _ _(proj1 My)En Dg)as ->.
apply get_row_holds;intros u Au;destruct hget_scopes as((K1&K2) &_).
rewrite(Yp7 hgetb(set_locals ls(dec_clock y))u K2 K1(proj1 My)Au);exact Ok.
Qed.
Lemma push_holds {F}(root:prog 64)(z:state 64 F):walk_facts root z ->Ybx lean_rate root z push_row.
Proof.
intros W.
assert(D:exists p b sh,FLOOKUP Yi(strlit "stack_push")=Some(p,(b,sh)))by(do 3 eexists;vm_compute;reflexivity);destruct D as(p&b&sh&D).
refine(sub_row root z push_row _ p b sh W D push_checked _);intros e Ae.
constructor;[exact(List.Forall_inv(Qdhj.memory_rows_hold b e))|constructor].
Qed.
Theorem twin_get_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start -> (forall e,reached root start getb e ->YlQK e) ->(forall e,reached root start getb e ->ready_worlds getb e) ->(forall e,reached root start getb e ->first_ok e) -> (forall e u,reached root start getb e ->reached getb e storb u ->YlRt u) ->Ybx lean_rate root start twin_get_row.
Proof.
intros W Rd Wo Fi Ou ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd twin_get_row]in*.
assert(D0:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as<- <- <-.
destruct(Rd s At)as(Mark&Rec).
pose proof(walk_facts_at root start getb s W At)as Wg;pose proof Wg as(Given&Pre&Hot).
pose proof(op_rows_hold getb s more_extras Given)as Ts.
refine(YjG _ _ _ _ _ _ twin_get_sum).
assert(Kn:knows s[(strlit "addr",top);(strlit "key",top)]).
{ intros x a u Q _;cbn[rassoc]in Q;repeat(destruct(YeA _ _)in Q;[injection Q as<-;apply top_ranged|]);discriminate Q. }
assert(Rl:reached getb s(DecCall(strlit "k")One(strlit "sk_make")two_vars(Seq(panLang.Call(Some(None,None))(strlit "htab_set")mark_args)get_tail))s)by(rewrite<-get_layout;apply reached_root).
rewrite get_layout.
pose proof(opt_is_some _ _ key_fee_ok)as Kf;unfold key_walk in Kf.
destruct(op_rows more_extras(strlit "sk_make") [top;top])as[[a1 ret]|]eqn:Tq;[|discriminate Kf];cbn[option_map fst]in Kf;injection Kf as Ka.
apply(YEE lean_rate 0);[exact M|exact H| |exact key_flat|intros;lia|].
- intros b1 ls1 rt1 En r t k E Nt Wk;pose proof En as(vs1&V&L&_);rewrite(proj1 M)in L.
rewrite<-Ka.
assert(Tq2:op_rows more_extras(strlit "sk_make") (List.map(range[(strlit "addr",top);(strlit "key",top)])two_vars)=Some(a1,ret)).
{ rewrite<-Tq;f_equal;vm_compute;reflexivity. }
exact(proj1(YGJ getb s(op_rows more_extras)Ts(strlit "sk_make")two_vars a1 ret _ vs1 b1 ls1 rt1 s[(strlit "addr",top);(strlit "key",top)]r t k Tq2(reached_child _ _ _ _ _ _ Rl(bound_run _ _ _ _ _ s b1 ls1 rt1 En))M Kn eq_refl V L E Nt Wk)).
- intros en Step Me He _.
pose proof(reached_child _ _ _ _ _ _ Rl Step)as Re.
destruct(bound_exit _ _ _ _ _ _ _ Step ltac:(intros b0 ls0 rt0 En0;rewrite(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En0 YB3);discriminate))as(b1&ls1&rt1&v1&z1&En1&Run1&Eqn).
assert(Mk:forall b ls rt,QJ.entry_call en(strlit "htab_set")mark_args b ls rt ->set_ok(set_locals ls(dec_clock en)))by(rewrite Eqn;exact(Mark z1 _ _ b1 ls1 rt1 v1 En1 Run1 eq_refl)).
apply Ykc;[exact(mark_alive en Me He Mk)|intros u Eu Hu].
pose proof(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ en u Eu))as Ru.
pose proof(YI _ _ _ _ Eu Me)as Mu.
assert(Fst:forall rest b ls rt,QJ.entry_call u(strlit "stor_lookup")(row_load(strlit "ts")32::rest)b ls rt ->b=storb/\YlVH(set_locals ls(dec_clock u))).
{ intros rest b2 ls2 rt2 En2;rewrite Eqn in Eu;exact(Fi s At z1 u _ b1 ls1 rt1 v1 En1 Run1 Eu rest b2 ls2 rt2 En2). }
destruct tail_shape as(sh&a&rest&Sht&Ea);subst a.
assert(St:twin_tail=YF get_tail+(both_fee+rest_fee))by(vm_compute;reflexivity).
rewrite St;rewrite Sht in Ru|- *;apply(Yxy lean_rate);[exact Mu| |].
{ intros b2 ls2 rt2 En2;destruct(Fst rest b2 ls2 rt2 En2)as(-> &Inn).
refine(both_alive(set_locals ls2(dec_clock u)) (walk_facts_at getb s storb _ Wg(reached_child _ _ _ _ _ _ Ru(bound_run _ _ _ _ _ u storb ls2 rt2 En2)))Mu Hu Inn). }
intros w Stw Mw Hw _.
pose proof(opt_is_some _ _ rest_walk_ok)as Tf;unfold rest_walk in Tf.
refine(lwalk_ok lean_rate _ _ _ _ getb s Ts(op_loops_hold _ _) (few_paid_hold getb s Given Pre Hot)_ 200 get_rest[]rest_fee w Tf(reached_child _ _ _ _ _ _ Ru Stw)Mw Hw(knows_none _ w)).
unfold with_rows;apply List.Forall_app;split;[|exact(low_high_hold getb s Given Pre Hot)].
constructor;[exact(YlV0 getb s Wg(fun u=>Ou s u At))|constructor;[|constructor;[exact(world_alive getb s Wg(Wo s At))|constructor]]].
assert(D3:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D3 as(p3&s3&D3).
refine(sub_row getb s rec_row _ p3 recb s3 Wg D3 rec_checked _);intros m Am.
constructor;[|constructor];exact(set_row_holds recb m(fun w Aw=>Rec m w Am Aw)).
Qed.
Theorem twin_store_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start -> (forall z,reached root start storeb z ->YlQ1 storeb z) ->(forall z,reached root start storeb z ->YlQD storeb z) -> (forall z,reached root start storeb z ->slab_put storeb z) ->(forall z,reached root start storeb z ->YlQQ storeb z) -> (forall z,reached root start storeb z ->ready_put_jsets storeb z) ->(forall z,reached root start storeb z ->ready_worlds_below storeb z) ->(forall z,reached root start storeb z ->YlVF storeb z) ->(forall z,reached root start storeb z ->YlVL storeb z) -> (forall z,reached root start storeb z ->look_ready storeb z) ->Ybx lean_rate root start twin_store_row.
Proof.
intros W Rd Rp Rs Rg Rj Wo Pl Fi Lk.
assert(D1:exists p sh,FLOOKUP Yi(strlit "op_sstore")=Some(p,(storeb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D2:exists p sh,FLOOKUP Yi(strlit "warm_storage_key")=Some(p,(wskb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D3:exists p sh,FLOOKUP Yi(strlit "record_pre_state_read")=Some(p,(recb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D4:exists p sh,FLOOKUP Yi(strlit "get_storage_original")=Some(p,(origb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D1 as(p1&s1&D1),D2 as(p2&s2&D2),D3 as(p3&s3&D3),D4 as(p4&s4&D4).
refine(sub_row root start twin_store_row _ p1 storeb s1 W D1 twin_store_checked _);intros z Az.
pose proof(walk_facts_at _ _ _ _ W Az)as Wz;destruct(Rd z Az)as(Key&Orig);pose proof(Rp z Az)as Put;destruct(Lk z Az)as(Te&Ta&Se).
constructor;[exact(YlV2 storeb z Wz Te)|];constructor;[|constructor;[|constructor;[|constructor;[|constructor]]]].
- refine(sub_row storeb z key_row _ p2 wskb s2 Wz D2 key_checked _);intros e Ae.
constructor;[|constructor];exact(set_row_holds wskb e(fun u Au=>Key e u Ae Au)).
- exact(YlV3 storeb z Wz Ta(proj2(Wo z Az))Orig).
- exact(put_look_holds storeb z Wz Put(Rs z Az) (Rj z Az) (Pl z Az)).
- exact(twin_get_alive storeb z Wz(Rg z Az) (proj1(Wo z Az)) (Fi z Az) (fun e u Ae=>get_outer e u(Se e Ae))).
Qed.
Theorem push_load_alive {F}(root:prog 64)(start:state 64 F):walk_facts root start -> (forall z,reached root start loadb z ->YlR3 loadb z/\(forall e,reached loadb z getb e ->ready_worlds getb e)) -> (forall z,reached root start loadb z ->look_ready loadb z) ->Ybx lean_rate root start push_load_row.
Proof.
intros W Rd Lk.
assert(D1:exists p sh,FLOOKUP Yi(strlit "op_sload")=Some(p,(loadb,sh)))by(do 2 eexists;vm_compute;reflexivity).
assert(D2:exists p sh,FLOOKUP Yi(strlit "warm_storage_key")=Some(p,(wskb,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D1 as(p1&s1&D1),D2 as(p2&s2&D2).
refine(sub_row root start push_load_row _ p1 loadb s1 W D1 push_load_checked _);intros z Az.
pose proof(walk_facts_at _ _ _ _ W Az)as Wz;destruct(Rd z Az)as((Key&Get) &Wo);destruct(Lk z Az)as(Te&_&Se).
constructor;[exact(YlV2 loadb z Wz Te)|constructor;[|constructor;[exact(YlV4 loadb z Wz Get Wo Se)|constructor;[exact(push_holds loadb z Wz)|constructor]]]].
refine(sub_row loadb z key_row _ p2 wskb s2 Wz D2 key_checked _);intros e Ae.
constructor;[|constructor];exact(set_row_holds wskb e(fun u Au=>Key e u Ae Au)).
Qed.
End Qead.
Module Qeae.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QpF Ql7.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Q2v QnM Qnr QTw.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QBs QAb Q2v QdfS QmN QWf.
Import QdfU QdgJ QWF.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qkr QmN QAb Qww QJ Qfc Qf5 QdgN Qdeu QdgR QWF QdgY Qdeq QdgZ Qdhc.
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
Import QG Qg1 QaA QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qyh QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import QsT QMY.
Import QBs QdW Qf5 QcL QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI QaA.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 QkB Qki Qdu QcL QpF Ql7.
Import QsT QI3 Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qln QkB QcN QcO Qgr Qki QcL Qwz QiX Qf5 Qfc.
Import FrameIterationWork Qab.
Import Ql7 Qdep.
Import QBs QAb Q2v QdfS QmN QWf Qxu Qden.
Import QdfU.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdgN QWF Qdhg Qdjn Qdjp Qdjg.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Import Qdm2.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Import Qdm2 Qdm9 Qeac Qead.
  Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid Yo2.
Theorem twin_store_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s) [twin_store_row]).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _(Yae _ _ rounds_store_look(Yae _ _ rounds_worlds(Yae _ _ YlVG YlVO))) (Yae _ _(Yae _ _(Yae _ _ YlQ5 YlQE) (Yae _ _ rounds_put_slab(Yae _ _ YlQT rounds_jsets))) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)))).
intros input ctxt s0 k((Lk&Wo&Pl&Fi) & ((Rd&Rp) &Rs&Rg&Rj) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(twin_store_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_ _ _ _ _ _ _ _ _).
- intros z Rz;exact(Rd Late s At z Rz).
- intros z Rz;exact(Rp Late s At z Rz).
- intros z Rz;exact(Rs Late s At z Rz).
- intros z Rz;exact(Rg Late s At z Rz).
- intros z Rz;exact(Rj Late s At z Rz).
- intros z Rz;exact(Wo Late s At z Rz).
- intros z Rz;exact(Pl Late s At z Rz).
- intros z Rz;exact(Fi Late s At z Rz).
- intros z Rz;exact(Lk Late s At z Rz).
Qed.
Theorem push_load_in_rounds:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->List.Forall(Ybx lean_rate YR s) [push_load_row]).
Proof.
intros Sm Given;apply(YPL 3).
refine(Ybn _ _ _(Yae _ _(Yae _ _ rounds_load_look(Yae _ _ YlR7 rounds_load_world)) (Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment))).
intros input ctxt s0 k((Lk&Rd&Ro) & ((G&Pair) &Site&_) &E)Late s t At Run.
pose proof(more_from s(G s At) (Site s At))as Gm.
constructor;[|constructor].
refine(push_load_alive YR s(conj Gm(conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E)))_ _).
- intros z Rz;exact(conj(Rd Late s At z Rz)(Ro Late s At z Rz)).
- intros z Rz;exact(Lk Late s At z Rz).
Qed.
End Qeae.
Module Qeaf.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QaR QbY.
Import Qc6 Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh QMm QsT QtJ QMY.
Import QBs Qcn Qc6 QdW Qf5 QcL QGX QJl QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr QcN QcO Qwv QuZ Qa3 QkB Qki Qdu Qc6 QcL QfM QpF Ql7.
Import QsT QtJ QI3 Qfg QfM QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB QcN QcO Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep.
Import QBs QAb Q2v QdfS QmN Q4q Qxu Qden Qder.
Import QdfU Qdb4.
Import Qwv.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition whole_ranges:list rng:=[(84,84);(85,85);(240,240);(245,245)].
Import QeaY QeaX.
Definition whole_most:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in most_of(low_arm T X P(Qeac.twin_store_row::Qeac.push_load_row::create_row::copy_high T X P))whole_ranges.
Definition whole_flat:=Eval vm_compute in match whole_most with Some n=>n|None=>0 end.
Lemma whole_checked:Yei whole_most whole_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition whole_price:=Eval vm_compute in 139+whole_flat.
Print whole_price.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk op_rows op_loops Yff YgQ fold_live grow.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Hypothesis Cr:List.Forall(Ybx lean_rate root start) [create_row].
Hypothesis Ld:List.Forall(Ybx lean_rate root start) [Qeac.push_load_row].
Hypothesis Store:List.Forall(Ybx lean_rate root start) [Qeac.twin_store_row].
Lemma whole_alive(s:state 64 F)a:List.In a whole_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->YcR lean_rate s dispatcher whole_flat.
Proof.
intros Ia Site M H Kn.
destruct(YDW _ _ _ a(YeG _ _ whole_checked)Ia)as(j&Q&Le).
exact(YjG _ _ _ _ _(lwalk_ok _ _ _ _ _ root start(op_rows_hold root start more_extras Given) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) (List.Forall_cons _(List.Forall_inv Store) (List.Forall_cons _(List.Forall_inv Ld) (List.Forall_cons _(List.Forall_inv Cr) (copy_high_hold root start Given Pre Hot))))200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem whole_round s t k b0 i0:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k -> ~YbE s t k ->List.In(w2n b0) [84;85;240;245] ->YpW s t b0 i0 ->k+lean_rate*room t<=whole_price+lean_rate*room s.
Proof.
intros At M Heap Run W NC In0 Op0.
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
assert(Eb:w2n b=w2n b0).
{ destruct Op0 as(p0&P0&F0&_);exact(QuZ.YgI s pc p0 b b0 Pc P0 Byte F0). }
pose proof(In0)as Rg;rewrite<-Eb in Rg.
assert(Pick:exists a,List.In a whole_ranges/\insideb a(w2n b)=true).
{ cbn[List.In]in Rg;destruct Rg as[H|[H|[H|[H|[]]]]];rewrite<-H;[exists(84,84)|exists(85,85)|exists(240,240)|exists(245,245)];(split;[unfold whole_ranges;cbn[List.In];tauto|reflexivity]). }
destruct Pick as(a&Ia&Ha).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
destruct(whole_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change whole_price with(139+whole_flat);lia.
Qed.
End Round.
Theorem whole_given:YmA YR(Yh guestFn_destroy_storage)YiB ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>whole_split QG.entry_call(set_clock k s0)lean_rate whole_price).
Proof.
intros Sm Given.
refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given Qdeo.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _(create_in_rounds Sm Given) (Yae _ _(Qeae.push_load_in_rounds Sm Given) (Qeae.twin_store_in_rounds Sm Given)))))).
intros input ctxt s0 k(((G&Pair) &Site&_) &E&Cr&Ld&St)s t j b i At M Heap Run W.
pose proof(more_from s(G s At) (Site s At))as Gm.
exact(whole_round YR s Gm(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E) (Cr s t At Run) (Ld s t At Run) (St s t At Run)s t j b i(reached_root _ _)M Heap Run W).
Qed.
Print whole_price.
Print whole_price.
End Qeaf.
Module Qeag.
Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb Qao Qa6 QuP Qab QbU Qrh QY QaA QbY Qbd QgM Qlk Qcn QaF QaR QfC Qap QN QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qln Qwv QkB Qgr.
Open Scope N_scope.
Import Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7.
Import Qdc9 QdcA QdcB QdcC.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import Qc6 Qyh QJ QY.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh QMm QtJ.
Import Qcn Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr Qwv Qa3 QkB Qki Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QY Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep QAb QmN QdmJ QdmL Qxu QdmI QdmN QdmX Qdmi.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import Qc6 Qyh QJ QY.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh QMm QtJ.
Import Qcn Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr Qwv Qa3 QkB Qki Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QY Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep.
Import QAb QdmJ Qdmk QmN QdmL Qxu QdmI.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY QY.
Import Qc6 Qyh QJ QY.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh QMm QtJ.
Import Qcn Qc6 QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP QAD Qn2 QQ QdP QG5 QAZ QBo QgA QyY Qet QEb.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qh6 Qfg QcU QkH QY QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr Qwv Qa3 QkB Qki Qdu Qc6 QcL Ql7.
Import QtJ QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QY Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep.
Import QAb QdmJ Qdmk QmN QdmL Qxu QdmI.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdmN QdmW QdmX Qdmg Qdmi.
Import QdmM QdmN QdmX Qdc9 QdcA QdcB QdcC Qdmr Qch.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Local Abbreviation top:=(0,2^64-1).
Definition selfb:=Yh guestFn_op_selfbalance.
Definition push_live:YbU:=(strlit "stack_push",([top],Qdc7.push_fee)).
Definition self_table T X P:=fold_live lean_rate T X P 200 call_plan(push_live::(gao,([top],slab_account_fee))::read_rows T X P).
Definition self_row_fee:N:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in plain_fee(self_table T X P) (strlit "op_selfbalance")).
Print self_row_fee.
Definition self_row:YbU:=(strlit "op_selfbalance",([],self_row_fee)).
Lemma self_row_checked:(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in has_row(self_table T X P) (strlit "op_selfbalance")self_row_fee)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition self_arm:=let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in low_arm T X P[self_row] (71,71).
Definition self_arm_fee:N:=Eval vm_compute in match self_arm with Some n=>n|None=>0 end.
Print self_arm_fee.
Lemma self_arm_checked:Yei self_arm self_arm_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma push_decl:FLOOKUP Yi(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_stack_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma push_floor:floor_ok(Yh guestFn_stack_push:prog 64)=true. Proof. vm_compute;reflexivity. Qed.
Lemma self_decl:FLOOKUP Yi(strlit "op_selfbalance")=Some([],(selfb,One)). Proof. vm_compute;reflexivity. Qed.
Lemma self_bodyof:bodyof(strlit "op_selfbalance")=selfb. Proof. vm_compute;reflexivity. Qed.
Local Opaque fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid slab_account_fee read_rows self_row_fee self_arm_fee Qdc7.push_fee.
Lemma push_row_alive {F} (root:prog 64) (start:state 64 F):Ya9 root start(YlIk,Qdc7.push_fee) ->Ybx lean_rate root start push_live.
Proof.
intros G ps body sh D s vs At M H Lo Sh Rg;unfold push_live in D|- *;cbn[fst snd]in D|- *.
pose proof(G ps body sh D)as Gb;cbn[fst snd]in Gb.
pose proof push_decl as K;rewrite D in K.
pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>body end)K:body=Yh guestFn_stack_push)as ->;clear K D.
refine(YkZ1 lean_rate s _ _(YBm lean_rate s _ _ push_floor M H _)).
intros r t k E Nt W;exact(Gb s r t k At M E Nt W).
Qed.
Lemma self_row_alive {F} (root:prog 64) (start:state 64 F):walk_facts root start ->Ya9 root start(YlIk,Qdc7.push_fee) -> (forall z,reached root start selfb z ->slab_reads selfb z) ->Ybx lean_rate root start self_row.
Proof.
intros W G Rd ps body sh D s vs At M H Lo Sh Rg;unfold self_row in D,Rg|- *;cbn[fst snd]in D,Rg|- *.
pose proof self_decl as K;rewrite D in K.
pose proof(f_equal(fun o=>match o with Some(_,(b0,_))=>b0|None=>body end)K:body=selfb)as ->;clear K.
pose proof(walk_facts_at root start selfb s W At)as(Given&Pre&Hot).
assert(All:List.Forall(Ybx lean_rate selfb s) (self_table(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops))).
{ unfold self_table;apply fold_live_ok;[exact(op_rows_hold selfb s more_extras Given)|apply op_loops_hold|exact(few_paid_hold selfb s Given Pre Hot)|].
constructor;[exact(push_row_alive selfb s(YlIv root start selfb s _ At G))|].
constructor;[exact(slab_account_row selfb s Given Pre Hot(Rd s At))|exact(read_rows_hold selfb s Given Pre Hot)]. }
exact(proj1(List.Forall_forall _ _)All(strlit "op_selfbalance",([],self_row_fee)) (has_row_in _ _ _ self_row_checked)ps selfb sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition self_push_fee:N:=Eval vm_compute in 139+self_arm_fee.
Print self_push_fee.
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Facts:walk_facts root start.
Hypothesis Slab:forall z,reached root start selfb z ->slab_reads selfb z.
Theorem self_push_round s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~deep t ->YbE s t k \/exists b j,YpW s t b j/\k<=139+j/\(w2n b=71 ->k+lean_rate*room t<=self_push_fee+lean_rate*room s).
Proof.
intros At M Heap Run W Nd.
destruct(classic(YbE s t k))as[Clean|NC];[left;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
right;exists b,j;split;[exists pc;auto|split;[exact Cost|intro B71]].
assert(Ha:insideb(w2n b,w2n b) (w2n b)=true)by(unfold insideb;cbn[fst snd];rewrite N.leb_refl;reflexivity).
set(a:=(w2n b,w2n b))in*.
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
assert(Push:Ya9 dispatcher entry(YlIk,Qdc7.push_fee)).
{ refine(YlIy s t k pc b M Run W NC Nd Pc Byte _);rewrite B71;unfold YlIm;cbn[List.In];lia. }
pose proof(walk_facts_at root start dispatcher entry Facts There)as Fe;pose proof Fe as(Given&Pre&Hot).
assert(Row:List.Forall(Ybx lean_rate dispatcher entry) [self_row]).
{ constructor;[|constructor];refine(self_row_alive dispatcher entry Fe Push _);intros z0 Az;exact(Slab z0(reached_trans _ _ _ _ _ _ There Az)). }
pose proof(YeG _ _ self_arm_checked)as Arm;unfold self_arm in Arm;cbv zeta in Arm.
unfold a in Kn;rewrite B71 in Kn.
destruct(lwalk_ok _ _ _ _ _ dispatcher entry(op_rows_hold dispatcher entry more_extras Given) (op_loops_hold dispatcher entry) (few_paid_hold dispatcher entry Given Pre Hot)Row 200%nat _ _ _ entry Arm(reached_root _ _) (M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change self_push_fee with(139+self_arm_fee);lia.
Qed.
End Round.
End Qeag.
Module Qeah.
Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb Qao Qa6 QuP QcX Qab QbU Qrh QY QaA QbY Qcn QaF QaR QfC Qap QN QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI Qwv QcN QcO Qgr.
Open Scope N_scope.
Import Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7.
Import Qdc9 QdcA QdcB.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QAQ QaR QbY QY.
Import Qc6 QJ QY.
Import Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import QbU Qrh QsT QMY.
Import QBs Qcn Qc6 QdW Qf5 QcL QcX QJl Qn9 QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr QcN QcO Qwv QuZ Qa3 QG8 QIE QKb Qki Qdu Qc6 QcL QJ1 QLh QpF Ql7 Qsk Qtw.
Import Qsk Qtw Qn9 QsT QI3 QNJ Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Q7D.
Import QY Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qwv QcN QcO Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep Qdg0 Qxu QdgE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QAQ QaR QbY QY.
Import Qc6 QJ QY.
Import Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import QbU Qrh QsT QMY.
Import QBs Qcn Qc6 QdW Qf5 QcL QcX QJl Qn9 QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr QcN QcO Qwv QuZ Qa3 QG8 QIE QKb Qki Qdu Qc6 QcL QJ1 QLh QpF Ql7 Qsk Qtw.
Import Qsk Qtw Qn9 QsT QI3 QNJ Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Q7D.
Import QY Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qwv QcN QcO Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep.
Import QBs Qn9 Qdmk QWf Qxu QdgE Qdmo Qdb0.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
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
Import QG Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import QcN QcO Qgr QAQ QaR QbY QY.
Import Qc6 QJ QY.
Import Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX QpF QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP QbY QaF Qab.
Import QbU Qrh QsT QMY.
Import QBs Qcn Qc6 QdW Qf5 QcL QcX QJl Qn9 QcN QcO QtG Qx8 QFx Qxu QGD Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ QY.
Import alist.
Import QiX.
Import Qq0 Qkr Qx8 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP Qn2 QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qht Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QAv QCf Qg1 Qfg QcU QoW Qsd QzS QY QN QFG QF7 QH0 QaI Qap QaA.
Import QJ QbU FrameIterationWork Qcn.
Import QIQ QaR Qy7 Qgr QcN QcO Qwv QuZ Qa3 QG8 QIE QKb Qki Qdu Qc6 QcL QJ1 QLh QpF Ql7 Qsk Qtw.
Import Qsk Qtw Qn9 QsT QI3 QNJ Qfg QtG QOK QPG Qxu QGD.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Q7D.
Import QY Qap QaA QbY QN QT QaR QfC QJ QdW Qii QnI Qwv QcN QcO Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7 Qdep.
Import QBs Qn9 Qdmk QWf Qxu QdgE.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdme QdmW Qdmg.
Import QdmM Qdme Qdc9 QdcA QdcB Qdmo.
Import Qeag IRBackCapBuilderShift QWf.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma select_reached(s:S):reached YR s Ye2(YaX s).
Proof. exact(reached_trans _ _ _ _ _ _(select_edge s) (reached_child _ _ _ _ _ _(reached_root _ _) (seq_left_run _ _ _))). Qed.
Lemma finish_reached(s m:S):evaluate(Ye2,YaX s)=(None,m) ->reached YR s Ybq m.
Proof. intro E;exact(reached_trans _ _ _ _ _ _(select_edge s) (reached_child _ _ _ _ _ _(reached_root _ _) (seq_right_run _ _ _ _ E))). Qed.
  Lemma one_byte root(start s t:S)k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YbE s t k \/exists b j,YpW s t b j/\k<=139+j.
Proof.
intros At M Heap Run W.
destruct(classic(YbE s t k))as[Clean|NC];[left;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
right;exists b,j;split;[exists pc;auto|].
destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)];[lia|].
assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq;lia.
Qed.
Section Lower.
Variable d:N.
Lemma lowered_run p(s:S)r t':calm p s ->evaluate(p,raised d s)=(r,t') ->exists t,evaluate(p,s)=(r,t) /\t'=raised d t.
Proof.
intros C E;destruct(evaluate(p,s))as[r0 t0]eqn:E0.
assert(N:r0<>Some TimeOut)by(intros ->;exact(C _ E0)).
pose proof(YCv d p s r0 t0 E0 N)as E1;rewrite E in E1;injection E1 as -> ->;exists t0;auto.
Qed.
Lemma lowered_cleanup(s t:S)k:calm YR s ->YbE(raised d s)(raised d t)k ->YbE s t k.
Proof.
intros C(mid&u&j&Sel&Done&Fr&Fin&Wk&Same&K).
assert(A1:reached YR s Ye2(YaX s))by exact(select_reached s).
change(YaX(raised d s))with(raised d(YaX s))in Sel.
destruct(lowered_run _ _ _ _(YZc _ _ _ _ C A1)Sel)as(m&Em& ->).
assert(A2:reached YR s Ybq m)by exact(finish_reached s m Em).
pose proof(YZc _ _ _ _ C A2)as Cm.
destruct(lowered_run _ _ _ _ Cm Fin)as(v&Ev& ->).
rewrite(Y1Z _ d _ _ Cm)in Wk.
exists m,v,j;split;[exact Em|split;[exact Done|split;[exact Fr|split;[exact Ev|split;[exact Wk|split;[exact Same|exact K]]]]]].
Qed.
End Lower.
Section Premises.
Hypothesis Sm:YmA YR(Yh guestFn_destroy_storage)YiB.
Hypothesis Given:YjJ Yfe.
  Definition self_shallow root(start:S)rate fee:Prop:=forall s t k,reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->~deep t ->room t<=room s/\ (k+rate*room t<=fee+rate*room s \/(exists b j,w2n b<>71/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Theorem self_push_price:covered_starts(fun _ _ s0 k=>self_shallow QG.entry_call(set_clock k s0)lean_rate self_push_fee).
Proof.
refine(YWA 3 _ _(Ybn _ _ _(Yae _ _ rounds_slab(Yae _ _(Yae _ _(Yae _ _ Given Qdml.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds))Qddx.hot_environment)))_).
{ intros input ctxt s0 k(Slab& ((G&Pair) &Site&_) &E)Late.
refine((fun H=>H) (_:forall s t j,reached QG.entry_call(set_clock k s0)YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some j ->~deep t ->YbE s t j \/exists b i,YpW s t b i/\j<=139+i/\(w2n b=71 ->j+lean_rate*room t<=self_push_fee+lean_rate*room s))).
intros s t j At M H Run W Nd.
refine(self_push_round YR s _ _ s t j(reached_root _ _)M H Run W Nd).
- exact(conj(more_from s(G s At) (Site s At)) (conj(pre_entry _ _ _(few_precompile_paid _ _(G s At) (Pair s t At Run))) (hot_inside _ _ _ At E))).
- intros z Az;pose proof(Slab Late s At(strlit "op_selfbalance",71)ltac:(unfold YDg;cbn[List.In];tauto)z)as Q;cbn[fst]in Q;rewrite self_bodyof in Q;exact(Q Az). }
intros input ctxt s0 k Cm All s t j At M H Run W Nd.
destruct(YeC _ s t None YLt M H Run eq_refl)as[Down _];split;[exact Down|].
destruct(classic(YbE s t j))as[Cl|NC];[right;right;exact Cl|].
destruct(one_byte _ _ s t j At M H Run W)as[Cl|(b&i&Op&Le)];[contradiction|].
destruct(N.eq_dec(w2n b)71)as[B|B];[left|right;left;exists b,i;auto].
pose proof(YZc _ _ _ _ Cm At)as Cs.
destruct(All(raised 3 s)(raised 3 t)j(YxH 3 _ _ _ _ At)M H(YCv 3 _ _ _ _ Run ltac:(discriminate))ltac:(rewrite(Y1Z _ 3 _ _ Cs);exact W)Nd)as[Cl|(b2&i2& (pc2&P2&F2&_) &_&Fee)].
- destruct(NC(lowered_cleanup 3 s t j Cs Cl)).
- destruct Op as(pc&Pc&Fetch&_).
rewrite YkjC in P2.
change(Ybg(YaX(raised 3 s))pc2)with(raised 3(Ybg(YaX s)pc2))in F2;rewrite YkjC in F2.
pose proof(YgI s pc pc2 b b2 Pc P2 Fetch F2)as Eq.
exact(Fee(eq_trans(eq_sym Eq)B)).
Qed.
End Premises.
End Qeah.
Module Qeai.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qak Qe7 QfA.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QgA Qet.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qfg QcU QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr QcN QcO Qa3 Qki Qdu Qc6 QcL QpF.
Open Scope N_scope.
Import ListNotations.
Import QsT QtJ QGY QI3 QNJ Qfg Qak.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Quh QOK QPB Qxu Q7B Qdax QdmF.
Definition small_round:=Eval vm_compute in N.max QdlS.push_price((QdlY.span_price+2)/3).
  Definition last_round:=Eval vm_compute in N.max QeaP.focal_price(6*N.max Qeag.self_push_fee((QdlY.both_price+5)/6)).
Lemma padded_split:QddO.first_heads_code ->YjJ Yfe ->covered_starts(fun _ _ s0 k=>Qdln.focused_split QG.entry_call(set_clock k s0)lean_rate Qdkf.low_quick_price last_round QeaP.opening_price).
Proof.
intros First G;refine(Ybn _ _ _(QeaW.lower_split_given First Ywz G)).
intros input ctxt s0 k Rows s t j b i At M Heap Run W NC Seen Op.
destruct(Rows s t j b i At M Heap Run W NC Seen Op)as[A B];split;[exact A|].
intro NP;destruct(B NP)as[H L];split;[|exact L].
eapply N.le_trans;[exact H|apply N.add_le_mono_r;vm_compute;discriminate].
Qed.
Definition frame_deposit:=Eval vm_compute in Qdft.tansy_cleanup_price+last_round.
Definition five_fee:=Eval vm_compute in N.max Qeag.self_push_fee((QdlY.both_price+5)/6).
  Definition unit_fee:=Eval vm_compute in N.max(N.max small_round((five_fee+4)/5)) (N.max((N.max last_round(QeaP.opening_price+frame_deposit)+97)/98) (N.max((Qeaf.whole_price+97)/98) ((Qeaf.whole_price+frame_deposit+195)/196))).
Definition joint_frames_total:=Eval vm_compute in YlGY revert_exit Yxd(unit_fee*(Yxd+98)+last_round).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->YbF lean_rate Yag sys(Yh guestFn_run_frames)joint_frames_total).
Lemma expanded:YjJ Yfe ->covered_starts(fun _ _ s0 k=>Qdlm.hash_split QG.entry_call(set_clock k s0)lean_rate small_round).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _(Qdll.span_rounds G) (QdmH.cheap_rounds G))).
intros input ctxt s0 k(Rows&Quick);split.
2:{ assert(Q:QdlS.push_price<=small_round)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots.
destruct(Quick a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia. }
assert(Le:QdlY.span_price<=small_round*3)by(vm_compute;discriminate).
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Lemma hashed:YjJ Yfe ->covered_starts(fun _ _ s0 k=>Qdlm.dual_split QG.entry_call(set_clock k s0)lean_rate five_fee).
Proof.
intro G;refine(Ybn _ _ _(Qdll.hash_rounds G)).
assert(Le:QdlY.both_price<=6*five_fee)by(vm_compute;discriminate).
intros input ctxt s0 k Rows.
intros a b i Reach Map Has Run W Nd Slots;destruct(Rows a b i Reach Map Has Run W Nd Slots)as[H[K|K]];split;auto;left;lia.
Qed.
Lemma selfish:YjJ Yfe ->covered_starts(fun _ _ s0 k=>Qdlm.self_shallow QG.entry_call(set_clock k s0)lean_rate five_fee).
Proof.
intro G;refine(Ybn _ _ _(Qeah.self_push_price Ywz G)).
assert(Le:Qeag.self_push_fee<=five_fee)by(vm_compute;discriminate).
intros input ctxt s0 k Rows a b i Reach Map Has Run W Sh;destruct(Rows a b i Reach Map Has Run W Sh)as[H[K|K]];split;auto;left;lia.
Qed.
Theorem joint_frames:QddO.first_heads_code ->YjJ Yfe ->joint_frames_paid.
Proof.
intros First G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->YbF lean_rate Yag sys(Yh guestFn_run_frames) (YlGY revert_exit Yxd(unit_fee*(Yxd+98)+last_round)))).
refine(hot_frames_flat five_fee lean_rate small_round unit_fee frame_deposit last_round revert_exit Qdkf.low_quick_price last_round QeaP.opening_price Qeaf.whole_price Qdft.tansy_cleanup_price _ _ _ _ _ _ _ _ _(padded_split First G) (Qdft.tansy_cleanup_paid Ywz G)_ _(selfish G) (hashed G) (expanded G) (revert_dear Ywz G) (Qeaf.whole_given Ywz G));vm_compute;discriminate.
Qed.
  Theorem joint_frames_hold:QddO.first_heads_code ->Yjq YCP YCf ->YHH ->joint_frames_paid.
Proof. intros First A C;exact(joint_frames First(Ykhz(Y2T YR _ _ A)C)). Qed.
Print joint_frames_total.
Print unit_fee.
Print small_round.
Print five_fee.
End Qeai.
Module Qeaj.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QG QaT Qke QbX QaEw QhS Qbu Qap Qab.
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
Import QN QT QG Qe7 QfA QcN QcO Qgr Qap QJ QcL.
Import QdPH Qki QkB QdKj QcN Qgr QJ QbQ Qln.
Import QcO FrameIterationWork QsT.
Open Scope N_scope.
Import Qx7 QkB QOK QdUC Qta Qki QdXC.
Local Opaque evaluate Yi guestAst evaluate_decls low_rate.
  Import QNK QHT Qln Qfc Qny.
Definition YlsU:N:=12084783354616.
Lemma YlsV:YkeA(YaN Yl4x) "recover_authority" YlsU=true.
Proof. vm_compute;reflexivity. Qed.
Theorem grant_work F:@Yb9 F YF(Yh guestFn_recover_authority)YlsU.
Proof.
refine(YkeB Yl4x "recover_authority" _ _ _ ltac:(vm_compute;reflexivity)YlsV).
unfold Yl4x;apply sink_sound;[exact(Ykee F)|].
apply List.Forall_app;exact(conj(Yl4w F)(YQS F)).
Qed.
Definition YlsW:=(Ykeg YlO) |+ (strlit "recover_authority",YlsU).
Definition YlsX:N:=3132472433735148822218.
Print YlsX.
Lemma marked_checked:Yei(low_rate YlBC YlsW)YlsX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem delegation_at_rate C n:Yei(low_rate C YlsW)n=true ->YkhX ->covered_starts(fun _ _ s0 k=>YbF C QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)n).
Proof.
intros Q O;refine(Ybn _ _ _(Yae _ _ O Yl5K));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(Ya9(Yh guestFn_set_delegation)s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(low_rate_ok(Yh guestFn_set_delegation)s C YlsW _ n(YeG _ _ Q)s(reached_root _ _)).
refine(QkB.put_given _ _ _(strlit "recover_authority",YlsU) (Ykej _ _ _(YHA(Yh guestFn_set_delegation)s YlO Gm))_).
refine(Yeq _ _ "recover_authority" _ _ _(YdP _ _ _ _(grant_work _)));vm_compute;reflexivity.
Qed.
End Qeaj.
Module Qeak.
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
Import QT QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe Qka.
Import Qab QcN QcO Qdq QxI Qak Qaf QGR QdPs QdPt QdPu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdPv QdTf QdWp QdWo QyV Qc6.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YP4 scan_base.
Lemma builder_add d:YP4(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YP4 scan_base);unfold YP4.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->forall d,(forall z,reached Yag sys YbH z ->room sys<=room z+d) ->YbF tx_rate Yag sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(Ykw5 YcE YeR) (Yae _ _(Ykw3 YcE YeR)(Yae _ _(transaction_delta YcE YeR)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yag sys YjU s)in At;change(Yeh tx_rate s YjU(fixed_builder+scan_byte*d)).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YNC witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YiE _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qeak.
Module Qeal.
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
Import QN QT QG QQ QJ Qap QaA Qaf QdVx QdOo QdOk QdOn QbN QiW Qbc QaO QaV QU Qc6 QbY QiX QcL QmU QlF Qac.
Import QdVy.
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
Import QoT Qau Qa7 QaP QaN QJ Qab QQ Qac Qw9 QiG Qaf.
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
Import Qh6 Qtm QDb Qmi QzZ QGd QoT QMq QaV QfD QAM Qpl QOJ QtM QSE Que QkH.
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
Import QG QN QQ QaN Qpl QcU QJ Qab QoT QVT QtM Qac QOJ Qh6 Qtm QfD Q7A Q4H QHI QBQ Que QkH Qd3m Qd3l Qd3d QSV QUF QdCB Qfg.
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
Import Q7H Q2M QKZ Qc3e QkH QUK Q6c Q97 QSV.
Import Qbs QER QaP Qdr QQ QG QN Qaf QaT Qau Qat Qab ProtectedGlobal QT Qaj Q7R Q6X QaN QD1 Q8y QHG QiG Qpl Qb30 Q47 SiteTracker QbJ Qb2l QXx Qp8 QcF7 Qw9 QAM Qlf Qb2v QoT QbX QcGP QcGR QcGQ QQg Qyl QSD QcHh QH3 QtM QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QbN QgU Qfq QWH QiY Qbc QcGC Qro QaR.
Import QaX Q5u QVQ Qb13 Qh6 QUF QdOi QmU QaO QdOk QdOm QaV QlF QdOn QiW QU QJ Qap QaA Qac Qc6 QcL Qwz QDX QdOo QbY.
Import finite_map alist.
Import Qap QQ Qc6 QcL QDX QdVx.
Import QdpH Qkr QiX Qfc.
Import Qdpi Qdpk.
Import QdVz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
  Lemma if_split {F} e a b(s t:state 64 F)r k w:evaluate(If e a b,s)=(r,t) ->source_work YF(If e a b)s=Some k ->eval s e=Some(ValWord w) ->w<>n2w 0 ->exists j,evaluate(a,s)=(r,t) /\source_work YF a s=Some j/\k=YF(If e a b)+j.
Proof.
intros E W G N;rewrite YaW in W;cbn[work_layer]in W;rewrite G in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;unfold ValWord in E,W;cbn beta iota in E,W.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|];cbn[negb]in E,W;rewrite<-?YaW in W.
destruct(YaD YF a s)as[j J];rewrite J in W;exists j;split;[exact E|split;[exact J|injection W as<-;reflexivity]].
Qed.
Lemma call_split {F} f args(s t:state 64 F)k:evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->source_work YF(panLang.Call(Some(None,None))f args)s=Some k ->exists body ls rt v z j,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yx t=Yx z/\ source_work YF body(set_locals ls(dec_clock s))=Some j/\k<=YF(panLang.Call(Some(None,None))f args:prog 64)+j.
Proof.
intros E W;destruct(Yl8s _ _ _ _ _ E Logic.I)as(_&body&ls&rt&v&z&En&B&T).
destruct(YaD YF body(set_locals ls(dec_clock s)))as[j J].
exists body,ls,rt,v,z,j;split;[exact En|split;[exact B|split;[exact T|split;[exact J|]]]].
pose proof En as(vs&Args&Look&Tick);rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),B in W;rewrite<-?YaW in W;rewrite J in W;cbn beta iota in W.
injection W as<-;lia.
Qed.
Section Row.
Local Abbreviation C:=3000000000000.
Context(root:prog 64) (start:state 64 HostMemory.HostMemory) (item:N).
Hypothesis Item:Yb0 root start Yl96 item.
Hypothesis Live:forall e,reached root start Yl8y e ->QdTw.cheap_destroys Yl8y e.
Implicit Types s u y:state 64 HostMemory.HostMemory.
Lemma swept_branch s u w:mapped s ->has_heap s ->reached root start Y2d s ->w<>n2w 0 ->eval s row_guard=Some(ValWord w) ->evaluate(Y2d,s)=(None,u) ->forall j,source_work YF Y2d s=Some j ->j+10^11+C*room u<=C*room s.
Proof.
intros M H R N G E j J;unfold Y2d in E,J.
destruct(if_split _ _ _ _ _ _ _ _ E J G N)as(j1&E1&J1& ->).
assert(Rc:reached root start clear_call s).
{ pose proof(branch_run row_guard clear_call panLang.Skip s w)as St;assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:Z0;[apply bool_decide_spec in Z0;contradiction|reflexivity]).
rewrite Z in St;cbn[negb]in St;eapply reached_child;[exact R|exact(St G)]. }
unfold clear_call in E1,J1,Rc.
destruct(call_split _ _ _ _ _ E1 J1)as(body&ls&rt&v&z&jb&En&B&T&Jb&Le).
pose proof(Yl8x s _ _ body ls rt Yl8y M En ltac:(vm_compute;reflexivity))as ->.
assert(Rb:reached root start Yl8y(set_locals ls(dec_clock s)))by exact(QcK.YbI _ _ _ _ _ _ _ _ _ Rc(conj eq_refl eq_refl)En).
pose proof(erase_paid(set_locals ls(dec_clock s))z v jb M H(Live _ Rb)B Jb)as X;change(room(set_locals ls(dec_clock s)))with(room s)in X.
rewrite(Yl8v z u T).
assert(St:YF(If row_guard clear_call panLang.Skip)+YF clear_call+10^11<=spare)by(vm_compute;discriminate).
unfold clear_call in*;clear -X Le St;lia.
Qed.
Theorem row_swept s t k:reached root start deletion_row s ->mapped s ->has_heap s ->evaluate(deletion_row,s)=(None,t) ->source_work YF deletion_row s=Some k ->k+C*room t<=YZo item+C*room s.
Proof.
intros R M H E W.
pose proof E as E0;pose proof W as W0;rewrite row_is in E,W.
destruct(bind_inv _ _ _ _ _ _ _ _ E Logic.I)as(body&ls&rt&v&z&y&En&B&Q&T&Step&Work).
pose proof(Yl8x s _ _ body ls rt Yl96 M En ltac:(vm_compute;reflexivity))as ->.
destruct(Work k W)as(j&h&J&Hw&Sum).
assert(Rb:reached root start Yl96(set_locals ls(dec_clock s))).
{ rewrite row_is in R;eapply reached_child;[exact R|eapply bound_run;exact En]. }
pose proof(Item _ _ _ _ Rb M B ltac:(discriminate)J)as Hj.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
destruct(YeC Yl96 _ z _ ltac:(vm_compute;reflexivity)Me H B eq_refl)as(R1&Hz);change(room(set_locals ls(dec_clock s)))with(room s)in R1.
pose proof(YI _ _ _ _ B Me)as Mz.
set(en:=set_var(strlit "s")v(set_locals(locals s)z))in*;change(mapped en)in Mz;change(has_heap en)in Hz;change(room z)with(room en)in R1.
destruct(Yl8u _ _ _ _ _ Q)as[(u&Q1&Q2)|(_&N)];[|contradiction N;reflexivity].
pose proof(YI _ _ _ _ Q1 Mz)as Mu.
destruct Yl94 as(_&F1&F2&F3).
destruct(YeC Y2d en u _ F3 Mz Hz Q1 eq_refl)as(R2&Hu).
destruct(YeC Yl93 u y _ F2 Mu Hu Q2 eq_refl)as(R3&_).
rewrite(Yl8v y t T).
destruct(Yl98 _ _ _ Q1 Logic.I)as(_& [(w&_&Cl0&Cl1)|(Same&Zero)]).
- pose proof(swept_branch en u w Mz Hz)as Sw.
assert(Rbr:reached root start Y2d en).
{ rewrite row_is in R;eapply reached_child;[eapply reached_child;[exact R|exact Step]|apply seq_left_run]. }
destruct(seq_split _ _ _ _ _ _ Q Hw)as[(u' &j1&j2&E1&J1&E2&J2& ->)|(E1&Ne)];[|contradiction Ne;reflexivity].
rewrite Q1 in E1;injection E1 as<-;pose proof(QdVy.step_work u _ _ _ Q2 ltac:(discriminate)J2)as Sj.
pose proof(Sw Rbr Cl0 Cl1 Q1 j1 J1)as Bj.
assert(Tot:k<=YF deletion_row+(item+(1+(j1+j2))))by(rewrite row_is;lia).
assert(Sp:YF deletion_row+(1+YF Yl93)<=1000)by(vm_compute;discriminate).
unfold YZo;lia.
- assert(P:Yeh C en(Seq Y2d Yl93) (1+(YF Y2d+1+YF Yl93))).
{ apply at_seq;[exact(YBm C en _ _ F3 Mz Hz(Yl9A en Zero))|].
intros u' E' H';rewrite Q1 in E';injection E' as<-;exact(YBm C u _ _ F2 Mu Hu(QdVy.step_work u)). }
destruct(P _ _ _ Q ltac:(discriminate)Hw)as(X&_);cbn[owed resumes]in X.
assert(k<=YF deletion_row+(item+h))by(rewrite row_is;lia).
unfold YZo;nia.
Qed.
End Row.
Section Loop.
Local Abbreviation C:=3000000000000.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem del_loop_swept item dear cap:cap<2^63 ->(forall e,reached QG.entry_call start Yl8y e ->QdTw.cheap_destroys Yl8y e) ->Ykqq start cap ->Yb0 QG.entry_call start Yl96 item ->Yb0 QG.entry_call start deletion_row dear ->YbF C QG.entry_call start YLq(paid_scan(below(strlit "i")YPe)deletion_row(YZo item)dear cap).
Proof.
intros Small Live Count Item Dear.
destruct Ykqo as(_&Stride&Fr).
set(I:=fun st:state 64 HostMemory.HostMemory=>exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YPe=Some(ValWord pos) /\w2n pos<=cap).
assert(Next:forall(s:state 64 HostMemory.HostMemory)j pos u r v,Ya s(strlit "i") (n2w j) ->j<=w2n pos ->eval s YPe=Some(ValWord pos) ->w2n pos<=cap ->eval s(below(strlit "i")YPe)=Some(ValWord v) ->v<>n2w 0 ->evaluate(deletion_row,dec_clock s)=(r,u) ->j<w2n pos/\((r=None \/r=Some Continue) ->Ya u(strlit "i") (n2w(j+1)) /\eval u YPe=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(YkKo s(strlit "i")YPe j pos v Hj Up ltac:(lia)ltac:(lia)G Nz)as Lt;split;[exact Lt|intro Way].
pose proof(Yas1 _ _ _ Stride(dec_clock s)(n2w j)Hj)as X;rewrite Run in X.
split;[|exact(Ycdq(strlit "dcap")deletion_row s u r pos Fr Way Up Run)].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached QG.entry_call start YLq s ->I s).
{ apply Ykpr;[discriminate| |].
- intros q u s R E No;destruct Ykqn as((D&Only) &Par&Hit).
pose proof(YkqO Ykqi u s q _ D(YJ _ _(proj1 M)_ _ R)E Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)R Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|exfalso;exact(No eq_refl)].
destruct(YkQ _ _ _ _ _ Par(proj1 M)R Hit)as(x&Rx&Step).
rewrite deletion_shape in Step;destruct(dec_child _ _ _ _ _ _ Step)as(v&V& ->).
destruct(Count x Rx(path_mapped _ _ _ _ M Rx))as(tab&pos&Tab&Slot&Le).
pose proof(YJY _ _ _ _ _ Tab Slot V)as ->.
unfold Ykqk in E;destruct(seq_child _ _ _ _ _ E)as[(Bad&_)|(_&Run)];[discriminate Bad|].
unfold set_i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists 0,pos.
split;[apply YaT|].
split;[apply N.le_0_l|].
split;[|exact Le].
unfold YPe;apply Ykqc;[discriminate|apply YaT].
- intros s v t r R(j&pos&Hj&Le&Up&Fit)G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run)as(Lt&Go);destruct(Go Way)as(Hj' &Up').
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|exact Fit]]]. }
intros s R Ms Hs;destruct(All s R)as(j0&pos0&Hj0&Le0&Up0&Fit0).
set(inv:=fun(st:state 64 HostMemory.HostMemory)n=>reached QG.entry_call start YLq st/\mapped st/\ exists j pos,Ya st(strlit "i") (n2w j) /\j<=w2n pos/\eval st YPe=Some(ValWord pos) /\w2n pos<=cap/\n=w2n pos+1-j).
assert(P:Yeh C s YLq(YF YLq+(YF YLq+YZo item)*(w2n pos0+1-j0)+dear)).
{ refine(QdVx.paid_rounds C _ deletion_row inv(YZo item)dear _(w2n pos0+1-j0)s _ Hs).
2:{ split;[exact R|split;[exact Ms|exists j0,pos0;split;[exact Hj0|split;[exact Le0|split;[exact Up0|split;[exact Fit0|reflexivity]]]]]]. }
intros st n v r u(Rs&Mst&j&pos&Hj&Le&Up&Fit& ->)Hst G Nz Ck Run Nt.
assert(Rb:reached QG.entry_call start deletion_row(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz Ck)]).
destruct(Next st j pos u r v Hj Le Up Fit G Nz Run)as(Lt&Go).
split;[intros k W;exact(Dear _ _ _ k Rb Mst Run Nt W)|split;[|split]].
- intro Rr;exact(YeC deletion_row(dec_clock st)u r(proj1 Yl94)Mst Hst Run Rr).
- intros ->;pose proof(row_end _ _ _ Run Logic.I)as Bad;discriminate Bad.
- intros ->;split;[intros k W;exact(row_swept _ start item Item Live(dec_clock st)u k Rb Mst Hst Run W)|].
destruct(Go(or_introl eq_refl))as(Hj' &Up').
exists(w2n pos+1-(j+1));split;[clear -Lt;lia|split;[eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|exact Ck|exact Run|auto]]|split;[exact(YI _ _ _ _ Run Mst)|]]].
exists(j+1),pos;split;[exact Hj'|split;[clear -Lt;lia|split;[exact Up'|split;[exact Fit|reflexivity]]]]. }
intros r t k E Nt W;destruct(P r t k E Nt W)as(X&Y);split;[|exact Y].
assert(Mono:(YF YLq+YZo item)*(w2n pos0+1-j0)<=(YF YLq+YZo item)*(cap+1))by(apply N.mul_le_mono_l;clear -Fit0;lia).
unfold paid_scan;change(While(below(strlit "i")YPe)deletion_row)with YLq;clear -X Mono;lia.
Qed.
End Loop.
End Qeal.
Module Qeam.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QQ QT Qay Qdm Qa9 QbMP QcB QE4.
Open Scope N_scope.
Local Opaque evaluate.
Import QJ QQ QT Qay Qdm Qa9 QbMG QbJ2 Qxe QaT Qjs QU QaC QVM.
Import QdRn Qcs3 Q0M QdLE Qau QjI.
Theorem live_clear_price {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first outer src addr:mapped en ->Yal bs tx ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YD bs)) ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->YZi tx outer src en ->Yl0q en src ->Ya en(strlit "addr")addr ->QdTr.Yl5D en.
Proof.
intros Me Order Key(R&Reads&Floors&Links) (hp&H&Hi&_&Ts&Slot&Row&Owned)Rows Addr.
intros q0 t0 k0 E0 Nt0 W0 Hp Al C Rate;rewrite<-QdTr.Yl5C.
refine(QdTr.Yl5B en inner_limit C Rate _ Hp Me _ eq_refl q0 t0 k0 E0 Nt0 W0 Al).
- intros u Visit.
refine(mark_ready en u bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)Me Visit _).
destruct(Ygd YGd(fun _=>false)YJj(proj1 setter_incoming_checked) (proj2 setter_incoming_checked)YKw en u(Yh guestFn_htab_set) (proj1 Me)eq_refl eq_refl Visit eq_refl)as(site&caller&Prior&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
destruct(YfsR en caller site(strlit "htab_set")args bs pl rows n bo arr tx log builder msg fence first Me R Reads Floors Order Key Links Prior Called eq_refl)as(Tables&_).
exact(Yzr caller(set_locals ls(dec_clock caller))bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
- exists tx,(Yq outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
refine(Y7Q en hp outer _ _ eq_refl Row _).
refine(YeHC _ _ _ _ _ _ Owned);intros v(r&In& <- &Width);exact(Rows r In Width).
Qed.
End Qeam.
Module Qean.
Import Qbl1 QcVO QcVQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbkw Qbl0 QdU Qat QT QT4 QbMP QU QQ Qac QJ Qab Qaj QN QG Qay QbMU QaT Ql9.
Open Scope N_scope.
Import QHZ QY9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QZY QbZL QgW QEF QbfH QdU QT QHn QbMQ QU QQ Qac QJ Qab Qaj QbMW QbMV QN Qau QG Qay QaT QEJ Ql9 Qbkv.
Open Scope N_scope.
Import QcK QaU Qaq QW5 Qcxl Qra Qbl1 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader.
  Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRp QdRn QdRo Qcs1 QX8 Qcs0 Qcs3 ReceiptHistoryRelocationStep Q8e Qcqm Qcqh QHZ QHn QhM.
Import QdTw Qeam.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Lemma settlement_relocate(s t:S):history_relocation_step log s t bs tx msg fence first ->YjFu low s t bs tx msg fence first.
Proof.
intros R;destruct Layout as(_&_&_&LT&_).
exact(YjFy s t low bs tx msg fence first log ltac:(lia)High R).
Qed.
Lemma settlement_data(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros A B C(Live&Inner);split;[exact(YjHX s t _ _ _ A B C Live)|].
exact(Yl0w s t low bs tx msg fence first src(settlement_relocate s t(history_relocation_data log s t bs tx msg fence first A B C))Inner).
Qed.
Theorem commit_live(en:S)ca:mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->forall e,reached commit en clear_storage e ->Pk e/\L e.
Proof.
intros Map Addr CK Initial Live.
pose proof(proj1 Map)as Code.
pose proof Layout as(Order&_&Before&After&_).
set(builder:=BuilderKeyBuffer buf).
set(P:=fun x:S=>Pk x/\Key x ca/\L x).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D B C(Q&K&I).
exact(conj(YjA6 O ws item bs pl rows n bo arr tx log buf msg fence first u v D B C Q) (conj(YQA bs tx log msg fence first u v ca(history_relocation_data log u v bs tx msg fence first D B C)K) (settlement_data u v D B C I))). }
assert(Leaves:forall a f xs x b ls rt o v,Y68 f=true ->reached commit en a x ->YN a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(b,call)=(o,v) ->Yah o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(YbI _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
destruct Inv as(Q&Read&I).
pose proof Q as((Tables&Indexes&Ordered&Linked) &_& (J&C&K) &_).
assert(End:Pk v/\history_relocation_step log u v bs tx msg fence first/\YVm u v tx).
{ unfold Y68 in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(YjON(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzb en u tx Code Visit Ts)as(tab&key&val&_&Link&T&E&V).
pose proof(Yyw en u ca Code Addr Visit)as Eq.
change(Ya u(strlit "key")ca)in Eq;unfold Ya in E,Eq;rewrite Eq in E;injection E as<-.
destruct(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v ca val value(path_mapped _ _ _ _ Map Visit)Q Read(ex_intro _ tab(conj Link T))Eq V Eval)as(N&Move).
exact(conj N(conj Move(YjHV en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(YjON(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(YjAk O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v value Mu Q Eval)as(N&Move).
exact(conj N(conj Move(YjHS u v bs pl rows n bo arr tx log builder msg fence first value Mu Tables Indexes Ordered Linked Order K Before After J C Eval))). }
destruct End as(N&Move&Dir).
exact(conj N(conj(YQA bs tx log msg fence first u v ca Move Read) (Yl0y O ws item bs pl rows n bo arr tx log buf msg fence first u v low outer src N Dir(settlement_relocate _ _ Move)I))). }
intros e To.
assert(Pe:P en)by exact(conj Initial(conj CK Live)).
destruct(YjNh Yy5 YjNo YjNp commit en P 0(fun _=>false)Y68 Map(fun u v _=>Same u v) (fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact(conj(proj1 Done)(proj2(proj2 Done))) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold Y68 in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(YjOL(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
- pose proof(Qch.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(YjOM(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(conj(proj1 Px)(proj2(proj2 Px))).
Qed.
Theorem commit_live_price(en:S)ca:mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->cheap_destroys commit en.
Proof.
intros M A K Q Live e R.
destruct(YkhT en e(proj1 M)R)as(addr&Arg).
destruct(commit_live en ca M A K Q Live e R)as((Idx&_& (_&_&Sk) &_) &Dir&Bound&_).
pose proof(Qdn2.live_clear_price e bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first outer src addr(path_mapped _ _ _ _ M R) (proj1 Layout)Sk Idx Dir Bound Arg)as Marked.
pose proof(Qeam.live_clear_price e bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first outer src addr(path_mapped _ _ _ _ M R) (proj1 Layout)Sk Idx Dir Bound Arg)as Quick.
first[exact(conj Marked Quick)|exact Quick].
Qed.
End Steps.
End Qean.
Module Qeao.
Import QcVR Qtk QEF.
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
Import QgW QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QU QQ QbO Qac Qai QJ Qb0 Qab QcRE QmM QfL Qpv QN QG Qay Qaf.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK QW5 Qra QHl QhM.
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
Import QT QaN QQ Qac Qab Qaf QJ Qbs QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qjl QdRr QdRp QdRq Q8e Qcqu Qa4 Qb0.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdTw Qean.
Section Setter.
Variables(T:prog 64)(reach:list funname).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(YtM[strlit "modify_state_commit"]Yll(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qav.excludes_site Yll(no_destroy reach)body=true.
Hypothesis YjNo:forallb(Qav.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qav.excludes_site other_commit(in_list reach)body=true.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem paid_writer input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yd0 caller ->Ya5 start ws ->Yyo start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys body s.
Proof.
intros D start U P Rc Work Base M Addr Amount Init.
assert(Read:forall g z val,reached body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(YjCA start caller body s getter g Base V)as(A&Site).
exact(Yl10 O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qch.entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qav.YaS _ _ YjNo body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YJ _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
exact(commit_live_price O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u ca(path_mapped _ _ _ _ M At)A K Q Live).
Qed.
End Setter.
End Qeao.
Module Qeap.
Import QcVR Qtk QEF.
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
Import QgW QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QU QQ QbO Qac Qai QJ Qb0 Qab QcRE QmM QfL Qpv QnN QY QN QG Qay.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK Qra QHl QhM.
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
Import QT QaN QQ Qac Qab QJ QY Qbs QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qjl QdRr QdRp QdRq Q8e Qcqu Qa4 Qb0.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRs QdLM QdRo QdRn QdLQ Qcqh.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Definition wipe:prog 64:=panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")].
Lemma erase_eq:erase=Seq wipe(writer_body cleared_rest).
Proof. reflexivity. Qed.
Import QdTw Qeam Qeao.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem paid_credit input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yd0 caller ->Ya5 start ws ->Yyo start caller credit s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys credit s.
Proof.
destruct create_through as(A&B&C&E).
exact(paid_writer create_rest account_reach create_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca).
Qed.
Lemma paid_wipe s ca:mapped s ->Pay ca s ->cheap_destroys wipe s.
Proof.
intros M Pay0 e R.
destruct(reached_step _ _ _ _ R)as[[E _]|(p&t&E&Next)];[discriminate E|].
unfold wipe in E;inversion E;subst.
destruct(YkhR s _ p ls rt(proj1 M)H5)as(-> &addr&A).
set(u:=set_locals ls(dec_clock s))in*.
destruct(YjOM u(Yh guestFn_destroy_storage)e(proj1 M)Next ltac:(vm_compute;reflexivity))as(_& ->).
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as((Idx&_& (_&_&Sk) &_) &_&L0&B&_).
exact(live_clear_price u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first outer src addr M(proj1 Layout)Sk Idx L0 B A).
Qed.
Theorem paid_erase input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yd0 caller ->Ya5 start ws ->Yyo start caller erase s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys erase s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 e R.
rewrite erase_eq in Base,R.
destruct(step_seq wipe(writer_body cleared_rest)s Yll(Yh guestFn_destroy_storage)e eq_refl eq_refl R)as[Inside|(m&Run&Later)].
{ exact(paid_wipe s ca M Pay0 e Inside). }
destruct(YjC5 _ _ s None m Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
destruct(YkhR s _ b ls rt(proj1 M)En)as(-> &_).
set(u:=set_locals ls(dec_clock s))in*.
assert(V:reached(Seq wipe(writer_body cleared_rest))s(Yh guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(reached_trans _ _ _ _ _ _(proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q&K&Live).
destruct(YjAk O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N&Move).
pose proof(Yl0z O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src D U P Site M Q(or_introl eq_refl)ltac:(intros H;contradiction H;reflexivity)Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl(conj N(conj(YQA bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached(Seq wipe(writer_body cleared_rest))s(writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(YjCA start caller _ _ _ _ Base Z)as Bz.
destruct cleared_through as(A&B&C&E).
refine(paid_writer cleared_rest account_reach cleared_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca D U P Rc Work Bz(path_mapped _ _ _ _ M Z)Addr _ PayZ e Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End Qeap.
Module Qeaq.
Import QAY Qau.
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
Import QT QU QQ QbO Qac Qai QJ Qb0 QnN QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qih Qkg QaN QcmM QcmK QaT Qay Qat Qau Qha QnN QjQ QccS Qaj Qab QZQ Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8e Qcqa QMr Q86 QMa Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qab QYu QeN Q1b QVt QaN Qku.
  Import QdRp QdSC QdRr QdRq QdRv QdRy QdSD Qcr0 QdLM Qjl Qih QcK Qb0 QdPR.
Import SourceSemantics.
Import QdSE QdPS Qcrc Q9S Q6W QdSF QdSG QdSH QdRx QdSA QdSI Qkz QeN QdRu QdDc QhM QdOs Qsy QdTw Qeap.
Section Clear.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhx bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd0 caller.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis Pairs:YB QG.entry_call start 0.
Hypothesis World:Ya5 start ws.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Let Ends:=fun p s r t(_:reached QG.entry_call start p s) (_:evaluate(p,s)=(r,t))=>N.le_0_l(clock t).
Local Abbreviation Query:=(QdOs.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOs.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Ends).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Local Abbreviation R:=(row_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation I:=(scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del).
Local Abbreviation Mc:=(path_mapped _ _ _ _ M0 Root).
Import QaB Qcr2 SiteTracker.
Local Abbreviation Scan:=(proj1(proj2(proj2(proj2(proj2 Storage))))).
Lemma clear_both p u f args b ls rt:clear_effect f args=true ->YN p f args ->reached Yb3 caller p u ->R u ->L u ->QJ.entry_call u f args b ls rt ->cheap_destroys b(set_locals ls(dec_clock u)) /\ forall v t,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof.
intros Good Here At Inv Live Enter.
destruct(YjDz O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W del p u f args b ls rt Good At Inv Enter)as(Q&key&K&Addr).
unfold clear_effect in Good;apply andb_true_iff in Good as(G&_);apply bool_decide_spec in G;subst f.
pose proof(path_mapped _ _ _ _ Mc At)as M.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as A.
pose proof(reached_trans _ _ _ _ _ _ Root(Y6X YJt Yd0 caller p u _ args b ls rt At Here Enter))as Site.
destruct(Yl13 input ctxt s0 k true u args b ls rt D(proj1 M)Enter Site)as(-> &Shape).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u en key eq_refl(conj Q(conj K Live)))as Ini.
split.
- exact(paid_erase O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key D U Pairs Root World(conj A Site)M Addr Shape Ini).
- intros v t Run.
destruct(Yl1m O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller en key t v D U Pairs Root World(conj A Site)M Addr Shape Ini Run)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals u)t)eq_refl eq_refl eq_refl L0).
Qed.
Lemma item_live p u b ls rt v z:reached Yb3 caller p u ->L u ->QJ.entry_call u(strlit "htab_item")YjDm b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->L(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros At Live(vs&A&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ Mc At)as M;rewrite(proj1 M)in Look.
pose proof(YdJ2(strlit "htab_item")eq_refl vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(set_var(strlit "s")v(set_locals(locals u)z))Data Dt Bt Live).
Qed.
Definition at_row s:=R s/\ L s.
Lemma row_full_keeps p u f args b ls rt v t:clear_effect f args=true ->YN p f args ->reached Yb3 caller p u ->at_row u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->at_row(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Live)Enter Run;split.
- exact(clear_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W del Writers p u f args b ls rt v t Good Here At Inv Enter Run).
- exact(proj2(clear_both p u f args b ls rt Good Here At Inv Live Enter)v t Run).
Qed.
Definition in_scan s:=I s/\ L s.
Lemma step_live p s t:del<>n2w 0 ->Y0l p=true ->reached Yb3 caller p s ->in_scan s ->evaluate(p,s)=(None,t) ->in_scan t.
Proof.
intros Nz Step At(Inv&Live)Run;split.
- exact(step_keeps O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan p s t Nz Step At Inv Run).
- destruct(step_shape p Step)as(sh&q& -> &Keep&_).
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qsy.YHV _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")YjDm b ls rt)as Enter.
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
{ refine(YjBH[strlit "del";strlit "s"]YDt clear_effect Yb3 caller at_row _ _ row_full_keeps q Keep _ u Next(conj Row Lv)Tail).
- intros x y G M Be Lo(Ix&Lx);split.
+exact(row_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del x y G M Be Lo Ix).
+exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x y G M Be Lx).
- intros p0 x y Bad;discriminate Bad. }
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u(YcU s u(strlit "s"))eq_refl eq_refl eq_refl(proj2 Final)).
Qed.
Definition after_item:=match deletion_row with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition has_item:=match after_item with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition inc_i:=match after_item with Seq _(Assign Local _ e)=>e|_=>panLang.Const(n2w 0)end.
Definition erase_args:=[RField 1(Var Local(strlit "s"))]:list(exp 64).
Lemma clear_at_row s q x args b ls rt:del<>n2w 0 ->reached Yb3 caller deletion_row s ->in_scan s ->lreach deletion_row s q x ->YN q(YIc true)args ->QJ.entry_call x(YIc true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Nz At(Inv&Live)Lex Here En.
change deletion_row with(DecCall(strlit "s")(Comb[One;One;One])(strlit "htab_item")YjDm after_item)in At,Lex.
destruct(Yf9 _ _ _ _ _ _ _ _ Lex)as[(-> &_)|(body&ls0&rt0&val&z&Enter&Run&Sh&Ty&Rest)].
{ destruct Here as(Bad&_);discriminate Bad. }
pose proof(item_row O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root W out del Scan _ s _ body ls0 rt0 val z Nz At Inv Enter Run)as Row.
pose proof(item_live _ s body ls0 rt0 val z At Live Enter Run)as Lv.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Run Sh Ty))as Nx.
change after_item with(Seq(If has_item(panLang.Call(Some(None,None))(YIc true)erase_args)panLang.Skip)(Assign Local(strlit "i")inc_i))in Nx,Rest.
destruct(QdDc.lreach_seq _ _ _ _ _ _ _ Rest Here)as[If0|(y&_&Ass)].
2:{ pose proof(YJi(Assign Local(strlit "i")inc_i)y q x(fun r w H=>ltac:(inversion H))Ass)as E;subst q;contradiction. }
destruct(YdMY _ _ _ _ _ _ If0)as[(-> &_)|(g&G&Arm)];[contradiction|].
pose proof(reached_child _ _ _ _ _ _ Nx(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ G))as Ab.
destruct(negb(bool_decide(g=n2w 0)))eqn:Test.
2:{ pose proof(YJi panLang.Skip _ q x(fun r w H=>ltac:(inversion H))Arm)as E;subst q;contradiction. }
destruct(YFo _ _ _ _ _ _ Arm)as(-> & ->).
destruct Here as(_& <-).
exact(proj1(clear_both(panLang.Call(Some(None,None))(YIc true)erase_args)_(YIc true)erase_args b ls rt eq_refl(conj eq_refl eq_refl)Ab Row Lv En)).
Qed.
Theorem scan_price(Older:forall b len,W b len ->w2n b+len<=w2n tx) (Live:L caller)q x args b ls rt:lreach Yd0 caller q x ->YN q(YIc true)args ->QJ.entry_call x(YIc true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Lex Here En.
destruct(Yl1o caller x q args Lex Here)as(u&At&Visit).
destruct(YktM caller u Mc At)as(w&v&Path&Read&_& -> &g&Guard&On).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Aw;pose proof(path_mapped _ _ _ _ Mc Aw)as Mw.
destruct(YktP O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k 0 caller D M0 Base Root U Pairs World Layout Storage P Ends w Aw)as(C&Out).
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
- split;[split;[exact(YjCi O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))|exact(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0))]|exact Dl].
- refine(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High w c eq_refl eq_refl eq_refl _).
exact(Yl1i O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller D U Pairs Root World be0 rcs skey fee j(proj1(proj2(proj2 Storage))) (YjFp O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage) (fun a len H=>Older a len(or_introl H))(proj1 Storage)raw rd stb sd rn rc sn sc out del w Storage Older P Live Aw). }
rewrite scan_shape in Aw.
pose proof(reached_child _ _ _ _ _ _ Aw(dec_run(strlit "del")One YjDl(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Ac.
pose proof(reached_child _ _ _ _ _ _ Ac(seq_left_run _ _ _))as Ai.
pose proof(reached_child _ _ _ _ _ _ Ai(branch_run _ _ _ _ _ Guard))as Ab.
destruct(bool_decide(g=n2w 0))eqn:G;[apply bool_decide_spec in G;contradiction|].
change(reached Yb3 caller scan_body c)in Ab.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->in_scan s ->in_scan t).
{ intros s t H M Be Lo(Is&Ls);split.
- exact(scan_invariant O ws item bs pl rows n bo arr tx log buf msg fence first caller W del s t H M Be Lo Is).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t H M Be Ls). }
destruct(Yl1l caller in_scan Same(fun s t=>step_live deletion_row s t Nz eq_refl)c q x args Ab Ic Visit Here)as(z&Az&Iz&Row).
exact(clear_at_row z q x args b ls rt Nz Az Iz Row Here En).
Qed.
End Clear.
End Qeaq.
Module Qear.
Import QcVR Qtk QEF.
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
Import QgW QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QU Qan Qah QQ QbO Qac Qai QJ Qb0 Qab Qaj QcRE QmM QfL Qpv QnN QY QN QG Qay Qaf.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK QHl QhM.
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
Import QT QaN QQ Qac Qab Qaf QJ QY Qbs Qak QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qjl QdRr QdRp QdRq Q8e Qcqu Qa4 Qb0 Qkg.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRs QdLM QdRo QdRn QdLQ Qcqh.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import Qcr0 Qcqg QdRt QdRv QdRy QdRx Q2U SiteTracker Qcrc Qcqy Qcqs QdSA QdRu Q6d.
Import lemmas.
Import Qaq Qcqw Qcm Qan QRw Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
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
Hypothesis Rc:reached QG.entry_call start Yd0 caller.
Hypothesis Work:Ya5 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjCv O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb3 caller q x ->lreach Yd0 caller q x ->CreditInv x ->YN q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyo start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcr0.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbI _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex))Here En)as At.
pose proof(YJ _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex)))as C.
destruct(Yl13 input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKE O item bs arr tx msg(YyI bo rcs j).
Hypothesis Scratch:Yb5 caller Yc2 Yc1 YG.
Lemma credit_first(x y:S):reached Yb3 caller sender_credit x ->lreach Yd0 caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QRw.sender_operand;YipK "gra"]).
destruct(YjC5(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjD2 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yab _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjAl O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl18 create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl16 input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yd0 caller q x ->YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWk ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjCy O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YJ _ _(proj1 mapped0)_ _ Rc) (conj(YjD4 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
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
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai Qak Qe7 QfA QcN QcO Qgr Qu7 Qwh Qzn Qxd Q0x.
Open Scope N_scope.
Import QcU Qh6 Qai QdJ6 QdQq QdQp QdQs QdIm QdIa QdQm Qaf QdQx QCx Qab QL7 QQ.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 Qac SiteTracker Qaq.
Import QhM QcK Qdq.
Import FrameIterationWork Qa5 QdRA.
Import words.
Import QdRC QdRE QdRF QdRm QdRZ.
Import finite_map.
Import Q6d QdOt QdP7 Qa4 QU QdRz Qd9B Qd7x Qab.
Import words.
Import QdS9 QdSJ QdSD.
Import QdTw Qeaq QdRu QdS8 QdSA QdS1 QFE IRBackCapBuilderShift.
Definition ready_work clear:=covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yd0 caller ->Yl1X(set_clock k s0)caller ->forall q x args b ls rt,lreach Yd0 caller q x ->YN q(YIc clear)args ->QJ.entry_call x(YIc clear)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))).
Theorem clear_ready_work:ready_work true.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi YcE)).
intros input ctxt s0 k(D&Facts)caller Rc(out&bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&outer&src&Addr& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out0&del&Work&Layout&Storage&Q&_&Older) &Top&Own&Live)q x args b ls rt Lex Here En.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
pose proof(proj2(proj1 Layout))as High.
exact(scan_price O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out0 del input ctxt s0 k caller D M B Rc U P Work Layout Storage Q(w2n out+96)outer src ltac:(lia)ltac:(lia)Older Live q x args b ls rt Lex Here En).
Qed.
Theorem live_writer:covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)Yag en ->forall q e args b ls rt,lreach Yag en q e ->YN q(YIc true)args ->QJ.entry_call e(YIc true)args b ls rt ->cheap_destroys b(set_locals ls(dec_clock e))).
Proof.
refine(Ybn _ _ _(Yae _ _ Yl1F(Ymk 13 _ clear_ready_work))).
intros input ctxt s0 k(Joint&W)en R q e args b ls rt L H E.
destruct(Yl12 true en e q args L H)as(site&body&ps&sh&val&u&Path&Call&Run&Sh&Shape&Tail).
set(caller:=set_var(strlit "out")val(set_locals(locals site)u)).
assert(Rc:reached QG.entry_call(set_clock k s0)Yd0 caller).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ R Path)|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Call Run Sh Shape)]. }
intros y Ry.
pose proof(W(YdX 13 caller)(Yju 13 _ _ _ _ Rc)(Yl1Y _ _(Joint caller Rc))q(raised 13 e)args b ls rt(YjSy 13 _ _ _ _ Tail)H(YkjG 13 _ _ _ _ _ _ E))as Step.
destruct E as(vs&_&_&Tick);rewrite(YkjF 13 ls e Tick)in Step.
intros r t n Ev N Cost.
refine(Step(raised 13 y)(YxH 13 _ _ _ _ Ry)r(raised 13 t)n(YCv 13 _ _ _ _ Ev N)N _).
rewrite Y1Z;[exact Cost|intros junk Eq;rewrite Ev in Eq;injection Eq as Bad _;exact(N Bad)].
Qed.
End Qear.
Module Qeas.
Import QcVR Qtk QEF.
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
Import QgW QUl Qbl1 Qbfi Qbf8 QdU Q1d Qat QT QU Qan Qah QQ QbO Qac Qai QJ Qb0 Qab Qaj QcRE QmM QfL Qpv QnN QY QN QG Qay Qaf.
Open Scope N_scope.
Import QlU Qkf Qau QJ QIH QJd QcK QW5 QHl QhM.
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
Import QT QaN QQ Qac Qab Qaf QJ QY Qbs Qak QN.
Import QTd QU QIx QCK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Import Qjl QdRr QdRp QdRq Q8e Qcqu Qa4 Qb0 Qkg.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdRs QdLM QdRo QdRn QdLQ Qcqh.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import Qcr0 Qcqg QdRt QdRv QdRy QdRx Q2U SiteTracker Qcrc Qcqy Qcqs QdSA QdRu Q6d.
Import lemmas.
Import Qaq Qcqw Qcm Qan QRw Qaj Qaw.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YVX bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YD bs)+64<=low.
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
Hypothesis Rc:reached QG.entry_call start Yd0 caller.
Hypothesis Work:Ya5 start ws.
Variables(be0 rcs skey fee:word 64)(j:N).
Hypothesis Facts:YjCv O bs bo tx log msg fence first caller be0 rcs skey fee j.
Local Abbreviation Before:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Definition CreditInv(u:S):=Before u/\ L u.
Lemma mapped0:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Lemma credit_context q x args b ls rt:reached Yb3 caller q x ->lreach Yd0 caller q x ->CreditInv x ->YN q(strlit "create_ether")args ->sender_args args=true ->QJ.entry_call x(strlit "create_ether")args b ls rt ->let en:=set_locals ls(dec_clock x)in b=credit/\Yyo start caller credit en/\mapped en/\amount_shaped en/\ exists key,Ya en(strlit "addr")key/\Pay key en.
Proof.
intros A Lex(Inv&Live)Here Good En u.
destruct(Qcr0.sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller mapped0 Rc be0 rcs skey fee j Facts q x(strlit "create_ether")args b ls rt eq_refl Good A Inv En)as(Q&key&K&Addr).
pose proof(YbI _ _ _ _ _ _ _ _ _ A Here En)as InPrefix.
pose proof(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex))Here En)as At.
pose proof(YJ _ _(proj1 mapped0)_ _(reached_trans _ _ _ _ _ _ Rc(Yaa _ _ _ _ Lex)))as C.
destruct(Yl13 input ctxt s0 k false x args b ls rt D C En At)as(-> &Shape).
refine(conj eq_refl(conj(conj InPrefix At)(conj(path_mapped _ _ _ _ mapped0 At)(conj Shape _)))).
exists key;exact(conj Addr(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High x u key eq_refl(conj Q(conj K Live)))).
Qed.
Hypothesis Free:YKE O item bs arr tx msg(YyI bo rcs j).
Hypothesis Scratch:Yb5 caller Yc2 Yc1 YG.
Lemma credit_first(x y:S):reached Yb3 caller sender_credit x ->lreach Yd0 caller sender_credit x ->CreditInv x ->evaluate(sender_credit,x)=(None,y) ->CreditInv y.
Proof.
intros A Lex Inv Run.
set(args:=[QRw.sender_operand;YipK "gra"]).
destruct(YjC5(strlit "create_ether")args x None y Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
assert(Here:YN sender_credit(strlit "create_ether")args)by(split;reflexivity).
destruct(credit_context sender_credit x args b ls rt A Lex Inv Here eq_refl En)as(-> &At&M&Sh&key&Addr&Live).
split.
- exact(YjD2 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 Work)start caller mapped0(Yab _ _ _ D)Rc Scratch(fun u a rv w R Qu Au Ku E=>YjAl O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u w a rv 0 D Rc R U P E(N.le_0_l _)Work Qu Au Ku)be0 rcs skey fee j Free Facts sender_credit x(strlit "create_ether")args credit ls rt v t eq_refl Here A(proj1 Inv)En Ev).
- pose proof(Yl18 create_rest create_tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High Yl16 input ctxt s0 k caller _ key t v D U P Rc Work At M Addr Sh Live Ev)as(_&_&L0).
exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t(set_locals(locals x)t)eq_refl eq_refl eq_refl L0).
Qed.
Theorem credit_price q x args b ls rt:Pk caller ->L caller ->lreach Yd0 caller q x ->YN q(strlit "create_ether")args ->QJ.entry_call x(strlit "create_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros Q Live Lex Here En.
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWk ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->CreditInv s ->CreditInv t).
{ intros s t A B C Loc(I&J);split.
- exact(YjCy O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t A B C Loc I).
- exact(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C J). }
destruct(credit_sites caller CreditInv Same credit_first q x args(YJ _ _(proj1 mapped0)_ _ Rc) (conj(YjD4 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j Q)Live)Lex Here)as(A&Inv&Site).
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
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qe7 QfA QcN QcO Qgr Qwh Qzn Qxd Q0x.
Open Scope N_scope.
Import QcU Qai QdJ6 QdQq QdQp QdIm QdIa QdQm Qaf Qab QQ.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 Qac SiteTracker Qaq.
Import QhM Qav QcK Qdq.
Import FrameIterationWork Qa5 QdRA.
Import words.
Import QdRC QdRE QdRF QdRm QdRZ.
Import finite_map.
Import Q6d QdOt QdP7 Qa4 QU QdRz Qd9B Qd7x Qab.
Import words.
Import QdS9 QdSJ QdSD.
Import QdTw Qeaq QdRu QdS8 QdSA QdS1 IRBackCapBuilderShift.
Import Qear QbEn QW5 Qch.
Definition erase_mark(p:prog 64):=Ylo p(Yh guestFn_clear_account_preserving_balance).
Definition erase_free(f:mlstring):=negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_transaction";"run_attempt";"verify_stateless_new_payload";"clear_account_preserving_balance"])f).
Definition pre_erase(f:mlstring):=negb(bool_decide(f=YIc true)).
Example via_tx:forallb(YtM[strlit "process_transaction"]erase_mark pre_erase)(functions guestAst)=true/\ excludes_site erase_mark pre_erase QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example no_other:forallb(YaG erase_mark erase_free)(functions guestAst)=true/\ forallb(fun q=>negb(erase_mark q))(Qch.subs Yag)=true/\ forallb(fun f=>erase_free f||bool_decide(f=YIc true))(Qch.callees Yag)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem live_clears:covered_starts(fun _ _ s0 k=>forall e,reached QG.entry_call(set_clock k s0) (Yh guestFn_clear_account_preserving_balance)e ->cheap_destroys(Yh guestFn_clear_account_preserving_balance)e).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE live_writer)).
intros input ctxt s0 k(Facts&Work)e Path.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
assert(Mark:erase_mark(Yh guestFn_clear_account_preserving_balance)=true)by(vm_compute;reflexivity).
destruct(YoH[strlit "process_transaction"]erase_mark pre_erase(proj1 via_tx)_ _ _ _(proj1 M) (proj2 via_tx)Path Mark)as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcK.YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdEo.YZO x _ args b ls rt Yag Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
destruct no_other as(Closed&No&Calls).
destruct(YfUn _ _ _ _ Inside)as[L|(a&z&g&xs&p&ys&sh&L&H&Ent&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(Qch.lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite Mark in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|Tag].
+pose proof(Yda _(set_locals ls(dec_clock x))_ _(proj1 Mx)L)as C.
pose proof(YeL _ _ Closed z g xs p ys sh C Ent A)as Ex.
pose proof(YaS _ _ Closed p(set_locals ys(dec_clock z))_ _ C Ex Rest)as Z.
rewrite Mark in Z;discriminate.
+apply bool_decide_spec in Tag;subst g.
pose proof(Work _ Body a z xs p ys sh L H Ent)as Price.
intros u R;exact(Price u(reached_trans _ _ _ _ _ _ Rest R)).
Qed.
End Qeas.
Module Qeat.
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
Import QT QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7.
Import QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe Qka.
Import Qab QcN QcO Qdq QxI Qak Qaf QGR QdPs QdPt QdPu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdPv QdTf QdTj QdTi QyV Qc6.
Definition tx_rate:N:=300000000000000000.
Definition fixed_builder:N:=Eval vm_compute in YP4 scan_base.
Lemma builder_add d:YP4(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YP4 scan_base);unfold YP4.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->forall d,(forall z,reached Yag sys YbH z ->room sys<=room z+d) ->YbF tx_rate Yag sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(Ykw5 YcE YeR) (Yae _ _(Ykw3 YcE YeR)(Yae _ _(transaction_delta YcE YeR)economical_rate))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate)sys Root d Bound s At Ms Hs.
change(reached Yag sys YjU s)in At;change(Yeh tx_rate s YjU(fixed_builder+scan_byte*d)).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
apply(YNC witness_rate);[vm_compute;discriminate|exact builder_floor|exact Ms|exact Hs|].
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta witness_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)|].
exact(YiE _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root At)Rz)Rate).
Qed.
End Facts.
End Qeat.
Module Qeau.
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
Import QN QT QG QJ QaA.
Import QdPQ QdPT QdVx QdOo QGY Qki Qgr QcN QcO Qdq Qfe QdOn QdOq QdPH QbY QiX QcL QlF.
Import QdVy QdVz Qeal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QdW0 QdpK QdpJ.
Definition band_tx_rate:N:=3000000000000.
Definition del_paid_price:N:=Eval vm_compute in paid_scan(below(strlit "i")YPe)deletion_row(YZo item_price)live_row Ykt4.
Print del_paid_price.
Lemma del_paid_is:paid_scan(below(strlit "i")YPe)deletion_row(YZo item_price)live_row Ykt4=del_paid_price.
Proof. vm_compute;reflexivity. Qed.
Theorem deletions_paid:Yjq YCP YCf ->YHH ->covered_starts(fun _ _ s0 k=>YbF band_tx_rate QG.entry_call(set_clock k s0)QdOo.YLq del_paid_price).
Proof.
intros A B;assert(Dels:covered_starts(fun _ _ s0 k=>Ykqq(set_clock k s0)Ykt4))by(refine(Ybn _ _ _(YktS YcE YeR));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(YksY A B) (Yae _ _ Dels(Yae _ _ live_clears Qeas.live_clears))))).
intros input ctxt s0 k(Facts& (L&_) &Count&Live&Quick);unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yz1 QG.entry_call(set_clock k s0)Yrj L)as E.
rewrite<-del_paid_is;refine(del_loop_swept _ M item_price live_row Ykt4 _ Quick Count _ _).
- vm_compute;reflexivity.
- destruct item_decl as(ps&rt&D);exact(E _ ps Yl96 rt item_price D Yl9D).
- exact(YlaZ _ _ L Live).
Qed.
End Qeau.
Module Qeav.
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
Import QT QN QbY.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QfA QZ4 QcL.
Open Scope N_scope.
Import QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe Qka.
Import Qab QcN QcO Qdq QxI Qak Qaf QGR QdPs QdPt QdPu.
Open Scope N_scope.
Import QdPv QdTf QyV Qc6.
Import QdWo IRPreSettled Qda2 Qda8 Qda7.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition fixed_builder:N:=Eval vm_compute in YP4 scan_base.
Lemma builder_add d:YP4(scan_base+scan_byte*d)=fixed_builder+scan_byte*d.
Proof.
change fixed_builder with(YP4 scan_base);unfold YP4.
repeat rewrite N.add_assoc;reflexivity.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem transaction_builder_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->forall d,(forall z,reached Yag sys YbH z ->room sys<=room z+d) ->YbF YlEw Yag sys(Yh guestFn_update_builder_from_tx)(fixed_builder+scan_byte*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(Ykw5 YcE YeR) (Yae _ _(Ykw3 YcE YeR)(Yae _ _(transaction_delta YcE YeR) (Yae _ _ economical_rate YlEm)))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Bound s At Ms Hs.
change(reached Yag sys YjU s)in At;change(Yeh YlEw s YjU(fixed_builder+scan_byte*d)).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
rewrite<-builder_add;apply builder_paid;[exact Ms|exact(accounts_frame b s Fs(Accounts sys inc b Root Seen Build Fb))|].
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_delta YlEw sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YNC witness_rate YlEw x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YiE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal x y r w(reached_trans _ _ _ _ _ _ Rs Rx)Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
  End Facts.
Print fixed_builder.
Print scan_base.
End Qeav.
Module Qeaw.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qak Qad Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ Qaw QMq QSE Que QbV.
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
Import QG QQ QaN QcU Qak QJ Qab Qaw Qtm Q7A QHI QBQ Que QUF Qfg.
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
Import Qbs QaP Qdr QQ QG QJ Qaf Qae QaT Qau Qat Qab QU Qad ProtectedGlobal Qaw QT QaN Qak QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QbX QHv QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QcGJ QaX Q5u QbXr Q4s QVQ Qb13 QcN QcO Qdq Qfe Qu7 QUL Q2W Qb2Z QcH Qb6 QbV QUF Qfm QdOj QdOk QdOm Q8g QlF QdOn.
Open Scope N_scope.
  Import QdaV QdaZ.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yn8 u ->0+1+1<=clock u ->Yn u array ->funded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YwP input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlFh input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=8186.
Definition address_limit:N:=13097.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,YkqI m goal YEd Yn8 ->spine_slot m(strlit "nal")YY1=true ->m Yn8=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,YkqI m goal(Yfu "al_keys")YvF ->spine_slot m(strlit "nkeys")YvF=true ->goal<>YvF ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ Ykpo covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yn8 u ->Yn u array ->YhmP u array).
{ intros u array Ru Hp;apply(Ykpp 2 start u array);refine(Rows0(YdX 2 u)array(Yju 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkqJ start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:funded_count u)by exact(Decoded(YdX 2 u)array(Yju 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yn8 in P0.
inversion P0;subst;[exfalso;unfold Yn8 in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YY1 _|-_=>assert(Edge:child_run Yn8 u YY1(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yn8;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwo u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yym _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&_& (p&c&ws&_&Q&_&_&Fund) &Tag&Field).
rewrite Field in Q;injection Q as<-;specialize(Fund Tag);rewrite w2n_n2w,N.mod_small in Fund by lia;lia.
- intros m goal x Route Slot Off R;destruct(YkqJ start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeO _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_room).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Yejx u t array Cu H Fit Nal Way)|unfold slot_room;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
assert(Ct:funded_count u)by exact(Decoded(YdX 2 u)array(Yju 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n' &Nal' &Fit' &Rows').
unfold Ya in Nal';rewrite Nal in Nal';injection Nal' as Eq;rewrite !N.mod_small in Eq by lia;subst n'.
destruct(Rows' ltac:(lia))as(t0&Tx' &Price&Tag&_).
unfold Ya in Tx';rewrite Tx in Tx';injection Tx' as<-.
exact(YlFc u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(conj Price(conj Tag(conj Wide Slot216)))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yym _ _ _ _ _ _ Path Slot);exact Kc.
+exact Lc.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqW(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqY(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkqV s ->q<>YkqV ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F YkqQ YkqV)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqX(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y9F warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkqZ as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y9F copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqa as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y9F YkqQ YkqV)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykqb as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb0 QG.entry_call start warm_body row ->Yb0 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkqR)warm_body row(address_limit+1)).
Proof.
apply Ykps;[discriminate|exact(Ykqd)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkqR in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdq(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkqR;cbn[eval OPT_MMAP];pose proof(Ykqc x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb0 QG.entry_call start YZE row ->Yb0 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkqS)YZE row address_limit).
Proof.
apply Ykps;[discriminate|exact(Ykqe)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nal")YZE st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykqc x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb0 QG.entry_call start YkqU row ->Yb0 QG.entry_call start YkqV(scan_cost(below(strlit "i")YkqT)YkqU row slot_room).
Proof.
apply Ykps;[discriminate|exact(Ykqf)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nkeys")YkqU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykqc x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End Qeaw.
Module Qeax.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qb5 QaR Qe3 QU QaA QbY QT QN QQ QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrR QcJV QdJR QdOl.
Import QdOm QdOn.
  Definition YlsY:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nal"))) (Dec(strlit "acc2")One(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 208)]);Panop Mul[Var Local(strlit "i");panLang.Const(n2w 24)]]) (Dec(strlit "ns")One(panLang.Load One(Op asm.Add[Var Local(strlit "acc2");panLang.Const(n2w 16)])) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq YkqB(panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))))).
Lemma YlsZ:copy_loop=YlsY.
Proof. vm_compute;reflexivity. Qed.
Definition Ylsa:N:=2*10^12.
Definition Ylsb(ak k:word 64)m t a:=chain(ak+k*n2w 52)%w 52 m/\a<=1000+3000*m+9000*t.
Lemma Ylsc t n:t<2^63 ->n<2^63 ->(if word_cmp asm.Less(n2w t:word 64)(n2w n)then n2w 1 else n2w 0:word 64)<>n2w 0 ->t<n.
Proof.
intros T N0 H;rewrite(QdKT.small_less t n T N0)in H;destruct(N.ltb_spec t n);[assumption|contradiction H;reflexivity].
Qed.
Theorem Ylsd F(s:state 64 F)r n:mapped s ->Ya s(strlit "i")(n2w r) ->Ya s(strlit "nal")(n2w n) ->r<=n ->n<=20000 ->Qb5.Ybr s copy_loop Ylsa.
Proof.
intros M Hi Hn Le Small;rewrite YlsZ.
destruct(Yhrw F s[strlit "tx";strlit "al_keys";strlit "k"])as(vs&L&En).
destruct vs as[|tx[|ak[|k[|? ?]]]];try discriminate L;clear L.
refine(goes_work F YkqE 40 YlsY s((strlit "i",ValWord(n2w r))::(strlit "nal",ValWord(n2w n))::ZIP([strlit "tx";strlit "al_keys";strlit "k"],[tx;ak;k]))Ylsa(YkqF F)M _ _).
{ intros x v u A B;cbn[assoc]in A.
destruct(YdD x(strlit "i"))as[->|_];[injection A as<-;unfold Ya in Hi;rewrite Hi in B;injection B as<-;reflexivity|].
destruct(YdD x(strlit "nal"))as[->|_];[injection A as<-;unfold Ya in Hn;rewrite Hn in B;injection B as<-;reflexivity|].
exact(En x v u A B). }
intros w Ws;clear M Hi Hn En Ws s;unfold Ylsa;change(2*10^12)with 2000000000000.
cbn[ZIP];unfold YlsY,YkqB,YkqE.
destruct tx as[[tx]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(Ye0(fun l _ a=>exists m t,l=[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m)%w)] /\t<=n/\Ylsb ak k m t a)).
1:{ exists 0,r;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[exact Le|split;[left;reflexivity|unfold after;lia]]]. }
intros l u a(m&t& -> &Lt&Ch&Co);pose proof(Ykpu _ 52 m eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[cbv beta;unfold Ylsb,after in*;lia|split;intro G;walk].
all:cbv beta;unfold Ylsb in*.
all:try(apply Ylsc in G;[|lia|lia]).
all:try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>match E with(strlit "j",_)::(strlit "ns",?ns)::(strlit "acc2",?acc)::_=>apply(Ye0(fun l _ b=>exists m1 jj,l=(strlit "j",ValWord jj)::(strlit "ns",ns)::(strlit "acc2",acc)::[(strlit "i",ValWord(n2w t));(strlit "nal",ValWord(n2w n));(strlit "tx",ValWord tx);(strlit "al_keys",ValWord ak);(strlit "k",ValWord(k+n2w m1)%w)] /\chain(ak+k*n2w 52)%w 52 m1/\b<=2000+3000*m1+9000*t)); [eexists m,_;split;[reflexivity|split;[exact Ch|unfold after in*;lia]]|]end end).
clear dependent a. intros l1 u1 b1(m1&jj& -> &Ch1&Co1);pose proof(Ykpu _ 52 m1 eq_refl Ch1)as Top1;unfold Yhb in Top1.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G1;walk].
all:cbv beta;try solve[nums].
all:try(lazymatch goal with S:copied[Val(Word(?x+(?y+n2w ?mm)*n2w 52)%w);_;_]_,C:chain _ 52 ?mm|- exists _ _,_=>exists(mm+1);eexists;split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]];cbn[copied]in S;let P:=fresh "P" in pose proof(Ykq4 _ _ S ltac:(vm_compute;discriminate))as P;replace(x+(y+n2w mm)*n2w 52)%w with(x+y*n2w 52+n2w(52*mm))%w in P by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia);apply(Ykpt _ 52 mm eq_refl C P);change(2^63)with 9223372036854775808;lia end).
exists m1,(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|split;[exact Ch1|nums]]].
}
all:match goal with|- goes _ _(While _ _) (_::_::?R)_ _ _ _ _ _=>apply(Ye0(fun l _ a=>exists t,l=(strlit "i",ValWord(n2w t))::(strlit "nal",ValWord(n2w n))::R/\t<=n/\a<=1000+9000*t)); [exists r;split;[reflexivity|split;[exact Le|unfold after;lia]]|]end.
all:intros ? ? ? (t& -> &Lt&Co);reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try(apply Ylsc in G;[|lia|lia]);try solve[nums].
all:try(match goal with|- goes _ _(While _ _) ?E _ ?a0 _ _ _ _=>apply(Ye0(fun l _ b=>l=E/\b=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;try solve[nums]]]end).
all:try(exists(t+1);split;[rewrite !word_add_n2w;reflexivity|split;[lia|nums]]).
Qed.
End Qeax.
Module Qeay.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qtm Qmi QzZ QMq QSE Que.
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
Import QG QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QQ QG QJ QaT Qau Qat Qab QU ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QmU QdOj QdOk QdOm Q8g QlF QdOn.
Open Scope N_scope.
Import QdOk QdOn Qeaw.
  Section Loop.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Local Definition cursor_at(st:state 64 HostMemory.HostMemory):=exists j n,Ya st(strlit "i") (n2w j) /\Ya st(strlit "nal") (n2w n) /\j<=n/\n<=address_limit.
Lemma Ylse s:reached QG.entry_call start copy_loop s ->cursor_at s.
Proof.
refine(Ykpr QG.entry_call start(below(strlit "i")YkqS)YZE cursor_at _ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(copy_entry start M q u x R E No)as(Z&y&Ry& ->);destruct(copy_count start Counts _ Ry)as(n&H&Le).
exists 0,n;split;[exact Z|split;[|split;[lia|exact Le]]].
exact(Ykqc y(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H).
- intros x v t r _(j&n&Hj&Hn&Le&Fit)G Nz _ Run Way.
assert(Small:n<2^63)by(unfold address_limit in Fit;change(2^63)with 9223372036854775808;lia).
assert(En:eval x YkqS=Some(ValWord(n2w n)))by exact Hn.
assert(Wn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in Small;lia).
pose proof(YkKo x(strlit "i")YkqS j(n2w n)v Hj En ltac:(lia)ltac:(rewrite Wn;exact Small)G Nz)as Lt;rewrite Wn in Lt.
pose proof(Yas1 _ _ _ Ykqe(dec_clock x)(n2w j)Hj)as X;rewrite Run in X.
exists(j+1),n;split;[|split;[exact(Ycdq(strlit "nal")YZE x t r _(proj1(proj2 loop_shapes))Way En Run)|split;[lia|exact Fit]]].
rewrite<-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X].
Qed.
Theorem Ylsf:Yb0 QG.entry_call start copy_loop Qeax.Ylsa.
Proof.
intros s r t k R Ms;destruct(Ylse s R)as(j&n&Hj&Hn&Le&Fit).
exact(Qeax.Ylsd _ s j n Ms Hj Hn Le ltac:(unfold address_limit in Fit;lia)r t k).
Qed.
End Loop.
End Qeay.
Module Qeaz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrR QcJV QdJR QdOl.
  Definition log_loop:prog 64:=While(Cmp Less(Var Local(strlit "i")) (Var Local(strlit "nl"))) (DecCall(strlit "slot")One(strlit "lst_push") [panLang.Load One(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w 40)]);panLang.Const(n2w 8)] (Seq(panLang.Store(Var Local(strlit "slot")) (panLang.Load One(Op asm.Add[Var Local(strlit "lp");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]))) (panLang.Assign Local(strlit "i") (Op asm.Add[Var Local(strlit "i");panLang.Const(n2w 1)])))).
Definition push_price:N:=622099160000.
Definition log_loop_price:N:=2421*10^18.
Definition push_specs:specs:=[(strlit "lst_push",Yfq push_price)].
Lemma Ylsg:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ylsh F:@spec_ok F(strlit "memcpy") (Yfq 622099159000).
Proof.
intros ps body sh D s w vs kx kr M W L S[Hx Hr].
refine(QrR.Y7V F _ _ _ D _ _ _ kx kr M W L S _).
assert(A:match vs with[_;_;panSem.Val(Word n)]=>YiH(w2n n)|_=>0 end<=622099159000).
{ destruct vs as[|a[|b[|[[n]|?|? ?][|? ?]]]];unfold YiH,Yhb;lia. }
split;[intros;apply Hx;lia|intros;apply Hr;[lia|exact I]].
Qed.
Lemma push_specs_ok F:@specs_ok F push_specs.
Proof.
apply specs_cons;[|apply specs_nil].
eapply(body_ok F[(strlit "alloc",_);(strlit "memcpy",_)]20 _ _ _(Yh guestFn_lst_push));[tables;[exact(YPY F)|exact(Ylsh F)]|exact Ylsg|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[l]|?|? ?] [|[[sz]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
all:unfold guestFn_lst_push;walk;try solve[apply Hx;unfold push_price,after in*;lia|apply Hr;[unfold push_price,after in*;lia|exact I]].
Qed.
Ltac nums:=repeat match goal with H:context[w2n(n2w ?c:word 64)] |- _=>is_ground c;let v:=eval vm_compute in(w2n(n2w c:word 64))in change(w2n(n2w c:word 64))with v in H end;unfold after,YiH,Yhb in*;repeat match goal with H:context[N.min ?a ?b] |- _=>let v:=eval vm_compute in(N.min a b)in change(N.min a b)with v in H end;lia.
Theorem log_loop_work F:@Yb9 F YF log_loop log_loop_price.
Proof.
refine(YqD F push_specs 30 _[strlit "i";strlit "nl";strlit "lp"]_(push_specs_ok F)_).
intros vs w L;destruct vs as[|i[|nl[|lp[|? ?]]]];try discriminate L;clear L.
unfold log_loop_price;change(2421*10^18)with 2421000000000000000000.
unfold log_loop,push_specs,push_price.
destruct i as[[i]|?|? ?],nl as[[nl]|?|? ?],lp as[[lp]|?|? ?].
1:{ apply(Ye0(fun l _ a=>exists m,l=[(strlit "i",ValWord(i+n2w m)%w);(strlit "nl",ValWord nl);(strlit "lp",ValWord lp)] /\chain(lp+i*n2w 8)%w 8 m/\a<=2000+622099161000*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m& -> &Ch&Co);pose proof(Ykpu _ 8 m eq_refl Ch)as Top;unfold Yhb in Top.
reduce;split;[cbv beta;unfold after in*;lia|split;intro G;walk].
all:cbv beta;try solve[unfold after in*;lia].
exists(m+1);split;[rewrite<-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|unfold after in*;lia]].
match goal with S:ordinaryDomain(lp+(i+n2w m)*n2w 8)%w|- _=>pose proof(cell_place _ S)as P end.
replace(lp+(i+n2w m)*n2w 8)%w with(lp+i*n2w 8+n2w(8*m))%w in P.
2:{ rewrite<-(n2w_w2n lp),<-(n2w_w2n i),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(Ykpt _ 8 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with|- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>apply(Ye0(fun l _ a=>l=E/\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.
End Qeaz.
Module Qeb0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qdt Qdd QaS Qbq QhC QtE Qbp Qcz QeA QbE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QCs QaS QnF QaP QU.
Import asm.
Import Q9U.
Definition Ylsi(p:prog 64):=match p with|Seq panLang.Skip(DecCall nm _ _ _ _)=>bool_decide(nm=strlit "ak")|_=>false end.
Definition Ylsj:=spine_route Ylsi YQg.
Definition Ylsk:=fold_left YqS(map strlit["tx_is_blob";"tx_is_setcode";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";"msg_new"])Ybce.
Lemma Ylsl {F} low:@Yta(YaK low)F Ylsk.
Proof. exact(Ypf YqS(@Yta(YaK low)F) (@YDk(YaK low)(Ytj low)F)_ _(Ybcf low)). Qed.
Lemma Ylsm:unique_route Ylsj Ylsi YQg Ybe2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylsn:arena_check Ylsk(before_mark Ylsi YQg)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ylso {F}(s t:state 64 F)keys n stop:mapped s ->Yn s stop ->w2n keys+52*w2n n+8<=w2n stop<=w2n Yy ->Ya s(strlit "al_keys")keys ->Ya s(strlit "nkeys")n ->follows_route Ylsj YQg s Ybe2 t ->Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n/\ exists h,Yn t h/\w2n keys+52*w2n n+8<=w2n h<=w2n Yy.
Proof.
intros M Hp Bound Keys Nkeys Path;pose proof(proj1 M)as C.
split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "al_keys")s t Ylsm eq_refl C Path);exact Keys|].
split;[unfold Ya;rewrite(YmY _ _ _ _(strlit "nkeys")s t Ylsm eq_refl C Path);exact Nkeys|].
pose proof(Yts _ _ Ylsi _ _ s t Ylsm eq_refl C Path)as P.
destruct(YfM _ _ _ _ _ P)as(z&Run&Eq).
set(low:=w2n keys+52*w2n n+8).
assert(At:YaK low(globals s))by(exists stop;auto).
pose proof(Yql _(Ytj low)_(Ylsl low)_ Ylsn s z None M At Run Logic.I)as H.
pose proof(f_equal snd Eq)as G;change(globals z=globals t)in G;unfold YaK in H;rewrite G in H;exact H.
Qed.
End Qeb0.
Module Qeb1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QaS QhC QtE QbE QnV Qbc Qhn Qh8 Qae.
Import alignment.
Import QnF Qnm QwE Qac Q98 QaRk.
Lemma Ylsp {F}(s last:state 64 F)tab m:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->w2n m+176<=w2n tab ->follows_route[binding_tail;seq_second;seq_second]Ybcj s Y6s last ->Ybcn last m.
Proof.
intros M Hp Base Lim Al Room Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(YlU _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbWX entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
pose proof(Ybcd entry z tab(n2w 20)(n2w 64)_(proj1 M)Hp Lim eq_refl eq_refl ltac:(reflexivity)Body)as Storage.
assert(Init:YaK 0(globals entry))by(exists tab;split;[exact Hp|lia]).
pose proof(Y4z entry z _ _ 0 Ybcl M Init Body(or_intror(ex_intro _ _ eq_refl)))as Top.
pose proof(Ybch z tab keys nodes order(n2w 0)20 24 64 Lay Storage Top)as Back.
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>exact(proj1(Ybco st t tab keys nodes order m(YI _ _ _ _ Body M) (YaT _ _ _)Room(conj Lay H)Empty Back E))end.
Qed.
Theorem Ylsq {F}(start last:state 64 F)m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y6s last ->Ya last(strlit "m")m ->Ybcn last m.
Proof.
intros M Base At Msg.
destruct(YeO _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MuMsg:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(YmY _ _ _ _(strlit "m")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof Site as Su;rewrite(proj1 address_constructor_syntax)in Su.
pose proof(reached_child _ _ _ _ _ _ Su Edge)as Bind.
destruct(Ybva start v Ybcj M Base eq_refl Bind)as(tab&Hp&Lo&Hi&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(Ybck,u)=(None,v) |- _=>destruct(Ybl _ _ _ _ E)as(_&G);assert(Hu:Yn u tab)by(unfold Yn in*;rewrite<-G;exact Hp);exact(Ylsp v last tab m(YI _ _ _ _ E Mu)Hp Lo Hi Al(Ycbo start u m tab M Base Site MuMsg Hu)Tail)end.
Qed.
End Qeb1.
Module Qeb2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QZ Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV QY Qby Qbc Qh8.
Import alignment.
Import QwE.
Local Opaque Yi guestAst evaluate.
Import QfC Qy3 Q7G Q7K QCs QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6.
Theorem Ylsr {F}(start s t:state 64 F)tab m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YR9 s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd0n s tab ->YbvY s tab ->follows_route[seq_second;seq_second]YR9 s Ybe2 t ->Ya t(strlit "aa")tab/\Yd0n t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base At Aa Low Table(array&n&A&Nl&Bound)Prefix.
pose proof(path_mapped _ _ _ _ M At)as Map.
assert(Heap:YbvX YR9 s tab).
{ intros v Site;destruct(YbeA start s tab M Base At Aa v Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybvb start s v hp M Base At Site Hp)))). }
rewrite(proj1 access_commands)in Prefix;destruct Prefix as(r&v& [= <-] &Reset&b&z& [= <-] &Loop&_& <-).
inversion Reset;subst;match goal with E:evaluate(Assign _ _ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
lazymatch type of Loop with child_run _ ?st _ _=>set(en:=st)in*end.
inversion Loop;subst.
assert(Reach:reached YR9 s access_loop en).
{ rewrite(proj1 access_commands);eapply reached_child;[eapply reached_child;[apply reached_root|exact Reset]|apply seq_left_run]. }
lazymatch goal with E:evaluate(access_loop,en)=(None,?u) |- _=>apply(Yd11 _ _ tab m array n Heap(Ybvc start s tab M Base At Aa)0 en u Reach Map ltac:(apply Yat;[discriminate|exact Aa])Low Table); [apply Yat;[discriminate|exact A]|apply Yat;[discriminate|exact Nl]|apply YaT|apply N.le_0_l|exact Bound|exact E]end.
Qed.
Theorem Ylss {F}(start s u t:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->Ybvq start ->reached QG.entry_call start Y6s s ->Ybcn s m ->Ya s(strlit "m")m ->Ya s(strlit "aa")tab ->follows_route Ybdw Y6s s YR9 u ->follows_route[seq_second;seq_second]YR9 u Ybe2 t ->Ya t(strlit "aa")tab/\Yd0n t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Base Inputs Site Init Msg Aa Warm Rows.
pose proof(path_mapped _ _ _ _ M Site)as Map.
destruct(Ybdz start M Base s tab Site Aa)as(base&Ptr&Space).
destruct(Yd15 start s u m base tab M Base Site Map Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&Gas).
pose proof(Ybvn s u tab m base Map Init Aa Ptr Space Warm(Ybvr start s m tab M Base Inputs Site Init Msg Aa))as Array.
destruct Init as(a&ks&ns&ord&A&Low&Rest);unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(Ylsr start u t tab m M Base(reached_trans _ _ _ _ _ _ Site(YdG _ _ _ _ _ Warm))Au Low(Yd0p u tab keys nodes order L)Array Rows)as(Af&End&G).
exact(conj Af(conj End(eq_trans G Gas))).
Qed.
End Qeb2.
Module Qeb3.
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
Import QG QJ QQ QaX QbE QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaf.
Import ProtectedGlobal.
Import Qa3D Qak Qc4 Qdt Qbc QwE Qzo Qb3B.
Definition Ylst:=spine_route Ybcp YelP.
Example message_to_sender_route:unique_route(binding_tail::Ylst)Ybcp Y0z Y6s/\slot_route(strlit "m")Ylst YelP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylsu {F}(start s:state 64 F):mapped start ->reached QG.entry_call start Y6s s ->exists m,Ya s(strlit "m")m.
Proof.
intros M Site;destruct message_to_sender_route as(U&Frame).
destruct(YeO _ _ _ _ _ _ U(proj1 M)Site)as(en&Origin&q&u& [= <-] &Edge&Tail).
pose proof(YJ _ _(proj1 M)_ _ Origin)as C.
destruct(YlU _ _ _ _ _ _ _ _ en u U C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yak en _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(Ybvs(set_locals ls(dec_clock en))z val C Call)as(m&P& -> &_).
exists m;unfold Ya;lazymatch type of Tail with follows_route _ _ ?st _ _=>rewrite(YmY Ylst Ybcp YelP Y6s(strlit "m")st s(proj2 U)Frame(YfB _ _ _ _ C Edge)Tail);apply YaT end.
Qed.
End Qeb3.
Module Qeb4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QCs QaP Qaae.
Definition Ylsv(p:prog 64):=match p with|Seq(Assign Local _ _) (Seq(While(Cmp Less _(Var Local k))_)_)=>bool_decide(k=strlit "nkeys")|_=>false end.
Lemma Ylsw:unique_route[seq_second;binding_tail]Ylsv Ybe2 Yd1N.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qeb4.
Module Qeb5.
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
Import QG QJ QQ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4 QwE Qy3 QaG4 QaG6 Qeb1 Qeb2 QaaP QCs Qeb0 Qeb3.
Example reached_address_rows_route:unique_route[seq_second;seq_second]Ylsi YR9 Ybe2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ylsx {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Ybvq start ->reached QG.entry_call start Ybe2 s ->exists aa,Ya s(strlit "aa")aa/\Yd0n s aa.
Proof.
intros M B Arrays Site.
destruct(YeO _ _ _ _ _ _ reached_address_rows_route(proj1 M)Site)as(v&V&Rows).
destruct(YeO _ _ _ _ _ _ Ybvm(proj1 M)V)as(w&W&Warm).
destruct(Ylsu start w M W)as(m&Msg).
pose proof(Ylsq start w m M B W Msg)as Init.
destruct Init as(aa&k&n&o&Aa&Room&Data).
assert(Init:Ybcn w m)by(exists aa,k,n,o;auto).
destruct(Ylss start w v s m aa M B Arrays W Init Msg Aa Warm Rows)as(As&Layout&_).
exists aa;auto.
Qed.
End Qeb5.
Module Qeb6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qdg QFf Qh8 Qae QCU.
Import alignment.
Import QfC QnF QaaP QaP QaaN Qaaj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qdg QFf Qh8 Qae QCU.
Import alignment.
Import QfC QnF QaaP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QU QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qfc Qnr Qd0 QaL Qau Qkr.
Import Qgg Qa7 Qau QaL Qnr Qkr Qc6 QcL QTw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Lemma Ylsy {F}(s:state 64 F)tab cap keys nodes order pos next size lanes half:Y5z s tab keys nodes order size(8*lanes)cap pos next ->Ybcg s keys nodes order cap ->2<=cap ->0<w2n next<=cap+1 ->w2n next=2*w2n pos ->cap=2*half ->sourceBase<=w2n tab ->Ylf size ->1<=lanes ->exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybj s hp r.
Proof.
intros(Fresh&root&live&tag& [Route Link] &Before)(Ak&An&Ao&hp&Hp&Grow&Lim)Min Nx Two ->Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yq:=tab;Yav:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YKF;unfold Y0v,table_stride,Yc9;cbn[Yq Yav table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
right;exists pos,next;split;[split;[exact Fresh|exists root,live,tag;auto]|split;[lia|exact Two]].
Qed.
Lemma Ylsz {F}(s:state 64 F)tab keys nodes order size lanes half:fresh_layout s tab keys nodes order(n2w 0)size(8*lanes) (2*half) (n2w 1) ->Yej s tab ->Ybcg s keys nodes order(2*half) ->1<=half ->sourceBase<=w2n tab ->Ylf size ->1<=lanes ->exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybj s hp r.
Proof.
intros Fresh Empty(Ak&An&Ao&hp&Hp&Grow&Lim)Min Base Width Wide.
pose proof(proj1 Fresh)as((Header&Nodes&End) &KeyMin&KeyMax&_).
exists hp,{|Yq:=tab;Yav:=size;table_lanes:=lanes;table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=half|}|}.
split;[reflexivity|split;[exact Hp|split;[exact Lim|split;[lia|]]]].
split;[exact Base|split;[exact Width|split;[unfold table_stride;cbn[table_lanes];lia|]]].
apply YKF;unfold Y0v,table_stride,Yc9;cbn[Yq Yav table_lanes table_arrays_at array_keys array_nodes array_order array_half].
split;[lia|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact Grow|]]]]].
left;split;[exact(proj1 Fresh)|split;[exact(proj2 Fresh)|exact Empty]].
Qed.
Definition ready_table {F}(s:state 64 F)tab:=exists hp r,Yq r=tab/\Yn s hp/\w2n hp<=w2n Yy/\w2n tab<=w2n hp/\Ybj s hp r.
Lemma Ylt0 {F}(s:state 64 F)tab:sourceBase<=w2n tab ->Yd0n s tab ->ready_table s tab.
Proof.
intros Base(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even).
exact(Ylsy s tab cap keys nodes order pos next 20 3 half Link Back Min Nx Two Even Base ltac:(unfold Ylf;auto)ltac:(lia)).
Qed.
Lemma Ylt1 {F}(s:state 64 F)tab:sourceBase<=w2n tab ->storage_table_state s tab ->ready_table s tab.
Proof.
intros Base[(keys&nodes&order&Fresh&Empty&Back)|(cap&keys&nodes&order&pos&next&Link&Back&Min&Nx&_&Two&half&Even)].
- exact(Ylsz s tab keys nodes order 52 7 8 Fresh Empty Back ltac:(lia)Base ltac:(unfold Ylf;auto)ltac:(lia)).
- exact(Ylsy s tab cap keys nodes order pos next 52 7 half Link Back Min Nx Two Even Base ltac:(unfold Ylf;auto)ltac:(lia)).
Qed.
Lemma ready_heap {F}(s:state 64 F)tab:ready_table s tab ->has_heap s.
Proof. intros(hp&r&_&Hp&Lim&_);exists 0,hp;split;[exact Hp|lia]. Qed.
Lemma Ylt2 {F}(s:state 64 F)tab:sourceBase<=w2n tab ->ready_table s tab ->room s<=251658241.
Proof.
intros Base(hp&r&_&Hp&Lim&Le&_);rewrite(Yv7 s hp Hp Lim);unfold sourceBase in Base;change(w2n Yy)with 2952790016 in*;lia.
Qed.
  Definition insertion(name:varname)(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;e;Const(n2w 1)].
Lemma Ylt3 {F}(s:state 64 F)name e tab:mapped s ->Ya s name tab ->ready_table s tab ->YcR 12 s(insertion name e) (YF(insertion name e)+(Yo2+0)).
Proof.
intros M Aa(hp&r&Addr&Hp&Lim&_&Ready).
apply alive_call;[exact M| |reflexivity|intros;discriminate|intros;discriminate].
intros body ls rt(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval s)[Var Local name;e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Aa;rewrite Aa in Args.
destruct(eval s e)as[v|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
lazymatch goal with|- YcR _ ?x _ _=>set(en:=x)end.
refine(Ykbq 12 en hp r(panSem.Word(n2w 1))ltac:(lia)_(ex_intro _ 0(ex_intro _ hp(conj Hp(conj(N.le_0_l _)Lim))))eq_refl).
split;[exact M|split;[unfold Ya;rewrite Addr;reflexivity|split;[exact Hp|split;[exact Lim|exact(QWX.Yzp s en hp r eq_refl Ready)]]]].
Qed.
  Theorem Ylt4 {F} C g b(I:state 64 F ->N ->Prop)row fail: (forall s n v r u k,I s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->clock s<>0 ->evaluate(b,dec_clock s)=(r,u) ->r<>Some TimeOut ->source_work YF b(dec_clock s)=Some k ->match r with None|Some panSem.Continue=>k+C*room u<=row+C*room s/\exists m,m<n/\I u m|_=>k<=fail end) ->forall n s r t,I s n ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YF(While g b)s=Some k ->k<=YF(While g b)+(YF(While g b)+row)*n+fail+C*room s.
Proof.
intro Step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t J E Good k W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:Ck;[injection W as<-;lia|apply N.eqb_neq in Ck].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(Nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF b(dec_clock s))as[j Jw].
pose proof(Step _ _ _ _ _ _ J G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)Ck B Nt Jw)as Next.
rewrite<-YaW,Jw in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[injection W as<-;nia].
all:destruct Next as(Paid&m&Less&Inv);destruct(YaD YF(While g b)u)as[h H];pose proof(IH _ Less u _ _ Inv E Good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End Qeb6.
Module Qeb7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6 QaP Qaae Qaaf Qaai Qaaj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6 QaP Qaak Qaae Qaaj Qaaf Qeb0 Qb2e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6.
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
Import QG QJ QQ QaX QbE QU QN QT Qac Qfm Qaw Qaf.
Import Qae ProtectedGlobal.
Import Qa3D Qc4 Q4s Qbc QaZ Q98 Qy3 Q7K QjW QaG4 QaG6 Qeb1 QaG3 QaaP QCs Qeb0 Qeb3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 QaG4 Qac QaG6 QaP QaZ QU.
Import asm.
Import Q4s Qb2e.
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
Import QoT Qau Qa7 QaP QaN QJ Qab QQ Qac Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ Qaw QoT QMq QaV QSE Que.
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
Import QG QN QQ QaN QcU QJ Qab QoT Qaw Qac Qtm Q7A QHI QBQ Que Qun Qfg.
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
Import Qbs QaP Qdr QQ QG QN QJ Qaf Qae QaT Qau Qat Qab QU Qac ProtectedGlobal Qaw QT QaN QD1 QHG QiG SiteTracker QbJ Qb2l Qp8 QcF7 Qw9 Qlf Qb2e Qb2v QoT QbX QcGP QcGR QcGQ QQg Qyl QSD QcHh QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QbN QbE QgU Qfq QWH QiY Qbc Qro QaA Qap QaR.
Import QcGJ QaX Q5u Q4s QVQ Qb13 QcN QcO Qdq Qu7 Qfm QaO QdOj QdOk QdOm QaV QlF QdOn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6 QaP Qaae Qaaf Qaai Qaaj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI QG.
Import asm.
Import panLang.
Import Qaf QU QhK QaV QaN QaX QaO Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QbE QnV Qbc Qh8 Qae.
Import alignment.
Import QdM QfC Qy3 Q7K QCs Q8n QjW QaG3 Q98 Qac QaaU QaaP QaaW QaG4 QaG6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QU QaA QbY Qap QT QN QaO Qbe QdW Qfc Qo8 QJs QHK Qii QJi Qbu QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qfc Qnr Qau Qkr.
Import Qbu Qa7 Qau Qnr Qkr Qc6 QcL QTw Qeb4 Qeb5 QaaU Qaaj Qaak Qaaf QCs Qbe Qap QdOk QbXj QcGJ Qeaw Qeb6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi source_work.
  Example loops_same:QdOn.warm_loop=access_loop/\QdOn.YkqV=storage_loop/\QdOn.Y9F QdOn.warm_mark QdOn.warm_loop=YR9/\QdOn.Y9F QdOn.YkqQ QdOn.YkqV=Yd1N.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example bodies_same:Ybe1=Seq(insertion(strlit "aa")access_key)Ybct/\Yd1Q=Seq(insertion(strlit "ak")Yu4)Ybct.
Proof. vm_compute;split;reflexivity. Qed.
Definition round_fee:N:=60800.
Example keys_small:YF(insertion(strlit "aa")access_key)<=60/\YF(insertion(strlit "ak")Yu4)<=60.
Proof. vm_compute;split;discriminate. Qed.
Lemma Ylt5 {F}:@Yb9 F YF Ybct 20.
Proof.
assert(Q:exists n,Ydr(fun _=>None)Ybct=Some n/\n<=20)by(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]).
destruct Q as(n&Q&Le);intros z r t k Mz E Nt W.
pose proof(YeF(fun _=>None)ltac:(intros f ps p sh m _ X;discriminate X)Ybct n Q z r t k Mz E Nt W);lia.
Qed.
Lemma Ylt6 {F}(s:state 64 F)name e tab:YF(insertion name e)<=60 ->mapped s ->Ya s name tab ->ready_table s tab ->YcR 12 s(Seq(insertion name e)Ybct)round_fee.
Proof.
intros Small M Aa Ready.
refine(YjG 12 s _ _ _(Ykc 12 s _ _ _ 20(Ylt3 s name e tab M Aa Ready)_)_).
- intros u E Hu;pose proof(YI _ _ _ _ E M)as Mu;exact(Yst 12 u Ybct 20 eq_refl Mu Hu(fun r t k=>Ylt5 u r t k Mu)).
- unfold round_fee,Yo2;lia.
Qed.
Lemma below_count {F}(s:state 64 F)e j(n w:word 64):Ya s YvE(n2w j) ->eval s e=Some(ValWord n) ->j<=w2n n ->eval s(Cmp Less(Var Local YvE)e)=Some(ValWord w) ->w<>n2w 0 ->j<w2n n.
Proof.
intros I N0 J G Nz;destruct(N.eq_dec j(w2n n))as[->|Ne];[|lia];exfalso.
rewrite n2w_w2n in I;cbn[eval]in G;unfold Ya in I;rewrite I,N0 in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;contradiction.
Qed.
  Theorem Ylt7 {F} m i g b rest(start u s:state 64 F)q:YkqN m i(While g b)rest ->panSem.code start=Yi ->reached QG.entry_call start q u ->child_run q u(While g b)s ->q<>While g b ->rest<>While g b ->exists x,reached QG.entry_call start(Seq(Assign Local i(panLang.Const(n2w 0))) (Seq(While g b)rest))x/\s=set_var i(ValWord(n2w 0))x/\ evaluate(Assign Local i(panLang.Const(n2w 0)),x)=(None,s).
Proof.
intros((D&Only) &Par&Hit)C Ru Edge No Other.
pose proof(YkqO m u s q _ D(YJ _ _ C _ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _ C Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(inversion Edge;subst;[reflexivity|congruence]).
destruct(YkQ _ _ _ _ _ Par C Ru Hit)as(x&Rx&Step).
inversion Step as[| |? ? ? v Run| | | | | | |];subst;pose proof Run as Keep.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
exists x;split;[exact Rx|split;[reflexivity|exact Keep]].
Qed.
Lemma Ylt8 {F}(s:state 64 F)k(a b:word 64):Ya s k a ->Ya s k b ->a=b.
Proof. unfold Ya;intros A B;rewrite A in B;exact(f_equal(fun o:option(panSem.v 64)=>match o with Some(Val(Word w))=>w|_=>a end)B). Qed.
Section Warm.
Context(start:state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Definition Ylt9(s:St)(n:N):=exists(v:St)tab array c j,reached QG.entry_call start YR9 v/\Ya v(strlit "aa")tab/\ reached YR9 v access_loop s/\mapped s/\Ya s(strlit "aa")tab/\Yd0n s tab/\Ya s(strlit "al_addrs")array/\ Ya s(strlit "nal")c/\Ya s YvE(n2w j) /\j<=w2n(c+n2w 1)%w/\YO1 s tab array(w2n(c+n2w 1)%w) /\n=w2n(c+n2w 1)%w-j.
Lemma YltA(v:St)tab:reached QG.entry_call start YR9 v ->Ya v(strlit "aa")tab ->YbvX YR9 v tab.
Proof.
intros At Aa t Site;destruct(YbeA start v tab M Base At Aa t Site)as(hp&Hp&Floor&Lim).
exists hp;exact(conj Hp(conj Floor(conj Lim(Ybvb start v t hp M Base At Site Hp)))).
Qed.
Lemma YltB(s u:St)n w:Ylt9 s n ->eval s Ybe0=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Ybe1,dec_clock s)=(None,u) ->exists m,m<n/\Ylt9 u m.
Proof.
intros(v&tab&array&c&j&At&Av&Path&Ms&Aa&Layout&A&Nl&I&J&Bound& ->)G Nz Tick Iter.
assert(Lt:j<w2n(c+n2w 1)%w)by exact(below_count s _ j _ w I(Ybh s _ _ _ Nl)J G Nz).
pose proof(Ybvc start v tab M Base At Av)as Low.
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Body.
assert(Room:w2n(n2w 0:word 64)+176<=w2n tab)by(unfold sourceBase in Low;change(w2n(n2w 0:word 64))with 0;lia).
destruct(Yd10 YR9 v(dec_clock s)u tab(n2w 0)array _ j(YltA v tab At Av)Low Body Ms Aa Room Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&_).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
exists(w2n(c+n2w 1)%w-(j+1));split;[lia|].
exists v,tab,array,c,(j+1);split;[exact At|split;[exact Av|split;[exact Next|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact Au|split;[exact Lu|]]]]]].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "al_addrs")Ybe1 eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "nal")Ybe1 eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact Iu|split;[lia|split;[exact Bu|reflexivity]]].
Qed.
Hypothesis Arrays:Ybvq start.
Hypothesis Counts:Qeaw.row_counts start.
Lemma YltC(x:St):reached QG.entry_call start YR9 x ->evaluate(Assign Local(strlit "i")(panLang.Const(n2w 0)),x)=(None,set_var(strlit "i")(ValWord(n2w 0))x) ->exists n,n<=Qeaw.address_limit+1/\Ylt9(set_var(strlit "i")(ValWord(n2w 0))x)n.
Proof.
intros V Reset.
destruct(Qeaw.warm_count start Counts x ltac:(rewrite(proj1(proj2(proj2 loops_same)));exact V))as(c&Nl&Le).
destruct(YeO _ _ _ _ _ _ Ybvm(proj1 M)V)as(w&W&Warm).
pose proof(path_mapped _ _ _ _ M W)as Mw;pose proof(path_mapped _ _ _ _ M V)as Mx.
destruct(Ylsu start w M W)as(m&Msg).
pose proof(Ylsq start w m M Base W Msg)as Init.
pose proof Init as(tab&k0&n0&o0&Aa&Low&_).
destruct(Ybdz start M Base w tab W Aa)as(base&Ptr&Space).
destruct(Yd15 start w x m base tab M Base W Mw Init Aa Ptr Space Warm)as(keys&nodes&order&Au&L&_).
pose proof(Ybvn w x tab m base Mw Init Aa Ptr Space Warm(Ybvr start w m tab M Base Arrays W Init Msg Aa))as(array&c' &A&Nl' &Bound).
assert(c'=n2w c)by(unfold Ya in Nl,Nl';rewrite Nl in Nl';injection Nl' as<-;reflexivity);subst c'.
set(s:=set_var(strlit "i")(ValWord(n2w 0))x).
assert(Cnt:w2n(n2w c+n2w 1:word 64)%w<=Qeaw.address_limit+1).
{ rewrite word_add_n2w,w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|lia]. }
exists(w2n(n2w c+n2w 1:word 64)%w-0);split;[lia|].
exists x,tab,array,(n2w c),0;split;[exact V|split;[exact Au|split]].
- pose proof(proj1 access_commands)as Shape;rewrite Shape.
eapply reached_child;[eapply reached_child;[apply reached_root|apply(seq_right_run _ _ x s)]|apply seq_left_run].
exact Reset.
- split;[exact Mx|split;[unfold s;apply Yat;[discriminate|exact Au]|split;[exact(Yd0p x tab keys nodes order L)|]]].
split;[unfold s;apply Yat;[discriminate|exact A]|split;[unfold s;apply Yat;[discriminate|exact Nl]|split;[apply YaT|split;[lia|split;[exact Bound|reflexivity]]]]].
Qed.
Lemma YltD(s:St):reached QG.entry_call start access_loop s ->exists n,n<=Qeaw.address_limit+1/\Ylt9 s n.
Proof.
refine(Ykpr QG.entry_call start Ybe0 Ybe1(fun s=>exists n,n<=Qeaw.address_limit+1/\Ylt9 s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Ylt7 _ _ _ _ _ start u x q YkqW(proj1 M)R E No ltac:(vm_compute;discriminate))as(y&Ry& -> &Reset).
change(reached QG.entry_call start(QdOn.Y9F QdOn.warm_mark QdOn.warm_loop)y)in Ry.
rewrite(proj1(proj2(proj2 loops_same)))in Ry;exact(YltC y Ry Reset).
- intros x w t r _(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfQ _(proj2(proj2 access_commands))_ _ _ Run)]);subst r.
destruct(YltB x t n w I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
  Definition YltE:=YF access_loop+(YF access_loop+round_fee)*(Qeaw.address_limit+1)+12*251658241.
Theorem YltF fail:Yb0 QG.entry_call start Ybe1 fail ->Yb0 QG.entry_call start access_loop(YltE+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YltD s R)as(n&Le&I).
set(inv:=fun x m=>Ylt9 x m/\reached QG.entry_call start access_loop x).
assert(Bound:k<=YF access_loop+(YF access_loop+round_fee)*n+fail+12*room s).
{ refine(Ylt4 12 Ybe0 Ybe1 inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(v&tab&array&c&j&At&Av&Path&Mx&Aa&Layout&_).
pose proof(Ybvc start v tab M Base At Av)as Low.
pose proof(YfQ _(proj2(proj2 access_commands))_ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YcR 12(dec_clock x)Ybe1 round_fee).
{ rewrite(proj1 bodies_same);exact(Ylt6(dec_clock x) (strlit "aa")access_key tab(proj1 keys_small)Mx Aa(Ylt0(dec_clock x)tab Low Layout)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(YltB x u m w Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(v&tab&array&c&j&At&Av&_&_&_&Layout&_).
pose proof(Ybvc start v tab M Base At Av)as Low.
pose proof(Ylt2 s tab Low(Ylt0 s tab Low Layout))as Rs.
unfold YltE;nia.
Qed.
  Hypothesis Keys:Yek3 start.
Definition slot_state(s:St)(n:N):=exists tab array c j,sourceBase<=w2n tab/\(0<w2n c ->w2n array+52*w2n c+7<=w2n tab) /\mapped s/\Ya s(strlit "ak")tab/\storage_table_state s tab/\ Ya s(strlit "al_keys")array/\Ya s(strlit "nkeys")c/\Ya s YvE(n2w j) /\j<=w2n c/\n=w2n c-j.
Lemma YltG:ordinary_with_bytes Yd1Q=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slot_next(s u:St)n w:reached QG.entry_call start storage_loop s ->slot_state s n ->eval s storage_guard=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(Yd1Q,dec_clock s)=(None,u) ->exists m,m<n/\slot_state u m.
Proof.
intros Site(tab&array&c&j&Low&Bound&Ms&Ak&Table&A&Nl&I&J& ->)G Nz Tick Iter.
assert(Lt:j<w2n c)by exact(below_count s(Var Local(strlit "nkeys"))j c w I Nl J G Nz).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd1Y start(dec_clock s)u tab array(w2n c)j M Base At Ms Ak Low Table A I Lt(Bound ltac:(lia))Iter)as(AkU&IU&Layout&_).
exists(w2n c-(j+1));split;[lia|].
exists tab,array,c,(j+1);split;[exact Low|split;[exact Bound|split;[exact(YI _ _ _ _ Iter Ms)|split;[exact AkU|split;[right;exact Layout|]]]]].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "al_keys")Yd1Q eq_refl _ _ _ Iter Logic.I);exact A|].
split;[unfold Ya;rewrite(QaO.Ybf(strlit "nkeys")Yd1Q eq_refl _ _ _ Iter Logic.I);exact Nl|].
split;[exact IU|split;[lia|reflexivity]].
Qed.
Lemma YltH(u:St):reached QG.entry_call start Yd1N u ->exists n,n<=Qeaw.slot_room/\slot_state(set_var(strlit "i")(ValWord(n2w 0))u)n.
Proof.
intros U.
destruct(Qeaw.slots_count start Counts u ltac:(rewrite(proj2(proj2(proj2 loops_same)));exact U))as(c&Nl&Le).
destruct(YeO _ _ _ _ _ _ Ylsw(proj1 M)U)as(s&Site&Construct).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ M U)as Mu;pose proof(proj1 Ms)as C.
destruct(Ylsx start s M Base Arrays Site)as(aa&Aa&Table).
destruct(YeO _ _ _ _ _ _ Ylsm(proj1 M)Site)as(fields&At&Prefix).
destruct(Yek4 start fields M Base Keys At)as(keys&k&stop&Key&Nk&Limit&Hp&Room).
assert(Cast:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
destruct(Ylso fields s keys(n2w k)stop(path_mapped _ _ _ _ M At)Hp ltac:(rewrite Cast;exact Room)Key Nk Prefix)as(Ks&Ns&storage&H&Bound).
destruct(Yd1W start s Ybe2 M Base eq_refl Site)as(tab&Ht&Low&Top&Al).
assert(tab=storage)by(unfold Yn in H;rewrite Ht in H;injection H as<-;reflexivity);subst tab.
destruct(Yd1P s u aa storage Ms Ht Low Top Al Table Aa Construct)as(_&Ak&an&ao&ac&sk&sn&so&Fresh&Empty&Back&_).
assert(Ku:Ya u(strlit "al_keys")keys)by(unfold Ya;rewrite(YmY _ _ _ _(strlit "al_keys")s u Ylsw eq_refl C Construct);exact Ks).
assert(Nu:Ya u(strlit "nkeys")(n2w k))by(unfold Ya;rewrite(YmY _ _ _ _(strlit "nkeys")s u Ylsw eq_refl C Construct);exact Ns).
assert(Eq:(n2w k:word 64)=n2w c)by exact(Ylt8 u _ _ _ Nu Nl).
exists(w2n(n2w k:word 64)-0);split;[rewrite Eq,w2n_n2w,N.sub_0_r;eapply N.le_trans;[apply N.Div0.mod_le|exact Le]|].
exists storage,keys,(n2w k),0;split;[exact Low|split;[intros _;lia|split;[exact Mu|split;[apply Yat;[discriminate|exact Ak]|split;[left;exists sk,sn,so;exact(conj Fresh(conj Empty Back))|]]]]].
split;[apply Yat;[discriminate|exact Ku]|split;[apply Yat;[discriminate|exact Nu]|split;[apply YaT|split;[lia|reflexivity]]]].
Qed.
Lemma YltI(s:St):reached QG.entry_call start storage_loop s ->exists n,n<=Qeaw.slot_room/\slot_state s n.
Proof.
refine(Ykpr QG.entry_call start storage_guard Yd1Q(fun s=>exists n,n<=Qeaw.slot_room/\slot_state s n)_ _ _ s);[discriminate| |].
- intros q u x R E No;destruct(Qeaw.slots_entry start M q u x R E No)as(_&y&Ry& ->).
rewrite(proj2(proj2(proj2 loops_same)))in Ry;exact(YltH y Ry).
- intros x w t r Rx(n&Le&I)G Nz Tick Run Way.
assert(r=None)by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YfQ _ YltG _ _ _ Run)]);subst r.
destruct(slot_next x t n w Rx I G Nz Tick Run)as(m&Lt&Im);exists m;split;[lia|exact Im].
Qed.
Definition YltJ:=YF storage_loop+(YF storage_loop+round_fee)*Qeaw.slot_room+12*251658241.
Theorem YltK fail:Yb0 QG.entry_call start Yd1Q fail ->Yb0 QG.entry_call start storage_loop(YltJ+fail).
Proof.
intros Row s r t k R Ms E Nt W.
destruct(YltI s R)as(n&Le&I).
set(inv:=fun x m=>slot_state x m/\reached QG.entry_call start storage_loop x).
assert(Bound:k<=YF storage_loop+(YF storage_loop+round_fee)*n+fail+12*room s).
{ refine(Ylt4 12 storage_guard Yd1Q inv round_fee fail _ n s r t(conj I R)E Nt k W).
intros x m w q u h(Ix&Rx)G Nz Tick Run Good Work.
pose proof(reached_child _ _ _ _ _ _ Rx(while_body_run _ _ _ _ G Nz Tick))as Body.
pose proof Ix as(tab&array&c&j&Low&_&Mx&Ak&Table&_).
pose proof(YfQ _ YltG _ _ _ Run)as Flow.
assert(Once:h<=fail)by exact(Row _ _ _ _ Body Mx Run Good Work).
destruct q as[q|];[destruct q;try exact Once;contradiction|].
assert(Alive:YcR 12(dec_clock x)Yd1Q round_fee).
{ rewrite(proj2 bodies_same);exact(Ylt6(dec_clock x) (strlit "ak")Yu4 tab(proj2 keys_small)Mx Ak(Ylt1(dec_clock x)tab Low Table)). }
destruct(Alive None u h Run ltac:(discriminate)Work eq_refl)as(Paid&_).
split;[exact Paid|].
destruct(slot_next x u m w Rx Ix G Nz Tick Run)as(m' &Lt&Iu).
exists m';split;[exact Lt|split;[exact Iu|exact(reached_child _ _ _ _ _ _ Rx(while_next_run _ _ _ _ _ _ G Nz Tick Run(or_introl eq_refl)))]]. }
destruct I as(tab&array&c&j&Low&_&_&_&Table&_).
pose proof(Ylt2 s tab Low(Ylt1 s tab Low Table))as Rs.
unfold YltJ;nia.
Qed.
End Warm.
  Theorem YltL:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in Ybvq start/\Yek3 start).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE Ykpo))).
intros input ctxt s0 k(D&Facts&Rows0).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yab _ _ _ D)as B.
cbv zeta;set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yn8 u ->Yn u array ->YhmP u array).
{ intros u array Ru Hp;apply(Ykpp 2 start u array);refine(Rows0(YdX 2 u)array(Yju 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
apply(YgOD start M B).
- intros u array Ru Hp;destruct(Rows u array Ru Hp)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
exists n,be,key;repeat(split;[assumption|]);intro Pos;destruct(Data Pos)as(tx&records&Tx&In&_);exists tx,records;auto.
- intros u tx n Ru Tx Nal Pos Small.
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&_).
destruct(Rows u array Ru H)as(n' &be&key&Nal' &Small' &_&_&_&_&Data).
assert(n'=n)by(pose proof(f_equal w2n(Ylt8 u _ _ _ Nal' Nal))as Eq;change(dimword 64)with 18446744073709551616 in*;rewrite !w2n_n2w,!N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);exact Eq);subst n'.
destruct(Data Pos)as(tx' &records&Tx' &_&Field&Wide).
assert(tx'=tx)by(unfold Ya in Tx,Tx';rewrite Tx in Tx';injection Tx' as<-;reflexivity);subst tx'.
exact(conj Wide Field).
Qed.
Definition YltM:N:=Eval vm_compute in YltE.
Definition YltN:N:=Eval vm_compute in YltJ.
Example totals:YltE=YltM/\YltJ=YltN.
Proof. vm_compute;split;reflexivity. Qed.
Example rows_same:QdOn.warm_body=Ybe1/\QdOn.YkqU=Yd1Q.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YltO:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall row, (Yb0 QG.entry_call start QdOn.warm_body row ->Yb0 QG.entry_call start QdOn.warm_loop(YltM+row)) /\ (Yb0 QG.entry_call start QdOn.YkqU row ->Yb0 QG.entry_call start QdOn.YkqV(YltN+row))).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ Qeaw.covered_row_counts YltL)))).
intros input ctxt s0 k(D&Facts&Counts&Arrays&Keys);cbv zeta in*.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yab _ _ _ D)as B.
intro row;rewrite(proj1 rows_same),(proj2 rows_same),(proj1 loops_same),(proj1(proj2 loops_same)),<-(proj1 totals),<-(proj2 totals).
split;intro Row;[exact(YltF _ M B Arrays Counts row Row)|exact(YltK _ M B Arrays Counts Keys row Row)].
Qed.
End Qeb7.
Module Qeb8.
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
Import Qf4 QRZ QQI Qvs QaP Qae Qad QQ Qaa QaM QaH QZ QT QN Qbc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YltP {F}(s:state 64 F)l(P:footprint)n cap:=exists hp data,Yn s hp/\Ye4 s l data n cap/\0<cap/\n<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy/\forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\ (w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Theorem YltQ {F}(s z t:state 64 F)l P n cap key e rv value:mapped s ->YltP s l P n cap ->evaluate(Yh guestFn_lst_push,YMv s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->YltP t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M(hp&data&Heap&Words&Pos&Size&Header& (End&Limit) &Sep)Run.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B&Len&K).
assert(Protected:YcMs s l P).
{ apply(YdU3 s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_&Head&Buffer);apply(f_equal w2n)in Eq.
+rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off&In&Eq)|(Over&_)];destruct(Sep a A)as(Old&Head&_);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Protected z rv Run)as(slot&Value&Other).
destruct(Ye8W(YMv s l)z l hp n cap 8 rv M Heap Limit ltac:(lia)Size ltac:(lia)eq_refl eq_refl Len K Run)as(Frontier&Gain).
destruct(YdU4 s z l data hp n cap rv M Heap Limit Fit Size(conj B(conj Len K))Run)as(-> &New&Span).
set(base:=if n<?cap then data else hp)in*;set(capacity:=if n<?cap then cap else 2*cap)in*.
injection Value as<-.
intros writer Val Write.
destruct(YbS writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(_&_&Keep).
assert(Shape:0<capacity/\n+1<=capacity/\w2n l+24<=w2n base/\w2n base+8*capacity<=w2n(if n<?cap then hp else Yac hp(n2w(8*cap*2)))).
{ unfold base,capacity;destruct(n<?cap)eqn:Test; [apply N.ltb_lt in Test|apply N.ltb_ge in Test];repeat split;lia. }
destruct Shape as(Pos' &Size' &Head' &End').
assert(Index:w2n(base+n2w n*n2w 8)%w=w2n base+n*8)by(rewrite word_mul_n2w,Yo by(pose proof(w2n_lt(if n<?cap then hp else Yac hp(n2w(8*cap*2))));lia);reflexivity).
split.
- exists(if n<?cap then hp else Yac hp(n2w(8*cap*2))),base;split.
+unfold Yn;rewrite(proj2(Ybl _ _ _ _ Write));exact Frontier.
+split.
*destruct New as(B' &N' &K');unfold Ye4,Yj in*.
split;[|split];rewrite Keep;try assumption;intro Clash;apply(f_equal w2n)in Clash;rewrite Index,Yo in Clash by(pose proof(w2n_lt base);lia);lia.
*split;[exact Pos'|split;[exact Size'|split;[exact Head'|split;[lia|]]]].
intros a A;destruct(Sep a A)as(Old&HD&DB);unfold base,capacity;destruct(n<?cap);intuition lia.
- intros a A;destruct(Other a A)as(Away&Before);rewrite(Keep a Away);exact Before.
Qed.
End Qeb8.
Module Qeb9.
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
Import QN QT QU QZ Qa1 QmX Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaA Qap QbY.
Local Opaque source_work.
Theorem YltR {F}(s t:state 64 F)l data n cap esz rv:Ya s(strlit "l")l ->Ya s(strlit "esz")esz ->Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word n ->Yj s l 16=panSem.Word cap ->w2n n<w2n cap ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->forall k,source_work YF(Yh guestFn_lst_push)s=Some k ->k<=1000.
Proof.
intros List Size Data N Cap Room Run k W.
rewrite YaW in W.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YtG s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YtG one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")cap/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
assert(Low:(n<+cap)%w=true)by(apply WORD_LO;exact Room).
unfold Yh,guestFn_lst_push in W;cbn[work_layer panLang.body]in W;rewrite Read in W.
unfold one in ReadCap;unfold set_var in ReadCap;rewrite ReadCap in W.
lazymatch type of W with context[evaluate(If ?g ?a ?b,?u)]=>change u with entry in W end.
rewrite evaluate_eqn in W;cbn[evaluate_body eval]in W;rewrite Ne,Ce in W;cbn[ValWord word_cmp]in W;rewrite Low in W.
rewrite(evaluate_eqn panLang.Skip)in W;cbn[evaluate_body]in W.
rewrite Ne in W;cbn[ValWord]in W;rewrite Low in W;cbn[negb ValWord]in W.
repeat rewrite(proj2(bool_decide_spec _)eq_refl)in W.
cbn[negb]in W.
lazymatch type of W with context[evaluate(?p,?u)]=>destruct(evaluate(p,u))as[[rr|]tt]end;injection W as<-;vm_compute;discriminate.
Qed.
End Qeb9.
Module QebA.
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
Import QRQ QeN QJ SiteTracker QG QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaP QbX Qc4 Qgv QaN Qab QWS.
Import QSe Qvs.
Import QaK QcX QaB Qsy QaZ Qc8 QQc Qeb8 Qeb9 QaA Qap QbY.
Local Opaque source_work.
Lemma YltS {F}(s t:state 64 F)bo l(P:footprint)n cap k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YltP s l P n cap ->evaluate(Ywr,s)=(None,t) ->source_work YF Ywr s=Some k ->n<cap ->k<=1200.
Proof.
intros M Bo(Dom&Ptr)Live Run W Small.
pose proof(YHV _ _ _ _ _ _ _ Run)as Tick.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y13 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHV _ _ _ _ _ _ _ Run)]]. }
destruct(Ya1 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yug _ _ _ _ Store)as(v&Val).
destruct(Yhi _ _ _ Val)as[w ->].
destruct(YdTS false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMI s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YSM false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite YaW in W;unfold Ywr in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)Tick),Call in W.
rewrite Eq in Call,W.
destruct Live as(hp&data&H& (B&Len&K) &Pos&Size&Head& (End&Lim) &_).
assert(Fit:cap<dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
destruct(YaD YF(Yh guestFn_lst_push)(YMv s l))as(j&J).
pose proof(YltR(YMv s l)z l data(n2w n)(n2w cap)(n2w 8)rv eq_refl eq_refl B Len K ltac:(rewrite !w2n_n2w;repeat rewrite N.mod_small by lia;lia)Call j J)as Cost.
rewrite J in W.
assert(same:forall a m,Some(a:N)=Some m ->a=m)by congruence.
destruct(andb _ _)eqn:G;[|unfold YiW,Yog,QbP.YyJ in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end].
lazymatch type of W with context[source_work _ ?p ?st]=>destruct(YaD YF p st)as[h A];rewrite A in W;rewrite YaW in A;cbn[work_layer]in A;lazymatch type of A with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]last]eqn:Ex end;unfold YiW,Yog,QbP.YyJ in A;cbn[option_map]in A;apply same in A;rewrite<-A in W;unfold YiW,Yog,QbP.YyJ in W;cbn[option_map]in W;apply same in W;rewrite<-W;match goal with|- ?a+(j+?b)<=_=>let x:=eval vm_compute in a in let y:=eval vm_compute in b in change(x+(j+y)<=1200);lia end end.
Qed.
End QebA.
Module QebB.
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
Import QeN QJ SiteTracker QG QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QaP QbX Qc4 Qgv QaN Qab QWS.
Import QSe.
Import QaK QcX QaB Qsy QaZ Qc8 QbB QQc Qeb8.
Theorem YltT {F}(s t:state 64 F)bo l(P:footprint)n cap:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YltP s l P n cap ->evaluate(Ywr,s)=(None,t) ->YltP t l P(n+1) (if n<?cap then cap else 2*cap) /\forall a,P a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run.
destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y13 false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YHV _ _ _ _ _ _ _ Run)]]. }
destruct(Ya1 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yug _ _ _ _ Store)as(v&Val).
destruct(Yhi _ _ _ Val)as[w ->].
destruct(YdTS false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMI s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YSM false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YltQ s z mid l P n cap(YJe false)(Y8m false)rv w M Live Call Val Store)as After.
destruct(YcZ _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
End QebB.
Module QebC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QsF QBL QB1 QDW QEM QdJC QdJB.
Import QoU QdIn IRBackCapDecoderItems QdIp QdJQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QrR QcJV QdJR QdOl Qyh Qeaz QQc Qbe.
Definition YltU:N:=Eval vm_compute in match Ydr YkZx Ywr with Some k=>k|None=>0 end.
Print YltU.
Lemma YltV F:@Yb9 F YF Ywr YltU.
Proof. exact(YeF _(sharp_sound F)Ywr YltU ltac:(vm_compute;reflexivity)). Qed.
End QebC.
Module QebD.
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
Import QeN QJ SiteTracker QQ QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QZ Qgs Qag QaP QbX Qc4 Qgv QaN Qab QWS.
Import QaK QQc QLz Qeb8 QaA Qap QbY.
Local Opaque source_work.
Import QebA QebB QebC QdKN Qko.
Definition YltW n cap:=1300*(400000000-n)+3825909825802*(64-N.log2 cap).
Definition YltX:N:=250000000000000.
Lemma vector_cap {F}(s:state 64 F)l P n c:YltP s l P n c ->0<c/\n<=c/\c<400000000/\N.log2 c<64.
Proof.
intros(h&data&_&_&Pos&Size&_&End&_).
change(w2n Yy)with 2952790016 in End.
repeat split;try lia;apply N.log2_lt_pow2;[lia|change(2^64)with 18446744073709551616;lia].
Qed.
Theorem YltY {F}(s t:state 64 F)bo l(P:footprint)r k:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDa s l P ->evaluate(Ytt,s)=(r,t) ->r<>Some TimeOut ->source_work YF Ytt s=Some k ->k<=YltX.
Proof.
intros M Bo Cell Slot(hp&data&n&c&V)Run NT W.
set(I:=fun(u:state 64 F)(v:N)=>exists i d,mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 l/\YltP u l P i d/\v=YltW i d).
assert(Init:I s(YltW n c)).
{ exists n,c;refine(conj M(conj Bo(conj Slot _)));split;[exists hp,data;exact V|reflexivity]. }
unfold Ytt in Run,W.
enough(B:k<=4+YltU+YltW n c)by(unfold YltX,YltU,YltW in*;lia).
refine(YkcP YF _ Ywr I YltU _(YltW n c)s r t Init Run NT k W).
intros x m v out z(i&d&Mx&Bx&S&Live& ->)G NZ Tick E Good j J.
pose proof(YltV F(dec_clock x)_ _ _ Mx E Good J)as Cost.
destruct out as[res|];[destruct res;try lia;exfalso;exact(YEU Ywr eq_refl _ _ E)|].
destruct(YltT(dec_clock x)z bo l P i d Mx Bx S Live E)as(New&Kept).
exists(YltW(i+1) (if i<?d then d else 2*d)).
assert(Next:I z(YltW(i+1) (if i<?d then d else 2*d))).
{ exists(i+1),(if i<?d then d else 2*d).
split;[exact(YI _ _ _ _ E Mx)|split].
- rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock x) (proj1 Mx) (eq_refl:keeps_key(strlit "bo")YnT Ywr=true)_ _ E);exact Bx.
- split;[split|split].
+rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 S).
+unfold Yj;rewrite Kept by exact Cell;exact(proj2 S).
+exact New.
+reflexivity. }
change(YF(While(panLang.Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "nl")))Ywr))with 4.
destruct(vector_cap _ _ _ _ _ Live)as(Pos&Le&Top&Bits).
split;[|split;[exact Next|]].
all:unfold YltW,YltU in*;destruct(i<?d)eqn:Cmp;[apply N.ltb_lt in Cmp;pose proof(YltS(dec_clock x)z bo l P i d j Mx Bx S Live E J Cmp);lia|rewrite N.log2_double by lia;lia].
Qed.
End QebD.
Module QebE.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ QMq QaV QSE Que.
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
Import QG QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QQ QG QJ Qaf QaT Qau Qat Qab QU ProtectedGlobal QT QaN QD1 Qc7 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QbN QgU Qfq QWH QiY Qbc Qro QaR.
Import QaX Q5u QbXr Q4s Q4J QVQ Qb13 QUL Q2W QdOj QdOk QdOm QaV QcB QlF QdOn.
Open Scope N_scope.
Import Qeaw Q8V Q4J QdPU.
Definition YltZ(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Dec x _ _ _)=>bool_decide(x=strlit "acc") &&bool_decide(n=strlit "nal")|_=>false end.
Definition Ylta:=Seq YVo YvF.
Definition Yltb:=Dec(strlit "i")One(panLang.Const(n2w 0))Ylta.
Lemma Yltc: (forallb(Yrh YltZ Ymm)(functions guestAst)=true/\YeI(Yjr YltZ)QG.entry_call=[Ylta;YVo]) /\ YqB(heads YltZ)Yltb/\YltZ YVo=true/\YeI YltZ QG.entry_call=[YVo].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yltd:YkqI(heads YltZ)Ylta YEd Yn8/\ spine_slot(heads YltZ) (strlit "nal")YY1=true/\heads YltZ Yn8=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma Ylte q u s:reached QG.entry_call start q u ->child_run q u YVo s ->q<>YVo ->Ya s(strlit "i") (n2w 0) /\exists n,Ya s(strlit "nal")(n2w n) /\n<=address_limit.
Proof.
intros Ru Edge No.
destruct Yltc as((D&Only) &Par&Hit&_).
pose proof(YkqO YltZ u s q _ D(YJ _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold Ylta in Edge;inversion Edge;subst;reflexivity).
destruct Yltd as(A&B&C);split;[|exact(proj1 Counts _ _ u A B C Ru)].
destruct(YkQ _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
unfold Yltb in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;apply YaT.
Qed.
Theorem Yltf row:Yb0 QG.entry_call start YJx row ->Yb0 QG.entry_call start YVo(scan_cost(below(strlit "i")YkqS)YJx row address_limit).
Proof.
change YVo with(While(below(strlit "i")YkqS)YJx).
apply Ykps;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nal")YJx st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(Ylte q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists(n2w n);split;[exact H|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|exact Le].
Qed.
End Loops.
End QebE.
Module QebF.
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
Import QN QT QU QQ QaP QaH Qaa QhS Qeg Qbc QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec Qof.
Import alignment.
Import QgU QaN Qdu Qhi Qam Qc8 QaZ QbB Qfy QT3 Qbu Qap Qbe.
Definition dst:=YdJP(strlit "stable_lp").
Lemma destination {F} (s t:state 64 F):evaluate(YdJQ,s)=(None,t) ->exists data i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i).
Proof.
unfold YdJQ;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(YdJP(strlit "stable_lp")))as[[[a]| |]|]eqn:A;try discriminate.
intro E;clear E;unfold YdJP in A;cbn[eval extra.OPT_MMAP]in A.
destruct(FLOOKUP(locals s)(strlit "stable_lp"))as[[[d]| |]|]eqn:D;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);rewrite n2w_w2n;split;assumption.
Qed.
Import Qko QaV QG.
Definition remaining {F}(s:state 64 F):N:=match eval s dst with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(YdJS,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(Ya1 _ _ _ _ Run)as(u&Put&Step).
destruct(destination _ _ Put)as(data&i&D&I).
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Yhi _ _ _ V)as[w ->].
destruct(YbS _ _ _ _ _ _(YdJV s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YCt in Domain as(_&Limit).
destruct(YcZ _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybh _ _ _ _ Iu)in A;injection A as<-.
unfold remaining,dst;rewrite(YdJV s _ data i D I).
erewrite(YdJV _ _ data(i+1)).
- replace((i+1)*8)with(i*8+8)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC.
change heapEnd with 33806089704 in Limit.
cbn[ValWord]. rewrite Yo by(change(dimword 64)with 18446744073709551616;lia). lia.
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D].
- rewrite<-word_add_n2w;apply YaT.
Qed.
Definition row_fee:=Eval vm_compute in match Ydr(fun _=>None)YdJS with Some n=>n|None=>0 end.
Lemma Yltg {F}:@Yb9 F YF YdJS row_fee.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylth:N:=YF YdJT+(YF YdJT+row_fee)*33806089705.
Lemma Ylti {F}:@Yb9 F YF YdJT Ylth.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s dst)as[[[a]| |]|];lia).
unfold YdJT in Run,W.
refine(N.le_trans _ _ _(YnU YF _ YdJS(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Yltg(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x dst)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEU YdJS eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Yltj(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(Store _ _)_)=>bool_decide(n=strlit "nl")|_=>false end.
Lemma stable_origin:YeI Yltj QG.entry_call=[YdJT].
Proof. vm_compute;reflexivity. Qed.
Print Ylth.
End QebF.
Module QebG.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qtm Qmi QzZ QMq QaV QSE Que.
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
Import QG QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QQ QG QJ QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro Qap QaR.
Import QaX Q5u Q4J QVQ Qb13 QaV QlF QdOj QdOn QdOo QdOm QdOr QGY Q8g QcL QdOq QdPH QkB Qgr QbX Qbe QdPU Qeaw Qeaz.
Import ListNotations. Open Scope N_scope.
Definition copy_price:N:=Eval vm_compute in scan_cost(below(strlit "i")YkqS)YZE copy_row address_limit.
Definition warm_price:N:=Eval vm_compute in Qeb7.YltM+warm_row.
Definition slots_price:N:=Eval vm_compute in Qeb7.YltN+YktX.
Print warm_price.
Print slots_price.
Import QebD QQc Qbu Qap QJ QebE Q4J.
Definition Yltk:=Eval vm_compute in match Ydr(fun _=>None)YJx with Some n=>n|None=>0 end.
Lemma Yltl:Ydr(fun _=>None)YJx=Some Yltk.
Proof. vm_compute;reflexivity. Qed.
Lemma Yltm {F}:@Yb9 F YF YJx Yltk.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact Yltl]. Qed.
Definition Yltn:=Eval vm_compute in scan_cost(below(strlit "i")YkqS)YJx Yltk address_limit.
Import QebF.
Definition tx_loops:=[(Yltj,Ylth);(YltZ,Yltn);(copy_mark,Qeax.Ylsa);(inner_mark,YkqD);(Ykqg,YktY);(warm_mark,warm_price);(YkqQ,slots_price);(log_mark,YltX);(Ykqi,YktZ)].
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque YiL Yrj message_rows row_table row_price YIt YeI tx_loops copy_price warm_price slots_price YktY YktZ.
Theorem tx_loops_ok(Warm:forall row, (Yb0 QG.entry_call start QdOn.warm_body row ->Yb0 QG.entry_call start QdOn.warm_loop(Qeb7.YltM+row)) /\ (Yb0 QG.entry_call start QdOn.YkqU row ->Yb0 QG.entry_call start QdOn.YkqV(Qeb7.YltN+row))):row_counts start ->Ykqq start YktT ->List.Forall(Ya9 QG.entry_call start)Yrj ->Yb0 QG.entry_call start Ytt YltX ->YksE QG.entry_call start tx_loops.
Proof.
intros Counts Dels G Log;pose proof(Yz1 QG.entry_call start Yrj G)as E.
destruct Yktf as(R1&R2&R3&R4&R5);destruct Yktg as(S1&S2&S3&S4&S5&S6&S7).
assert(Inner:YksE QG.entry_call start YktW).
{ apply List.Forall_cons;[|apply List.Forall_nil];exact(Yktq start _ _ _(proj1 M)S1(YdP _ _ _ _(YkqG _))). }
assert(Empty:YksE QG.entry_call start[])by apply List.Forall_nil.
pose proof(YSQ QG.entry_call start YktW _ E Inner _ _(some_value _ _ R1))as B1.
pose proof(YSQ QG.entry_call start[]_ E Empty _ _(some_value _ _ R2))as B2.
pose proof(YSQ QG.entry_call start[]_ E Empty _ _(some_value _ _ R3))as B3.
pose proof(YSQ QG.entry_call start[]_ E Empty _ _(some_value _ _ R4))as B4.
pose proof(YSQ QG.entry_call start[]_ E Empty _ _(some_value _ _ R5))as B5.
Local Transparent tx_loops.
unfold tx_loops.
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)stable_origin(YdP _ _ _ _ Ylti))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M) (proj2(proj2(proj2 Yltc))) (Yltf start M Counts _(YdP _ _ _ _ Yltm)))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S3(Qeay.Ylsf start M Counts))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S1(YdP _ _ _ _(YkqG _)))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S6(Ykqp start M _ B4))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S4(proj1(Warm warm_row)B2))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S5(proj2(Warm YktX)B3))|].
apply List.Forall_cons;[exact(Yktq start _ _ _(proj1 M)S2 Log)|].
apply List.Forall_cons;[|apply List.Forall_nil].
refine(Yktq start _ _ _(proj1 M)S7(Ykqr start M YktT _ _ Dels B5));vm_compute;reflexivity.
Qed.
Local Opaque tx_loops.
End Transaction.
End QebG.
Module QebH.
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
Import QaA Qgs Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC QaK Qa7 Qw9 QiG QzE Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QZz QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu QbBM QahO Qagm ProtectedGlobal Qcrw QZ Qag Qan QbO Qac Qb0 Qar Qae Q5h QcmM QcmK QaT Ql9 Qat Qau Qha QnN QccS Qab QZQ QbE Qbo QOs Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS Qku Qcrc Q6e Qcrd Qd0f.
Import QN QT QG QQ QJ Qai QaN Qav Qa4 Qkg QEB Q6d Qcqp.
Import Basic HostMemory.
Import Qgr IRBackCapBuilderShift.
Import QdOs QdOt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qcra Qau.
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
Import QZ QT Qag Qan QQ QbO Qac Qai QJ Qb0 QnN QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QaN QcmM QcmK QaT Ql9 Qat Qau Qha QnN QccS Qab QZQ Qav QbE Qbo QOs.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Qcr2 Qcrb Q6W QQc QcmS QaN Qku.
Import Q1o Qcqz Q9S Qcrc QWx Qau.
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
Import QZ QT Qag Qan QQ QbO Qac Qai QJ Qb0 QnN QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5h Qa4 Qkg QcmM QcmK QaT Ql9 Qat Qau Qha QnN QccS QZQ QvH QaP Qbo QaK.
Import Q8e Qcqa QMr Q86 QMa Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1d QbnH Qcqf.
Import Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Qab Qav QOs QQc QSK QWx QYu QeN QaN Qku QZX QLz QcmX Qc4 Qcr2 Qcr3.
Import QdPQ QdPR Qkg QdP7 QdOt.
Import Qcra.
  Import Q14 Q9S Q0m QQc QLz QaA QbY QZX Qko.
Local Opaque source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yus bs tx msg fence first).
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(YyI bo rcs j).
Local Abbreviation Inv0:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhx:=(Yhx bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKE O item bs arr tx msg Yhx.
Hypothesis Facts:YjDj O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhx a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhx a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDa s l P ->reached Ytt s q u ->YRJ q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yao u bo 40 l/\YDa u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya4 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold Ytt in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya4 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YRJ outside_transaction q1=true).
{ unfold Ywr in E1;inversion E1;subst;[eapply YeL;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaS _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(Ywr,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfCy(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_ _ New Next eq_refl); [rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")YnT Ywr=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yj in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(Ywr,_)=(Some panSem.Continue,_) |- _=>exact(YEU Ywr eq_refl _ _ H)end.
Qed.
Lemma Ylto z hp u:Inv0 z ->reached Yb3 caller receipt_rows z ->Yn z hp ->reached receipt_rows z Ywr u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDa u raw Q.
Proof.
intros Inv At H Inside.
pose proof(path_mapped _ _ _ _ Mc At)as Mz.
destruct raw_loop_receipt_path as(_&No).
destruct(Ya4 _ _ _ _ Inside)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
unfold receipt_rows in Edge;inversion Edge;subst;try rename v into z.
2:{ exfalso;pose proof(YaS _ _(proj1 raw_push_closed)_ _ _ _(YfB _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off. }
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Yde z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb3 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjCu Yb3 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhx b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Yde z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhx raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhx rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhx stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhx sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YZI O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjCk O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YOI O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
exists P1;split;[exact Slot40|].
exact(raw_push_vector z u _ raw P1 Mz Bz Slot40 Slot1 Live1 Next eq_refl).
Qed.
End Vectors.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yn9 O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhx bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd0 caller.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis Pairs:YB QG.entry_call start lower.
Hypothesis World:Ya5 start ws.
Hypothesis Layout:YqG O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPB O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Ends:forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower<=clock t.
Local Abbreviation Query:=(QdOs.prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D Root U Pairs World Layout Ends).
Local Abbreviation Writers:=(QdOs.prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller D M0 Base Root U Pairs World Layout Ends).
Local Abbreviation Before:=(YGj O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Lemma row_at u:reached Yb3 caller Ywr u ->exists Q:footprint,Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDa u raw Q.
Proof.
intro At;pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(Y5d YtH YRJ outside_transaction(proj1 raw_push_closed)_ _(proj1 raw_loop_receipt_path)caller u Ywr(proj1 Mc)At eq_refl)as(z&Path&Inside).
pose proof Storage as St.
pose proof(YjFp O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller Storage)as Free.
destruct Storage as(Scr&_&Early0&_).
assert(B:Before z).
{ refine(YktC YWk before_leaf YtH YY4 Yb3 caller Before(proj1 Mc) (YjCy O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j) (YjD0 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Root be0 rcs skey fee j Free Early0) (YjD2 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)start caller M0 Base Root Scr Query be0 rcs skey fee j Free Early0)Yb3 receipt_rows z caller Path(proj1(proj2(proj2 before_checks)))(reached_root _ _)_).
exact(YjD4 O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P). }
destruct St as(_&Fre&_&Rows&_).
destruct(YjCm O ws item bs pl rows n bo arr tx log buf msg fence first _ caller z(proj1 B))as(hp&H&_).
exact(Ylto O ws item bs pl rows n bo arr tx log buf msg fence first Layout(proj1 World)caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Fre Rows z hp u B(cut_path_reaches _ _ _ _ _ Path)H Inside).
Qed.
End Exit.
End QebH.
Module QebI.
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
Import QaA Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC QaK Qa7 Qw9 QiG QzE Q1Q Qtm QVF QDb Qns Qqx Qmi Qrv QzZ Qsf QuX Qm9 QXZ QMq QrH QOk QPq QI2 QIC Qd0e Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qbp Qdu QbBM QahO ProtectedGlobal Qcrw QbO Qac QcmM QcmK QaT Qat Qau Qha QccS Qab QZQ QbE Qbo QOs Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qcqf QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqx Qcqy Qcqz Qcr0 Q9S Q6W QcmS Qku Qcrc Q6e Qcrd Qd0f.
Import QN QT QG QQ QJ QY Qah Qaw QcH Qb6 Qai QaN QaV Qav QAY Qa4 Qkg Qbt QbV Q6d Qaf Qcqp.
Import Basic HostMemory.
Import QcN QcO Qgr QxI Qdq Qfe IRBackCapBuilderShift.
Import QdOs QdOt QdPP QdP7 Q6W QdPQ QdPR QdPS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QebH QebD QQc Q0m QdPU Qkg QaA QbY QWx Qbp QAY Qku QOs Qav QaP QaK QLz.
Definition Yltp:=match enclosing_on_spine YtH YRJ YktB Yd0 with Some p=>p|None=>panLang.Skip end.
Definition Yltq:=match Yltp with Seq _ q=>q|_=>panLang.Skip end.
Example YlOK:enclosing_on_spine YtH YRJ YktB Yd0=Some Yltp/\ spine_clear YJt YtH Yd0=true/\ Yltp=Seq Ytt Yltq/\excludes_site YRJ YktB Yltq=true/\ forallb(YaG YRJ YktB)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example region_owned:forallb(fun item=>owned after_message YRJ(fst(snd(snd item))))(functions guestAst)=true/\ owned after_message YRJ QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Example continuation_sites:YeI after_message QG.entry_call=[Yd0].
Proof. vm_compute;reflexivity. Qed.
Theorem region_caller(start u:S):mapped start ->reached QG.entry_call start Ywr u ->exists caller,reached QG.entry_call start Yd0 caller/\reached Yd0 caller Ywr u.
Proof.
intros M At;destruct(Ykt3 after_message YRJ(proj1 region_owned)_ start _ u(proj1 M)(proj2 region_owned)At(eq_refl:YRJ Ywr=true))as(o&x&O&Ro&Inside).
pose proof(Yc3 after_message QG.entry_call start x o(proj1 M)Ro O)as Found.
rewrite continuation_sites in Found;destruct Found as[<-|[]].
exists x;split;assumption.
Qed.
Lemma Yltr(caller u:S):mapped caller ->reached Yd0 caller Ywr u ->reached Yb3 caller Ywr u.
Proof.
intros M A;destruct YlOK as(L&Clear&B&Off&Cl).
destruct(Y5d YtH YRJ YktB Cl _ _ L caller u Ywr(proj1 M)A eq_refl)as(w&Path&Inside).
pose proof(YktI YJt YtH _ w _ caller Path Clear eq_refl)as P1.
apply(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ P1)).
rewrite B in Inside|-*. cbn[before_mark YJt].
destruct(Ya4 _ _ _ _ Inside)as[(X&_)|(p&x&Edge&Rest)];[discriminate X|].
inversion Edge;subst.
- eapply reached_trans;[eapply reached_child;[apply reached_root|constructor]|exact Rest].
- exfalso;pose proof(YaS _ _ Cl Yltq x Ywr u(YfB _ _ _ _(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))Edge)Off Rest)as Bad;change(true=false)in Bad;discriminate.
Qed.
Theorem Ylts input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p s r t,reached QG.entry_call start p s ->evaluate(p,s)=(r,t) ->lower+14<=clock t) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkrZ start lower ->forall u,reached QG.entry_call start Ywr u ->exists bo raw(Q:footprint),Q(bo+n2w 40)%w/\ FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 raw/\ YDa u raw Q.
Proof.
intros D start Ends U P Packets u Atu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(region_caller start u M Atu)as(caller&At&Inside).
destruct(Ykrv start caller M At)as(site&ls&ret&out&Rs&Enter&Run&Eq).
assert(In0:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Rs|eapply bound_run;exact Enter]).
assert(Out:Ya caller(strlit "out")out)by(rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|now destruct Ne]).
pose proof(Ends _ _ _ _ In0 Run)as Time.
pose proof At as At1;rewrite Eq in At1.
destruct(Packets site ls ret out Rs Enter Run At1 ltac:(lia))as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&o&del&World&Layout&Storage&Pk&_&_) &_&_).
rewrite<-Eq in Storage,Pk.
exists bo,raw.
refine(row_at O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc o del input ctxt s0 k(lower+1)caller D M Base At U P World Layout Storage Pk _ u(Yltr caller u(path_mapped _ _ _ _ M At)Inside)).
intros p s r t A E;pose proof(Ends p s r t A E);lia.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem Yltt:Yjq Ytt YltX.
Proof.
refine(YkjK 14 _ _ _).
- refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE YeR))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
pose proof(Ylts input ctxt s0 k 0 D(fun p s r t A E=>YkjL 14 s0 k p s r t Late A E)U1 P1(Ykrb input ctxt s0 k D Meter Runs 0(N.le_0_l _)U1 P1))as V.
intros s r t j At Ms Run NT W.
pose proof W as J. unfold Ytt in J;rewrite YaW in J;cbn[work_layer]in J;unfold Yan in J.
match type of J with context[eval s ?g]=>destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G end;try solve[injection J as<-;vm_compute;discriminate].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in J;[injection J as<-;vm_compute;discriminate|].
destruct(clock s=?0)eqn:C;[injection J as<-;vm_compute;discriminate|].
apply N.eqb_neq in C.
assert(NZ:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(V(dec_clock s)(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G NZ C)))as(bo&raw&Q&Slot&Bo&L&Vec).
exact(YltY s t bo raw Q r j Ms Bo Slot L Vec Run NT W).
Qed.
End Facts.
End QebI.
Module QebJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qgl Qe7 QiW QfA QcN QcO Qgr Qwh Qzn Qxd QX9 Q6P Q0x.
Open Scope N_scope.
Import QcU QdJ6.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YEG Yte Yih.
Import QdQq QdQr QdQp QdIm QdIa QdQm.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdQt Qab.
Import QdR6 QdR7 QdR9 QdFz QdFn QdEo QU1 Qac SiteTracker.
Import QhM QcK Qdq.
Import FrameIterationWork Qa5 Q0M QdRA QdRB.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QdRC QdRF QaI Qxe QdRH QdRV QdRY Qdn1 Qdn8 QdnA QdnB QdnE QdnI Qdn7 QdUC QdnF.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem Yltu:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Ybn _ _ _(Yae _ _ YcE Yl5K)).
intros input ctxt s0 k((M&_) &A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Ybn _ _ _(Yae _ _(Yae _ _ YcE YlVb) (Yae _ _ YlVc(Yae _ _ covered_creation_finish(Yae _ _ Depth(Yae _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M&_) &Driver) &V&F&D&N&C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _ Call(Yae _ _ live_writer(Yae _ _(YlVY false)(Yae _ _ YlVa(YlVY true))))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
Qed.
End QebJ.
Module QebK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QaO QJ QU QN.
Import Ast.
Import QT QaO Qa3D.
Import list.
Import Qa6H QaR QQ Qap QaA.
Import finite_map.
Import QN QT QU Qb5 QQ QJ Qap QaO Q0y QaFm Qab QaA QaR.
Import FunctionalExtensionality.
Import Qbu Qyf Qbe QdIt QbY QaA.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QdM QU Qcr6 Qcr7 Qmz QmU Qcr5 QdIu Qb9J Qbv.
Local Abbreviation Yb0l:=(Cmp asm.Less(Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match Ydr(fun _=>None)YjEA with Some n=>n|None=>0 end.
Lemma prefix_round_checked:Ydr(fun _=>None)YjEA=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@Yb9 F YF YjEA prefix_round.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(YjEA,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(YfQ YjEA eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F)i:Ya s(strlit "i")i ->evaluate(YjEA,s)=(None,u) ->Ya u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(Yas1(strlit "i")YjEA 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qlf.
Definition Yltv {F} bound(s:state 64 F) (m:N):=mapped s/\exists i n,Ya s(strlit "i")i/\Ya s(strlit "n")n/\w2n n<=bound/\w2n i<=w2n n/\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound(s:state 64 F)n:mapped s ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->Qb5.Ybr s(While Yb0l YjEA) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:Yltv bound s(w2n n-w2n(n2w 0:word 64)))by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64))with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _(YnU YF Yb0l YjEA(Yltv bound)prefix_round _ _ _ _ _ S0 E NT k W)_).
- intros a m v res u(Ma&i&x&Ai&An&Bx&Ix& ->)G Nz Pos Run Ok.
pose proof(YeiO a(Var Local(strlit "i")) (Var Local(strlit "n"))i x Ai An)as D.
pose proof(YeiM(w2n i)(w2n x)ltac:(lia)ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as<-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work(dec_clock a)res u j(Ma:mapped(dec_clock a))Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64))with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(YI _ _ _ _ Run(Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step(dec_clock a)u i Ai Run)|split;[|repeat split;lia]].
unfold Ya;rewrite(Ybf(strlit "n")YjEA eq_refl(dec_clock a)u _ Run I);exact An.
- change(YF(While Yb0l YjEA))with 4;change(w2n(n2w 0:word 64))with 0;nia.
Qed.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->Qb5.Ybr(set_var k v s)q n) ->Qb5.Ybr s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(YpU k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Definition Yltw:N:=200000000000.
Theorem YhwP {F}(s:state 64 F)logs:mapped s ->Ya s(strlit "logs")logs ->Ylc s logs<=4294967296 ->Qb5.Ybr s(Yh guestFn_logs_encoded_bound)Yltw.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(Qb9J.loaded_word _ _ _ _ _(Ybh s _ _(n2w 8)L)(Qbv.loaded_word _ _)Nread)as NE.
change(n=ValWord(Y8(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as<-.
refine(YyC _ _ _ _ 5 _ _).
+refine(prefix_scan_work 4294967296 _(Y8(memory s)logs 8)_ _ _ Small(N.le_refl _)).
*exact M.
*unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+intros w _ a b j _ _ J;rewrite YaW in J;cbn[work_layer]in J;injection J as<-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma Yltx {F} key sh f args tail a b(s:state 64 F)vs:extra.OPT_MMAP(eval s)args=Some vs -> (forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->Qb5.Ybr(set_locals ls(dec_clock s))p a/\ forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qb5.Ybr(set_locals(locals s|+(key,v))u)tail b) ->Qb5.Ybr s(DecCall key sh f args tail) (YF(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs)as[[p[ls rt]]|];[|injection W as<-;lia].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[res u]eqn:R.
assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaD YF p(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Paid res u j R ok J)as body_bound.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaD YF tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(Cont _ _ eq_refl o final z T good H)end.
injection W as<-;lia.
Qed.
End QebK.
Module QebL.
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
Import QaA Qap Qc4 QVQ QaR QaX Q5u QbX QHG QUp Qhl Qj0 QBb QaI Qao Qfp QqC Qa7 Qw9 QiG Q1Q Qtm Qmi QzZ QMq Qars QaP QhS Qeg Qms Qhi Qgq Qaec Qof QgU Qdu QbBM QahO ProtectedGlobal QAs Qcrw QbO Qac QaT Qat Qau Qha QnN Qab QZQ Q8e Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QU Qcqg Qcqh Qcqi Qcqj Qcqk Qcqm Qcqn Qcqo Qcqq Qcqr Qcqs Qcqt Qcqu Qcqv Qcqw Qcqy Qcqz Qcr0 Q9S Q6W Qcrc Qcrd.
Import QN QT QG QQ QJ QaN Q6d Qcqp.
Import Basic HostMemory.
Import QcO Qgr Qdq Qfe IRBackCapBuilderShift.
Import QdOs QeaH QeaJ QdPF QdOq QfV Qxz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Abbreviation enc:=(Yh guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import QeaK QebK Qap Qcr7 QcrD QAs.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match YmK(YiL receipt_table)2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=YF enc+(Yltw+rest_price).
Lemma receipt_computed:YmK(YiL receipt_table)2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F): (forall t,reached enc en(Yh guestFn_logs_bloom)t ->Qb5.Ybr t(Yh guestFn_logs_bloom)56000000000000000000) ->Yb0 enc en rest rest_price.
Proof.
intro Bloom;refine(YUn enc en _ 2(Yz1 enc en receipt_table _)rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn[fst snd]in*.
- assert(E:p=Yh guestFn_logs_bloom)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=Yh guestFn_encode_logs)by(vm_compute in D;injection D as<- <- <-;reflexivity);subst p.
apply YdP,enc_work.
Qed.
Lemma price_encoder {F}(en:state 64 F)logs safe:mapped en ->Ya en(strlit "logs")logs ->YEl en logs safe ->Yb0 enc en rest rest_price ->Qb5.Ybr en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn[extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(Yltx(strlit "bound")One(strlit "logs_encoded_bound")_ rest Yltw rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y3I en entry logs _ Rows ltac:(intros;reflexivity))as(Re&_).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(YhwP entry logs M Le(proj1 Limits))|].
intros val u Run;destruct(YjEI entry u logs val Le Limits Run)as(-> &_).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(YI _ _ _ _ Run(M:mapped entry)).
Qed.
Theorem covered_receipt:Yjq enc receipt_price.
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(YksC YcE YeR)));intros input ctxt s0 k(Facts&Callers).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en(proj1 M)At)as(caller&Rc&Way).
destruct(Callers caller Rc)as(out&_&Floor&Sponge&Inputs).
destruct(YdUx caller out(path_mapped _ _ _ _ M Rc)Floor en Way)as(hp&H&Low&Hi).
destruct(Inputs I en Way hp H Hi)as(logs&L&Rows).
refine(price_encoder en logs _ Me L Rows(receipt_work en _)r t j E Ok W).
exact(receipt_bloom_bound caller en out(path_mapped _ _ _ _ M Rc)Floor Sponge Way(Inputs I en Way)).
Qed.
Print receipt_price.
End QebL.
Module QebM.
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
Import Parameters SourceSemantics.
Import QN QT QU QQ QaO QaP Qaa QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms QG Qhi Qgq Qaec QaO Qof.
Import alignment.
Import QgU QaN Qdu Qhi Qfy Qbu Qap Qbe Qko QaV QG QmU QdK7.
Definition Ylty:exp 64:=Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))].
Definition ns_row:prog 64:=(Dec(strlit "ns")One(panLang.Load One(Op Add[(Var Local(strlit "recs")); (Panop Mul[(Var Local(strlit "i")); (panLang.Const(n2w 24))]); (panLang.Const(n2w 16))])) (Seq(Assign Local(strlit "access_list_cost") (Op Add[(Var Local(strlit "access_list_cost")); (Op Sub[(panLang.Const(n2w 3000)); (panLang.Const(n2w 100))]); (Panop Mul[(Var Local(strlit "ns")); (Op Sub[(panLang.Const(n2w 2100)); (panLang.Const(n2w 100))])])])) (Seq(Assign Local(strlit "tokens_in_access_list") (Op Add[(Var Local(strlit "tokens_in_access_list")); (panLang.Const(n2w 80)); (Panop Mul[(Var Local(strlit "ns")); (panLang.Const(n2w 128))])])) (Assign Local(strlit "i") (Op Add[(Var Local(strlit "i")); (panLang.Const(n2w 1))]))))).
Definition Yltz:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "n")))ns_row.
Lemma Ylu0 {F}(s:state 64 F)a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn[eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->exists data i,Ya s(strlit "recs")data/\ Ya s(strlit "i")(n2w i) /\ ordinaryDomain(data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold Ylty;destruct(eval s(panLang.Load One Ylty))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s Ylty=Some(ValWord q)).
{ exact(Ylu0 _ _ _ L). }
destruct A as(q&Q);pose proof(YkaD s _ _ _(proj2 M)Q L)as D.
unfold Ylty in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite<-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as<-;exact D.
Qed.
Lemma Ylu1 {F} (s:state 64 F)data i:Ya s(strlit "recs")data ->Ya s(strlit "i")(n2w i) ->eval s Ylty=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold Ylty;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=match eval s Ylty with Some(Val(panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data&i&D&I&Dom).
apply YCt in Dom as(_&Limit);change heapEnd with 33806089704 in Limit.
pose proof(Yas1(strlit "i")ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[Yvs]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:Ya t(strlit "recs")data).
{ unfold Ya;rewrite(Ybf(strlit "recs")ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(Ylu1 s _ _ D I),(Ylu1 t _ _ K Nxt).
replace((i+1)*24+16)with(i*24+16+24)by lia.
rewrite<-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match Ydr(fun _=>None)ns_row with Some n=>n|None=>0 end.
Lemma Ylu2 {F}:@Yb9 F YF ns_row row_fee.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition Ylu3:N:=YF Yltz+(YF Yltz+row_fee)*33806089705.
Lemma Ylu4 {F}:@Yb9 F YF Yltz Ylu3.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s Ylty)as[[[a]| |]|];lia).
unfold Yltz in Run,W.
refine(N.le_trans _ _ _(YnU YF _ ns_row(fun x n=>mapped x/\ n=remaining x)row_fee _ _ s r t(conj M eq_refl)Run NT k W)_).
- intros x n v o y(Mx& ->)G NZ Tick E Good.
split;[intros j J;exact(Ylu2(dec_clock x)o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x Ylty)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(YEU ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances(dec_clock x)y Mx E)|].
exact(conj(YI _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l;apply N.mul_le_mono_l;exact B.
Qed.
Definition Ylu5(p:prog 64):bool:=match p with While(Cmp asm.Lower _(Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma Ylu6:YeI Ylu5 QG.entry_call=[Yltz].
Proof. vm_compute;reflexivity. Qed.
Print Ylu3.
End QebM.
Module QebN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QdW QsF QrR Qkw Qbu.
Open Scope N_scope.
Local Opaque evaluate Yi source_work YtB.
Import QoU QdIn QCn QcJV QdOl.
Definition Ylu7:N:=1000+100*Yhb.
Theorem Ylu8 F:@Yb9 F YF(Yh guestFn_count_tokens_in_data)Ylu7.
Proof.
refine(Yhx9[]40 _[strlit "p";strlit "n"]_(specs_nil)_).
intros vs w kx Sh Hx;destruct vs as[|a[|b[|? ?]]];try discriminate Sh;clear Sh.
destruct a as[[p]|?|? ?],b as[[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold Ylu7,Yhb in*;try solve[apply Hx;nums].
1:apply(Ye0(fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=Ykt(w2n p)0(w2n c) /\a<=100+100*w2n c)); [eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;nums]|].
1:{ intros l w2 a(c&z& -> &Le&Co);pose proof(YkNT(w2n p)(w2n c)(Ykd p)(N.lt_le_incl _ _(Ykd c)));unfold Yhb in*;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof(Ykd n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=Ykt(w2n p)0(w2n c+1))by(apply Yc5P;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End QebN.
Module QebO.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QQ QaP QJ QG QaT Qke QbX QaEw QhS Qab.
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
Import QG Qe7 QfA Qbb Qao Qa6 QuP Qab QbY QaR QfC QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI QkB Qgr QdKD QdJC QdJc QdJR QdOl QdOp QcL QdnO QdOq.
Open Scope N_scope. Open Scope hol_string_scope.
Import QdnP QG QdnR QebM QebN QdPU QdPH.
Definition Ylu9:=(strlit "count_tokens_in_data",Ylu7)::YlVr.
Definition YluA:=[(Ylu5,Ylu3)].
Definition YluB:=YIt YluA(YiL Ylu9)(Yh guestFn_calculate_intrinsic_cost).
Definition YluC:N:=Eval vm_compute in match YluB with Some v=>v|None=>0 end.
Lemma YluD:YluB=Some YluC.
Proof. vm_cast_no_check(eq_refl(Some YluC)). Qed.
Definition YluE:=Eval vm_compute in signing_step((strlit "calculate_intrinsic_cost",YluC)::Ylu9)(strlit "validate_transaction").
Lemma validated:signing_step((strlit "calculate_intrinsic_cost",YluC)::Ylu9)(strlit "validate_transaction")=YluE.
Proof. vm_cast_no_check(eq_refl YluE). Qed.
Theorem YluF {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(Ya9 q x)YlVr ->List.Forall(Ya9 q x)YluE.
Proof.
intros M R G.
assert(T:List.Forall(Ya9 q x)Ylu9).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _<- _.
exact(YdP _ _ _ _(Ylu8 F)). }
rewrite<-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YSQ _ _ _ _(Yz1 _ _ Ylu9 T)_ _ _ YluD).
unfold YluA;constructor;[|constructor].
intros p H;refine(Yktl _ _ _ _ R _ _ _).
exact(Yktq start _ _ _(proj1 M)Ylu6(YdP _ _ _ _ Ylu4)p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 YluE).
End QebO.
Module QebP.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qac Qak Qad Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ Qaw QMq QSE Que QbV.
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
Import QG QQ QaN QcU Qak QJ Qab Qaw Qac Qtm Q7A QHI QBQ Que QUF Qfg.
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
Import Qbs QaP Qdr QQ QG QJ Qaf Qae QaT Qau Qat Qab QU Qad Qac ProtectedGlobal Qaw QT QaN Qak QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QbX QHv QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY QcGC Qro QaR.
Import QcGJ QaX Q5u QbXr Q4s QVQ Qb13 QcN QcO Qdq Qfe Qu7 QUL Q2W Qb2c Qb2Z QcH Qb6 QbV QUF Qfm QdOj QdOk QdOm Q8g QlF QdOn.
Open Scope N_scope.
  Import QdaQ QdaS QdaT.
Definition decoded_at_allocations(start:state 64 HostMemory.HostMemory):=forall u array,reached QG.entry_call start Yn8 u ->0+1+1<=clock u ->Yn u array ->YlFZ u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations(set_clock(k+2)s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Ymk 2 _ YcE)(Ymk 2 _ YeR)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock(k+2)s0)in*.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(U0&P0).
destruct(Ycn _ _ _ U0 P0)as(U&P).
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U P)as((_&Facts) &_).
destruct(Facts(N.le_0_l _))as((Seeds& (_&_&Rest&_) &_) &_).
destruct(Runs 0(N.le_0_l _)U P)as(Txs&_).
pose proof(YwP input ctxt s0(k+2) (0+1)D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(YlFa input ctxt s0(k+2) (0+1)u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.
Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts(start:state 64 HostMemory.HostMemory):= (forall m goal x,YkqI m goal YEd Yn8 ->spine_slot m(strlit "nal")YY1=true ->m Yn8=false ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit) /\ (forall m goal x,YkqI m goal(Yfu "al_keys")YvF ->spine_slot m(strlit "nkeys")YvF=true ->goal<>YvF ->reached QG.entry_call start goal x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts(set_clock k s0)).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ Ykpo covered_decoded)))).
intros input ctxt s0 k(D&Facts&Rows0&Decoded).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(Yab _ _ _ D)as B.
set(start:=set_clock k s0)in*.
assert(Rows:forall u array,reached QG.entry_call start Yn8 u ->Yn u array ->YhmP u array).
{ intros u array Ru Hp;apply(Ykpp 2 start u array);refine(Rows0(YdX 2 u)array(Yju 2 _ _ _ _ Ru)_ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(YkqJ start x m goal _ _ Route M R)as(u&Ru&Path).
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&Bottom&Fit).
assert(Ct:YlFZ u)by exact(Decoded(YdX 2 u)array(Yju 2 _ _ _ _ Ru)ltac:(change(0+1+1<=clock u+2);lia)H).
destruct Ct as(n&Nal&Small&Data).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold Yn8 in P0.
inversion P0;subst;[exfalso;unfold Yn8 in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ YY1 _|-_=>assert(Edge:child_run Yn8 u YY1(set_var(strlit "al_addrs")v(set_locals(locals u)mid)))by(unfold Yn8;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(Ybwo u _ array n Cu H Fit Nal Small Edge)as(_&Room&Lim&_&_&Lu).
exists n;split.
+unfold Ya;rewrite(Yym _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+change(w2n Yy)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx&Floor&Wide&Field).
exact(YlFb u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(YkqJ start x m goal _ _ Route M R)as(t&At&Path).
destruct(YeO _ _ _ _ _ _ address_array_route(proj1 M)At)as(u&Ru&Way).
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&_&Fit).
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n&be&key&Nal&Small&Be&Key&Hi&_&Data).
assert(Count:exists c,Ya t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(Yejx u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx&records&Tx&In&Slot216&Wide).
exact(Yek1 u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In(or_intror(conj Wide Slot216))Way). }
destruct Count as(c&Kc&Lc);exists c;split.
+unfold Ya;rewrite(Yym _ _ _ _ _ _ Path Slot);exact Kc.
+destruct(Ybwr start t YvF M B eq_refl At)as(keys&Pk&Low&High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite<- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _=>refine(YlFX t(set_var(strlit "al_keys")v(set_locals(locals t)mid))keys _ Kc Sm(path_mapped _ _ _ _ M At)Pk Low High _)end.
eapply continuation_run;eauto.
Qed.
  Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F warm_mark warm_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqW(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F copy_mark copy_loop)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqY(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u YkqV s ->q<>YkqV ->Ya s(strlit "i") (n2w 0) /\exists x,reached QG.entry_call start(Y9F YkqQ YkqV)x/\s=set_var(strlit "i") (ValWord(n2w 0))x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q YkqX(proj1 M)R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start(Y9F warm_mark warm_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct YkqZ as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start(Y9F copy_mark copy_loop)x ->exists n,Ya x(strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct Ykqa as(A&B&C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start(Y9F YkqQ YkqV)x ->exists n,Ya x(strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct Ykqb as(A&B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:Yb0 QG.entry_call start warm_body row ->Yb0 QG.entry_call start warm_loop(scan_cost(below(strlit "i")YkqR)warm_body row(address_limit+1)).
Proof.
apply Ykps;[discriminate|exact(Ykqd)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold YkqR in*;cbn[eval OPT_MMAP]in E|- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(Ycdq(strlit "nal")warm_body st u r w(proj1 loop_shapes)Way X Run)as K;cbn[eval]in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n&H&Le).
exists(n2w(n+1));split;[unfold YkqR;cbn[eval OPT_MMAP];pose proof(Ykqc x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)as K;cbn[eval]in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem copy_loop_work row:Yb0 QG.entry_call start YZE row ->Yb0 QG.entry_call start copy_loop(scan_cost(below(strlit "i")YkqS)YZE row address_limit).
Proof.
apply Ykps;[discriminate|exact(Ykqe)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nal")YZE st u r pos(proj1(proj2 loop_shapes))Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykqc x(strlit "i") (strlit "nal") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
Theorem slots_loop_work row:Yb0 QG.entry_call start YkqU row ->Yb0 QG.entry_call start YkqV(scan_cost(below(strlit "i")YkqT)YkqU row slot_room).
Proof.
apply Ykps;[discriminate|exact(Ykqf)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nkeys")YkqU st u r pos(proj1(proj2(proj2 loop_shapes)))Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z&x&Rx& ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n&H&Le).
exists(n2w n);split;[exact(Ykqc x(strlit "i") (strlit "nkeys") (ValWord(n2w 0))_ ltac:(discriminate)H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in*;lia].
Qed.
End Loops.
End QebP.
Module QebQ.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG Qaf.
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
Import Qtm Qmi QzZ QMq QaV QSE Que.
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
Import QG QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QQ QG QJ Qaf QaT Qau Qat Qab QU ProtectedGlobal QT QaN QD1 Qc7 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf Qb2v QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QbN QgU Qfq QWH QiY Qbc Qro QaR.
Import QaX Q5u QVQ Qb13 QdOk QdOm QaV QcB QlF QdOn.
Open Scope N_scope.
Import QebP QdPU QdU1 QdIn.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq(If(Cmp asm.NotEqual(LoadByte(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Local(strlit "tx")); (panLang.Const(n2w 256))])); (Panop Mul[(Var Local(strlit "j")); (panLang.Const(n2w 32))])])) (panLang.Const(n2w 1))) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 88)))panLang.Skip) (Assign Local(strlit "j") (Op asm.Add[(Var Local(strlit "j")); (panLang.Const(n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition YluG:=While(below(strlit "j")nb_exp)blob_row.
Definition YluH(p:prog 64):bool:=match p with While(Cmp asm.Less _(Var Local n)) (Seq(If _(panLang.Raise _ _)_)_)=>bool_decide(n=strlit "nb")|_=>false end.
Definition YluI:=Eval vm_compute in List.hd panLang.Skip(YeI(heads YluH)QG.entry_call).
Definition YluJ:=Dec(strlit "j")One(panLang.Const(n2w 0))YluI.
Definition YluK(p:prog 64):bool:=match p with Dec _ _ _ a=>heads YluH a|_=>false end.
Definition YluL:prog 64:=If(Cmp asm.Lower(panLang.Const(n2w 6))nb_exp) (panLang.Raise(strlit "BlockErr") (panLang.Const(n2w 87)))panLang.Skip.
Definition YluM:=Seq YluL YluJ.
Lemma YluN: (forallb(Yrh YluH Ymm)(functions guestAst)=true/\YeI(Yjr YluH)QG.entry_call=[YluI;YluG]) /\ YqB(heads YluH)YluJ/\YluH YluG=true/\YeI YluH QG.entry_call=[YluG] /\YqB YluK YluM.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(YluL,x)=(None,y) ->exists n,Ya y(strlit "nb")n/\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y(fun m Z=>False_rect _(raise_ends _ _ _ _ Z))E)as(-> &w&G&H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _(H N))).
subst w;unfold nb_exp in G;cbn[eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(YkNX(n2w 6)n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma YluO q u s:reached QG.entry_call start q u ->child_run q u YluG s ->q<>YluG ->Ya s(strlit "j") (n2w 0) /\exists n,Ya s(strlit "nb")n/\w2n n<=6.
Proof.
intros Ru Edge No.
destruct YluN as((D&Only) &Par&Hit&_&Guard).
pose proof(YkqO YluH u s q _ D(YJ _ _(proj1 M)_ _ Ru)Edge Hit)as Mk.
pose proof(Yc3 _ _ _ _ _(proj1 M)Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold YluI in Edge;inversion Edge;subst;reflexivity).
destruct(YkQ _ _ _ _ _ Par(proj1 M)Ru Hit)as(x&Rx&Step).
destruct(YkQ _ _ _ _ _ Guard(proj1 M)Rx eq_refl)as(y&Ry&Body).
assert(L:exists n,Ya x(strlit "nb")n/\ w2n n<=6).
{ unfold YluM in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n&B&Bound).
unfold YluJ in Step;inversion Step;subst.
match goal with H:eval _ _=_|- _=>injection H as<- end;split;[apply YaT|].
exists n;split;[apply Yat;[discriminate|exact B]|exact Bound].
Qed.
Theorem YluP row:Yb0 QG.entry_call start blob_row row ->Yb0 QG.entry_call start YluG(scan_cost(below(strlit "j")nb_exp)blob_row row 6).
Proof.
change YluG with(While(below(strlit "j")nb_exp)blob_row).
apply Ykps;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(Ycdq(strlit "nb")blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(YluO q u s R E No)as(Z&n&H&Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QebQ.
Module QebR.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QQ QaP QJ QG QaT QbH Qke QbX QaEw QhS Qbu Qap Qab.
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
Import QG Qe7 QfA Qbb Qao Qa6 QuP Qab QbY QaR QfC Qbu Qap QT QQ.
Import FrameIterationWork QJ.
Import QdW Qfc Qii Qf5 QnI QkB Qgr Qbe QdKD QdJC QdJc QdJR QdOl QdOp QcL QdnO QdOq.
Open Scope N_scope. Open Scope hol_string_scope.
Import QG QebM QdPU QdPH QebQ QebO Qbu Qap Qbe QlF.
Definition row_fee:=Eval vm_compute in match Ydr(fun _=>None)blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@Yb9 F YF blob_row row_fee.
Proof. apply(YeF(fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(YluH,scan_cost(below(strlit "j")nb_exp)blob_row row_fee 6)].
Definition check_quote:=YIt check_marks(YiL YluE)(Yh guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::YluE.
Theorem check_ok {F:Type}(start:state 64 F)q x:mapped start ->reached QG.entry_call start q x ->List.Forall(Ya9 q x)YluE ->List.Forall(Ya9 q x)check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _<- _.
refine(YSQ _ _ _ _(Yz1 _ _ YluE G)_ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(Yktl _ _ _ _ R _ _ _).
destruct YluN as(_&_&_&Only&_).
exact(Yktq start _ _ _(proj1 M)Only(YluP start M _(YdP _ _ _ _ row_work))p H).
Qed.
Print check_price.
End QebR.
Module QebS.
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
Import Qg1 QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao Qa6 QuP QbY Qab.
Import QdW Qf5 QcL QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY QT QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qdu QcL.
Import QI3 Qfg QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QLS QdOn.
Definition YluQ:=YgQ lean_rate(op_rows[])op_loops[]200 tab_names[(strlit "htab_grow",([top],0))].
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Local Opaque YluQ.
End Price.
End QebS.
Module QebT.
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
Import Qau Qa7 QaP QaN QJ Qab QQ Qw9 QiG.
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
Import Qtm Qmi QzZ QMq QSE Que.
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
Import QQ QaN QcU QJ Qab Qtm Q7A QHI QBQ Que Qfg.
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
Import Qbs QaP Qdr QQ QJ QaT Qau Qat Qab ProtectedGlobal QT QaN QD1 QHG QiG SiteTracker QbJ Qp8 Qw9 Qlf QbX QQg Qyl QSD QjA QSP Qb3Y QcGS Q5S QavO Qavb Qa7 Qhl Qc4 QgU Qfq QWH QiY Qro QaR.
Import QaX Q5u QVQ Qb13 QdOm QdOn.
Open Scope N_scope.
  Import Qeaw Qxu QcL.
Section Loops.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
End Loops.
End QebT.
Module QebU.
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
Import QU QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QlF QJ Qe3 Qap QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QCT QZ4 QcL Qac QdPm QdKl QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QcN QcO Qdq QxI.
Import IRPreSettled Qda7.
Import QGR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Definition counted_price m tail:N:=YF YjU+(YF YTy+(YF YNU+(YF Y86+ (1+((YF account_loop+(YF account_loop+account_row_price)*m)+tail))))).
Local Opaque YcB YbH source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yao s tx 16 acc ->Yao s acc 24 m -> (forall z,reached YjU s YbH z ->mapped z ->has_heap z ->Yeh C z YbH tail) ->Yeh C s YjU(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root YjU s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YF YjU)with(YF(Dec(strlit "idx")One(Var Global(strlit "bal_index"))YTy))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold YTy in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Ykvy y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in*.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yao z acc 24 m)by exact Cell.
replace(YF YNU)with(YF(Dec(strlit "cap")One(Ye5Y(strlit "aw"))Y86))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YJY z _ acc m c Az Cz Vc)as ->.
rewrite Ykvx in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Y0K C u _ _ _(count_rounds C YjU s u(strlit "i")(strlit "cap")YcB account_row_price m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls) (Ys1 C _ _ _ _ Ykvw(YdP _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbH)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition YluR:N:=Eval vm_compute in counted_price 0 scan_base.
Definition YluS:N:=Eval vm_compute in scan_byte+(YF account_loop+account_row_price)/120+1.
Eval vm_compute in(YluR,YluS,scan_byte).
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
  End Facts.
End QebU.
Module QebV.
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
Import QT QN QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qo8.
Import Classical.
Import Qv2 Qasb QaN QfA QcL QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe.
Import Qab QcN QcO Qdq QxI.
Import IRPreSettled.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
  End Facts.
End QebV.
Module QebW.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qe7 QcN QcO Qgr QjT QxI Qap Qc4 QVQ QaR QaX Q5u QbX Qat QHG Qof QUp Qhi Qeg Qhl Qj0 QBb QaI Qao Qfp QT QqC Qa7 QaP Qab Qw9 QiG QaN QQ QbO Qac QJ QN QG Qak Q1Q Qh6 Qtm QDb Qmi QzZ QGd QY QOy QMq QfD QAM QfA QaT Qau QdIa QCH QdIm QiW QdPr QdPp QdZw.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qap QQ QN QbQ QbY.
Import extra.
Import list.
Import QuM Qp5 Qjf Qe7 QiW QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QbQ Qv2 Qasb QaN QfA QcL Qac QdPm QdPp QdTe Qc6 Qka QdPq.
Import QdWo IRPreSettled Qda2 Qda3.
Import words alignment.
Import QQ.
Import Qap QT.
Import option.
Import QN QT.
Import QQ Qap QbQ FrameIterationWork QY QJ Qak.
Import QaN QdW Qfc Qii Qf5 QnI QdJL Qln Qny QkB QcN QcO Qgr Qc6 QcL Qwz QbY QdKm QiW QDX.
Import Qrb Qka QdWn QzC QyV.
Import IRPreSettled QdWo QdKk Qfc Qf5 QdJL.
Import QcL QDX QEu.
Import List.
Import QbQ.
Import QdZw Qda4 QdVX QdVW Qda5 Qda6 QdVP Qda2 IRPreSettled Qda7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qda9 QdaD.
Local Opaque Yqd sharp_rows Yfb paid_quote YaN YrE full_rate YNO changed squote cquote Yh0.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yag sys ->reached Yag sys YbH z ->settled YbH z witness_rate lean_extra Yh0 lean_price).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(YlEv YcE YeR)(Yae _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts&Entries&D&Env)sys z Root At.
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ya9 QG.entry_call(set_clock k s0)YSn).
{ intros ps p sh E;change(fst YSn)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QjT.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(Yl77 YbH z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yh0 _ Q).
- intros p n Qp;exact(YiE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YiE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YAX ->floor_ok q=true ->(forall y,reached YbH z q y ->calm y q b) ->settled YbH z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)YlEz q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbH z q n b In Qq(YiE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YAX)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YAX)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(YSi _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YAX)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
  Definition low_scan_byte:N:=Eval vm_compute in(YF outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YF outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YlEn(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YlEn 0 0).
rewrite N.mul_assoc;unfold YlEn;rewrite N.mul_0_r.
revert H;generalize((YF outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->room sys<=room z+d ->YbF C YbH z Yh0 economical_price ->normal_paid C YbH z Yh0 lean_price ->Yeh C z YbH(scan_base+low_scan_byte*d).
Proof.
intros M H(tx&out&m&Ts&Slot&Cell&Le&All) (tx' &out' &m' &Ts' &Slot' &Cell' &Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as<-.
destruct Slot' as(_&X);rewrite(proj2 Slot)in X;injection X as<-.
destruct Cell' as(_&Y);rewrite(proj2 Cell)in Y;injection Y as<-.
refine(Y0K C z _ _ _(YlEr C z(economical_price+row_cost lean_price 1747626)tx out m M H(YlEq C economical_price YbH z lean_price 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr&a&P&Sd&Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QebW.
Module QebX.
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
Import QT Qap QN QbY QaA.
Import extra.
Import SourceSemantics.
Import QA2.
Import list.
Import QuM Qp5 Qjf Qe7 QlF QJ QY Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import Qv2 Qasb QaN QaK QfA QZ4 QcL QdPm QdKl QdPr.
Import HostMemory.
Import QcN QcO Qgr IRBackCapBuilderShift Qdq Qfe Qka.
Import Qab QcN QcO Qdq QxI Qak Qaf QdPs QdPt QdPv QdTf QyV Qc6.
Import QdWo IRPreSettled Qda8 Qda7.
Import QGR Qdpy QebU QdaD QebW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Local Opaque YcB YbH source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in QebW.low_scan_byte+(YF account_loop+account_row_price)/120+1.
Eval vm_compute in(low_builder,low_both,QebW.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+QebW.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:YF account_loop+account_row_price<=(low_both-QebW.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:QebW.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(YF account_loop+account_row_price)low_both QebW.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite<-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite<-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis YcE:covered_starts Ye7.
Hypothesis YeR:covered_starts Yy6.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->forall d,(forall z,reached Yag sys YjU z ->room sys<=room z+d) -> (forall z,reached Yag sys YbH z ->room sys<=room z+d) ->YbF lean_builder_rate Yag sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(Ybn _ _ _(Yae _ _ YcE(Yae _ _(transaction_taken YcE YeR) (Yae _ _(Ykw3 YcE YeR)(Yae _ _(transaction_delta YcE YeR) (Yae _ _ economical_rate(covered_low_row YcE YeR))))))).
intros input ctxt s0 k(Facts&Accounts&Joint&Delta&Rate&Normal)sys Root d Acc Bound s At Ms Hs.
change(reached Yag sys YjU s)in At;change(Yeh lean_builder_rate s YjU(low_builder+low_both*d)).
unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(builder_origin sys s(YJ _ _(proj1 M)_ _ Root)At)as(inc&b&Seen&Build&Fb&Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_&tx&acc&m&Ts&Slot&Cell&_&Took).
change(room b)with(room(Yl b))in Took;rewrite<-Fs in Took;change(room(Yl s))with(room s)in Took.
change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite<-Fs in Ts.
change(Yao(Yl b)tx 16 acc)in Slot;rewrite<-Fs in Slot.
change(Yao(Yl b)acc 24 m)in Cell;rewrite<-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(Y0K lean_builder_rate s YjU _ _(builder_counted lean_builder_rate s(scan_base+QebW.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted(w2n m)d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply(tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(YNC witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YiE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
  Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Yag sys ->forall d,(forall z,reached Yag sys YjU z ->room sys<=room z+d) -> (forall z,reached Yag sys YbH z ->room sys<=room z+d) ->YbF rate Yag sys(Yh guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(Ybn _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(YNC lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End QebX.
Module QebY.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QaP QJ QG QaT Qke QbX Qol QaEw QhS Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QhO QaN Qc4 QdJT.
Definition warm_site(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new") |_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site[] (Ydm false)with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YluT {F} mark p target:prefix_target mark[]p=Some target ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(YNX(fun _=>false) (fun _=>False)ltac:(intros e H;discriminate H)_ No _ _ _ A).
+exact(IHp2 Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))Tail).
Qed.
End QebY.
Module QebZ.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qae QJ Qaf QY QG QaS QaT Qcg Qaq QbH Qav Qlq Qke QfT QbX Qcj Qfm Qas QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 Qdn QoF QdJT QebY QiY Qfa.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new") |_=>false end.
Lemma hot_tables:forallb(YaG hot YmP)(functions guestAst)=true/\ forallb(YaG hot YjP)(functions guestAst)=true/\ excludes_site hot YjP Ygu=true/\ forallb(YaG hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:check_marks[]p=true ->Yg2 p=true ->excludes_site YmN YmT p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YluT _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaK low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaS _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbdQ p s low 0).
{ apply(YbdT p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbdM p s lower(Ylb low)C(Y10 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(YbdM p s 0(Ylb low)C(Y10 p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaK low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:Y7 u).
{ refine(Yld hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yn u ptr)in Ptr.
assert(hp=ptr)by(unfold Yn in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
End QebZ.
Module Qeba.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT Qax QQ QaP QJ Qca QaT Qke QbX QaEw QhS Qab.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 QdJT.
Definition binding k n half q:=DecCall k One(strlit "htab_new")(YHL n half)q.
Lemma YluU {F} root(start s t:state 64 F)k n stride half q ret h:YbnM n stride half=true ->mapped s ->heap_at s h ->reached root start(binding k n half q)s ->evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+Yav stride half<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in*.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
cbn[YHL extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 Ms),YkV8 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(YkV7 en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1&H1&G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qeba.
Module Qebb.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad Qae QJ Qaf QG QaT Qke Qcr QbX Qol Qac QaEw QhS Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaN Qc4 QdJT QebY QiY QebZ Qeba.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Ydm false)s ->heap_at s h ->evaluate(Ydm false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+5968<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydm false)s t h ret warm_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YluU _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YluU _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(YhV key_rest d td(w2n hd)ret(YJ _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(Yav 24 32)with 4248 in Lb;change(Yav 56 8)with 1720 in Ld;lia.
Qed.
End Qebb.
Module Qebc.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad Qae QJ QY QG Qbl QaT QaD Qke Qcr QbX Qak Qol Qac Qas QdJS QaEw QhS QaA Qap Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJT Qebb.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yag s ->mapped s ->YaH s h fp sp ->YbA h fp sp ->evaluate(Yag,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+row_bytes<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc0.fresh_tx_call(Ydm false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Qc0.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydi s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVG in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVH en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkV6 fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdM st ->evaluate(YdM,st)=(None,u) ->sourceBase<=YSB st/\YSB st+row_bytes<=YSB u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVF start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp& (Ph&_) & (Low&High&_)).
change(Yn st h)in Ph.
destruct(YaD YF YdM st)as(k&W).
destruct(Yahi st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
destruct(YhV(Yh guestFn_decode_transaction)decode dend(w2n h)tx(eq_trans Dc(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj Hd(conj(N.le_refl _)High)))Dec)as(h1&H1&Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV5 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVI _ _ Ph),(YkVI _ _ Hu);split;[exact Low|lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YSB s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YSB s ->YSB s+row_bytes<=YSB u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YSB u)1 27968)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qebc.
Module Qebd.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT Qaw Qke QbX Qb6 QcH QaEw QhS QaA Qap Qab Qai Qko.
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
Import QN QT QG QQ QJ Qaw QcH Qb6 Qai Qe7 QiW QfA QcO Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw QcH Qb6 Qai Qe7 QiW QfA QcO QX9 QdJ8 QdJ9 Qdq Qgr QaR QbY QdJT Qc6 QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QfM Qad Qebc.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM b ->Yb0 QG.entry_call start Yen(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start YdM u ->has_heap u).
{ intros u Ru;destruct(YkVF start u 0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(Yan tx_guard s)eqn:En.
2:{ change Yen with(While tx_guard YdM)in Work;rewrite YaW in Work;cbn[work_layer]in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as<-;lia. }
assert(Entry:has_heap s/\ room s<=251658241).
{ unfold Yan in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start YdM(dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(YkVF start(dec_clock s)0 Ms Base U P(N.le_0_l _)Ru)as(h&fp&sp& (Ph&_) & (Low&High&_)).
rewrite(Yv7 s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard YdM(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&_); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEU YdM eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YF(While tx_guard YdM))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:YAy C YdM b ->phase_ok Transactions(arena_price C b).
Proof.
intros Price;refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE Price))).
intros input ctxt s0 k(D&Facts&Row).
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as B.
destruct(Ygb(set_clock k s0)M B(Ygc _(proj1 M)Sites))as(U&P).
exact(arena_priced_loop(set_clock k s0)C b M B U P Row).
Qed.
End Qebd.
Module Qebe.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT QaD Qke QbX Qcj Qas QaEw QhS Qap Qab Qai Qko.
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
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT Qc6 QcL Qas.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad Qebc Qb2 QaD.
Theorem YluV {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YaO u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:Y7 u).
{ eapply(Yld(YkW "process_unchecked_system_transaction")start u YaO 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(Yv7 u h Ph High);change(2701131776<=w2n h)in Low;change(w2n Yy)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F)C b:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM b ->YbF C QG.entry_call start Yen(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdM(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEU YdM eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YF(While tx_guard YdM))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qebe.
Module Qebf.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcG Qac QgU QaJ QbX QdT Qb2 Qhw Qdz Qab Qce Qay QgY QaZQ Qev QaZT QaE.
Definition journal_output_regions key log bo arr b n:=YLV key bo arr b n \/ (b=log/\n=YP).
Import Qk4.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall st,reached QG.entry_call start YaO st ->YaK 2717909712(globals st).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycx8 input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctW Yk3 Yoh b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YJA first hdr bo)by(change(YJA(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Ypa first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Ypa(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(YmX input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YD bs)in*.
assert(Initial:Ycz first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(YcxF input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yay _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(Yfl start st b(proj1 M)Seen Visit)as ->.
change(YaK 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;change(w2n log+16777216<=w2n bo)in Past;lia.
Qed.
End Qebf.
Module Qebg.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.
Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdSj Qb2 QbX Qbg QaV Qav Qdl QeZ Qc4 QY QG QN QT QJ Qaf QQ QaS Qai QPM Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qebf QdT QcI0 Qh1.
Definition YluW(p:prog 64):=match p with While _(DecCall _ _ f _(Seq panLang.Skip _))=>bool_decide(f=strlit "decode_transaction")|_=>false end.
Definition YluX f:=YccK f&&negb(bool_decide(f=strlit "execute_block")).
Example hit_checks:forallb(cut_entry YJz YluW anywhere)(functions guestAst)=true/\ Yft YJz YluW anywhere QG.entry_call=true/\Yft YJz YluW anywhere Yen=false/\ forallb(YaG YluW Qc4.writer_family)(functions guestAst)=true/\ YDZ YaO=true/\ forallb(YaG YluW YluX)(functions guestAst)=true/\excludes_site YluW YluX YjN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YluY input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yen s ->YaK 2717909712(globals s).
Proof.
intros D start M U P At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfz _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc3 YJz _ _ _ _ C R Mark)as Z;rewrite Yl31 in Z;destruct Z as[<-|[]].
pose proof(YJ _ _ C _ _ R)as Cb.
refine(YpF YluW YaO b s Yen 2717909712 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaS _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjN,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y1J b _ Yk3 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
refine(journal_floor input ctxt s0 k _ 0 D _(N.le_0_l _)U P b R).
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End Qebg.
Module Qebh.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaP Qad QJ QG QaT Qke QbX QaEw QhS Qap Qab Qai Qko.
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
Import QN QT QG QQ QJ Qai Qe7 QiW QfA Qgr QX9.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qe7 QiW QfA QX9 QdJ8 QdJ9 Qgr QaR QbY QdJT QcL.
Open Scope N_scope.
Local Opaque inner_limit Ygz evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qebg QdJT Qebc.
Definition YluZ b:=(4+b)*8399.
Theorem priced_live_loop input ctxt s0 k C b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->YbF C QG.entry_call start YdM b ->YbF C QG.entry_call start Yen(4+YluZ b).
Proof.
intros D start Ms Base U P Price s At M Hs r t j0 E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard YdM(fun st j=>j=1+heap_rank st)b Price)with(n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=j0)as(X&Heap); [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map ->G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdM(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YEU YdM eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(YF(While tx_guard YdM))with 4 in X.
destruct(YluY input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8398).
{ unfold heap_rank,row_bytes;rewrite(YkVI s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold YluZ;nia|exact Heap].
Qed.
End Qebh.
Module Qebi.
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
Import QT Qap QQ QN QbY QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QCJ.
Import QJ Qe3 Qap QaO QhC QaR Qo8 Qc6.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Import QcL.
Section Rate.
Context {F:Type}.
Variable C:N.
Definition finish_paid root(start:state 64 F)p b:=forall s,reached root start p s ->mapped s ->has_heap s ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YF p s=Some k ->k<=b+C*room s.
Lemma paid_dec root(start:state 64 F)key sh e q n:finish_paid root start q n ->finish_paid root start(Dec key sh e q) (YF(Dec key sh e q)+n).
Proof.
intros Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection W as<-;injection E as<- <-;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as<-;injection E as<- <-;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite<-?YaW in W.
change(set_locals(locals s|+ (key,v))s)with(set_var key v s)in*.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as<- <-.
destruct(YaD YF q(set_var key v s))as[j J];rewrite J in W;injection W as<-.
pose proof(Q(set_var key v s) (reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H o z j B Nt J)as P.
change(room(set_var key v s))with(room s)in P.
lia.
Qed.
Lemma paid_seq root(start:state 64 F)p q a b:YbF C root start p a ->finish_paid root start q b ->finish_paid root start(Seq p q) (1+(a+b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;destruct(Ps _ _ _ L Nt J)as(X&Y);injection W as<-;change(1+j<=1+(a+b)+C*room s);lia.
- destruct(YaD YF q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
pose proof(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E Nt Hw)as X2.
injection W as<-;change(1+(j+h)<=1+(a+b)+C*room s);lia.
Qed.
End Rate.
End Qebi.
Module Qebj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QaR Qe3 QaA QbY Qap QT QN QQ QdW QsF QBL QB1 QdJB Qkc Qp5 QdIq QbX Qsl QJ Qjf Qgr QdPi QdKD QyD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import QdPj QmH QG QdSa QdSi QdSj Qdvz.
  Import Qdw2 QcL QbX Qb2 Qgr QdzB QdPV.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition item c a d(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YF p+(a+0))else if bool_decide(f=request_name)then Some(YF p+(d+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>YiW 1(Yog(Some b)(pool c a b d j q)) |Datatypes.S j,Seq l q=>YiW 1(Yog(item c a d l)(pool c a b d j q)) |Datatypes.S j,Dec _ _ _ q=>YiW(YF p)(pool c a b d j q) |_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb0 QG.entry_call start YvU bloom_call_price.
Hypothesis Calls:YanW QG.entry_call start c.
Hypothesis Sys:YbF C QG.entry_call start YvC a.
Hypothesis Req:YbF C QG.entry_call start request_program d.
Hypothesis Tx:YbF C QG.entry_call start Yen b.
Definition enough p v:=forall n,v=Some n ->YbF C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Ys1;[exact Fl|exact(YlqS start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YvC,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qebi.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qebi.finish_paid C QG.entry_call start QdsX.YGp last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(YiW 1(Yog x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qebi.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qebi.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yen q)(pool c a b d(Datatypes.S j) (Seq Yen q)).
Proof. intro Q;refine(seq_ok Yen q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal QdsX.YGp(pool c a b d O QdsX.YGp).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaO(pool c a b d 15%nat YaO).
Proof.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
apply pool_seq;[reflexivity|vm_compute;reflexivity|].
exact end_done.
Qed.
End Block.
End Tail.
End Qebj.
Module Qebk.
Import QaTo.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbJ QJ QaX QbE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QmQ.
Import Parameters.
Import QmQ Qtu QaP.
Import Parameters.
Import QmQ Qf1.
Import QaX QAd Qap QbJ Qtu Qw2 QaKv QaOf Qah QG Qaw QaKm.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import Qdk Qaz Qa6Q Qak QaOd QaKx QaZ.
Local Opaque guestAst Yi evaluate.
Import QaOs.
Import QaTp QaTr QaTd QaTc Qfh QaOo QaUi.
Local Opaque guestAst.
Import Qdys QbY QaA.
Definition row_tail:=match Yhf with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition priced_rows {F}(start:state 64 F) (a:N):=forall row t h arr n i,reached QG.entry_call start Yhf row ->Ya row(strlit "m")h ->typed_root_handle row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->Yod row arr h n -> (exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yhf,row)=(None,t) ->exists st done_,child_run Yhf row row_tail st/\evaluate(indexed_set_call,st)=(None,done_) /\ forall j,source_work YF indexed_set_call st=Some j ->j<=YF indexed_set_call+setter_fee a.
Theorem priced_rows_via_setter input ctxt s0 k a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in @setter_returns_at Ycfm _ start a ->priced_rows start a.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YcHp _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya1 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yhf row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHN _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVr start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbM _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yb1a Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHj setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(YlU _ _ _ _ _ _ _ _ _ _ index_encoder_path(YJ _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(indexed_row_descriptor_frame row st h arr key(n2w i)n(YJ _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values Typed Path)as(Fst&Vst&Gl).
destruct(YcW8 start row Yhf M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(Ycfp st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVt st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
exists st,done_;split;[exact Bind|split;[exact Step|]].
intros j W;let p:=eval hnf in indexed_set_call in change(source_work YF p st=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite Args,Look,(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Step)),Call in W.
destruct(YaD YF setter_body(set_locals ls(dec_clock st)))as[b B].
pose proof(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v b Visit Hin(join_indexed_root_fields st h Owned Fst)Ptr Len Good Vst Room Ord Call B)as Cost.
change(YiW(YF indexed_set_call)(Yog(source_work YF setter_body(set_locals ls(dec_clock st)))(Some 0))=Some j)in W.
rewrite B in W;change(Some(YF indexed_set_call+(b+0))=Some j)in W;rewrite N.add_0_r in W.
assert(Eq:YF indexed_set_call+b=j)by congruence;rewrite<-Eq;exact(N.add_le_mono _ _ _ _(N.le_refl _)Cost).
Qed.
End Qebk.
