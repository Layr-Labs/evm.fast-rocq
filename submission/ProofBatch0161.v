From Candidate Require Import ProofBatch0008 ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0012 ProofBatch0004 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0011 ProofBatch0001 ProofBatch0009 ProofBatch0029 ProofBatch0018 ProofBatch0013 ProofBatch0030 ProofBatch0043 ProofBatch0060 ProofBatch0068 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0037 ProofBatch0059 ProofBatch0038 ProofBatch0042 ProofBatch0069 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0054 ProofBatch0051 ProofBatch0024 ProofBatch0023 ProofBatch0016 ProofBatch0015 ProofBatch0045 ProofBatch0046 ProofBatch0026 ProofBatch0019 ProofBatch0036 ProofBatch0149 ProofBatch0078 ProofBatch0079 ProofBatch0073 ProofBatch0039 ProofBatch0151 ProofBatch0063 ProofBatch0080 ProofBatch0152 ProofBatch0052 ProofBatch0095 ProofBatch0156 ProofBatch0021 ProofBatch0010 ProofBatch0157 ProofBatch0158 ProofBatch0160 ProofBatch0065 ProofBatch0119 ProofBatch0103 ProofBatch0053 ProofBatch0125 ProofBatch0061 ProofBatch0070 ProofBatch0035 ProofBatch0056 ProofBatch0049 ProofBatch0050 ProofBatch0040 ProofBatch0027 ProofBatch0062 ProofBatch0025 ProofBatch0020 ProofBatch0074 ProofBatch0064 ProofBatch0066 ProofBatch0041 ProofBatch0017 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0075 ProofBatch0084 ProofBatch0093 ProofBatch0089 ProofBatch0120 ProofBatch0090 ProofBatch0124 ProofBatch0077 ProofBatch0118 ProofBatch0129 ProofBatch0114 ProofBatch0104 ProofBatch0105 ProofBatch0094 ProofBatch0130 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0123 ProofBatch0076 ProofBatch0087 ProofBatch0131 ProofBatch0091 ProofBatch0099 ProofBatch0081 ProofBatch0083 ProofBatch0082 ProofBatch0072 ProofBatch0088 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0086 ProofBatch0085 ProofBatch0098 ProofBatch0138 ProofBatch0116 ProofBatch0117 ProofBatch0132 ProofBatch0135 ProofBatch0133 ProofBatch0111 ProofBatch0112 ProofBatch0137 ProofBatch0136 ProofBatch0141 ProofBatch0150 ProofBatch0140 ProofBatch0155 ProofBatch0159 ProofBatch0146 ProofBatch0147 ProofBatch0142 ProofBatch0144 ProofBatch0148 ProofBatch0134 ProofBatch0139 ProofBatch0096 ProofBatch0102 ProofBatch0110 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation Parameters.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.

Module QbQT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.
Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.
Import QnP.
Import Q5m Qapy QaqI QI7.
Import QzT.
Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.
Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.
Import Qalt QdS.
Import list.
Import Qakc.
Open Scope N_scope.

Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.
Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.
Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.
Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.
Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.

Import Qa8X QMr QTg QgM Qgh.
Import Qbaj Qlt.
Import Qbbk QbcF.
Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.

Import QbBk QaRq QbEC QKS Qah QJ Qbbj.

Import Qyy QDB QE5 QaLB QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Import Qc4 Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Import Qbms QaGL Quo QMy QdJ Qa1u Qa2n.
Import QbER QbBy Qcd.
Local Opaque evaluate Yi.
Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Definition sourceBase:N:=2701131776.
 
Lemma YeKJ {F}(s t:state 64 F)h tab:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YcsV s h tab ->YcsV t h tab.
Proof.
intros M D B(ns & ord & pos & A1 & A2 & A3 & Each);exists ns,ord,pos;unfold Yaj,Yj in *;rewrite D,M.
split;[exact A1|split;[exact A2|split;[exact A3|]]];intros o L;destruct(Each o L)as(i & v & Oi & Vi & Alt);exists i,v.
split;[exact Oi|split;[exact Vi|]];destruct Alt as[Al|(r & q & C0 & C8 & Rr & Br & Rq & Bq)];[left;exact Al|right].
exists r,q;unfold Yj in *;rewrite M;split;[exact C0|split;[exact C8|]].
split;[exact(Yhs s t h r M D B Rr)|split;[exact Br|split;[exact(Yhs s t h q M D B Rq)|exact Bq]]].
Qed.
Theorem Yjuq {F}(X Y:word 64->N->Prop)(start en z:state 64 F)v hp acc rows R out Q parts records zones bs r8 r24:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
evaluate(listbody,en)=(Some(panSem.Return v),z) ->
exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YWW z tab(YFm 24) /\exists h,YcsV z h tab.
Proof.
intros Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 Run.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in At,Run;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(sr & u1 & E1 & Run1 & Z1);clear Run.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(cp & u2 & E2 & Run2 & Z2);clear Run1.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(iv & u3 & E3 & Run3 & Z3);clear Run2.
assert(Siv:One=shape_of iv)by(cbn[eval]in E3;injection E3 as <-;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 Siv))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")iv _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3 Siv.
destruct(seq_split _ _ s3 u3 _ Run3 ltac:(vm_compute;reflexivity)(or_intror(ex_intro _ v eq_refl)))as(s4 & Lp1 & Run4);clear Run3.
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;destruct(returned_decl _ _ _ _ _ _ _ Run4)as(ar & u5 & E5 & Run5 & Z5);clear Run4.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
clearbody s5;assert(Ok:Some(panSem.Return v)=None \/exists w,Some(panSem.Return v)=Some(panSem.Return w))by(right;exists v;reflexivity).
destruct(seq_split _ _ s5 u5 _ Run5 eq_refl Ok)as(s6 & A6 & Run6);destruct(seq_split _ _ s6 u5 _ Run6 eq_refl Ok)as(s7 & A7 & Run7).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & _ & ->);destruct(YIl _ _ _ _ A7)as(c7 & _ & ->).
set(s7:=set_var(strlit "i")c7 _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
clearbody s7;destruct(seq_split _ _ s7 u5 _ Run7 ltac:(vm_compute;reflexivity)Ok)as(s8 & Lp2 & Run8).
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
pose proof Cat8 as(M8 & _ & (hp' & rows' & Q' & parts' & records' & zones' & _ & Rd' & Wc') & Keep8).
destruct(YfdA X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8(n2w 0))as(E' & T).
assert(S0:sem s8 hp' rows' R out Q' records' zones'(n2w 0)[]s8).
{ pose proof(YcPk X s8 hp' acc rows' R out Q' records' zones' Rd' M8)as E0;pose proof E0 as(_ & _ & _ & (h & H & _) & _);split;[exact E0|exists h;split;[exact H|intros x c[]]]. }
destruct(proj2(T s8 u5 _ S0 Run8)v eq_refl)as(Enc & _).
pose proof Wc' as(Dir & _);pose proof Dir as(_ & Name & _ & _ & Index & _).
pose proof(YezH s8 hp' acc parts' _ Index)as Piece.
pose proof(Ybin X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' _ _(or_introl Piece))as Away.
assert(Room:w2n acc+88<=w2n hp')by exact(Yf87 s8 hp' acc parts' _ Index).
pose proof(Ybtu s8 hp' R out records' zones' u5 acc 88 24 Enc Away Room ltac:(vm_compute;discriminate))as Cell.
destruct(YeoM s8 hp' acc parts' records' zones' M8 Dir)as(_ & pos & (Dom & Slot) & Le).
pose proof Enc as(Mu & _ & Gl & _).
exists acc;split;[rewrite Z1,Z2,Z3,Z5;change(FLOOKUP(globals u5)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gl by discriminate;exact Name|].
split;[|exists hp';rewrite Z1,Z2,Z3,Z5;apply(YeKJ u5);[reflexivity|reflexivity|reflexivity|];exact(YiA8 X Y s8 hp' acc rows' R out Q' parts' records' zones' Rd' Wc' M8 u5 Enc)].
exists pos;split;[|exact Le].
rewrite Z1,Z2,Z3,Z5;split;[change(memaddrs u5(acc+n2w 24)%w);rewrite(proj2 Mu),<-(proj2 M8);exact Dom|change(Yj u5 acc 24=panSem.Word pos);rewrite Cell;exact Slot].
Qed.
End QbQT.

Module QbL4.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 Qb6 Qb3 Qml QpT QaLB QAL Qa4U QaFc QaRs QaVK Qa6c Qa7K Qbhd QaVI.
Import Qbda QJ Qei QJ9.

Import QjV Qgi Qgl QmQ.
Open Scope N_scope.
Import Qbx5.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition Ybhs(w:world) (t o:word 64):word 64:=YgV w(YgV w(t+n2w 40)+(YgV w(YgV w(t+n2w 48)+o*n2w 8)*n2w 32+n2w 8))%w.
Definition names(w:world) (vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with
| [panSem.Val(Word t);panSem.Val(Word o)],panSem.RStruct[panSem.Val(Word a);_;panSem.Val(Word c)]=>a<>n2w 0 ->w2n o<w2n(YgV w(t+n2w 24)%w) /\c=Ybhs w t o
| _,_=>True end.
Definition Yb1O:spec:=fun vs w kx kr=>(forall k,k<=100 ->kx k) /\forall v k,k<=100 ->item_result v ->(match vs with[panSem.Val(Word t);panSem.Val(Word o)]=>YaKz t o w|_=>True end) ->names w vs v ->kr v w k.
Theorem Ygdm F:@spec_ok F(strlit "htab_item")Yb1O.
Proof.
eapply(body_ok F[]20 _ _ _(Yh guestFn_htab_item));[exact specs_nil|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|[[o]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_htab_item;walk;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|eexists _,_,_;reflexivity| |].
- left;match goal with H:_<>_ |- _=>apply Yv4 in H;cbn[word_cmp]in H;rewrite YqS in H end.
destruct(N.ltb_spec(w2n o) (w2n(YgV w(t+n2w 24)%w)));[discriminate|assumption].
- intro Bad;contradiction(Bad eq_refl).
- right;assumption.
- intros _;split;[|reflexivity].
destruct(N.ltb_spec(w2n o) (w2n(YgV w(t+n2w 24)%w)))as[L|G];[exact L|exfalso].
assert(T:word_cmp NotLower o(YgV w(t+n2w 24)%w)=true)by(cbn[word_cmp];rewrite YqS;destruct(N.ltb_spec(w2n o) (w2n(YgV w(t+n2w 24)%w)));[lia|reflexivity]).
match goal with H:(if word_cmp NotLower _ _ then _ else _)=_ |-_=>rewrite T in H;discriminate H end.
Qed.
Definition check_table:specs:=[(strlit "htab_item",Yb1O);(strlit "htab_has",quiet Yaro);(strlit "udiv",Ygt YbqJ)].
Lemma price_in f n:sharp_listed sharp_rows f=Some n ->List.In(f,n)sharp_rows.
Proof. exact(Ye7B sharp_rows f n). Qed.
Lemma check_table_ok F:@Qi2.specs_ok F check_table.
Proof.
unfold check_table;tables.
- exact(Ygdm F).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_has")=Some(ps,(Yh guestFn_htab_has,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps & sh & D);refine(quiet_ok F 8 _ _ _ _ _ D _ _ _);[pose proof D as D2;vm_compute in D2;injection D2 as <- _;reflexivity| |vm_compute;reflexivity].
exact(QLz.Yc9v F _ _(price_in(strlit "htab_has")Yaro ltac:(vm_compute;reflexivity))_ _ _ D).
- assert(D:exists ps sh,FLOOKUP Yi(strlit "udiv")=Some(ps,(Yh guestFn_udiv,sh)))by(vm_compute;do 2 eexists;reflexivity).
destruct D as(ps & sh & D);refine(YyI F _ _ _ _ _ D _).
exact(QLz.Yc9v F _ _(price_in(strlit "udiv")YbqJ ltac:(vm_compute;reflexivity))_ _ _ D).
Qed.
 
Definition rowed(d:word 64) (k:N):Prop:=k=0 \/YRR<=w2n d /\w2n d+8*(k-1)+8<=YcQ.
Lemma rowed_step(d c:word 64):rowed d(w2n c) ->w2n c<1000000000000 ->ordinaryDomain(d+c*n2w 8)%w ->rowed d(w2n c+1).
Proof.
intros L Small A;apply Ya2V in A.
assert(Ec:w2n(c*n2w 8)%w=w2n c*8)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;apply N.mod_small;change(dimword 64)with wrap;unfold wrap;lia).
right;destruct L as[Z|[Lo Hi]].
- assert(E0:(c*n2w 8)%w=n2w 0)by(apply w2n_11;rewrite Ec,Z;reflexivity).
rewrite E0,(proj1 WORD_ADD_0)in A;rewrite Z;lia.
- assert(Es:w2n(d+c*n2w 8)%w=w2n d+w2n c*8)by(rewrite sum_value;rewrite Ec;[reflexivity|unfold wrap,YcQ in *;lia]).
rewrite Es in A;lia.
Qed.
Lemma rowed_cap d k:rowed d k ->k<=rows_cap.
Proof. unfold rowed,YRR,YcQ,rows_cap;lia. Qed.
 
Definition short(lim:N) (n:word 64):Prop:=lim=rows_cap \/w2n n<=lim.
Lemma round_step w t(i:word 64)lim:lim<=rows_cap ->rowed(YgV w(t+n2w 48)%w) (w2n i) ->w2n i<=lim ->short lim(YgV w(t+n2w 24)%w) ->
w2n i<w2n(YgV w(t+n2w 24)%w) ->YaKz t i w ->rowed(YgV w(t+n2w 48)%w) (w2n(i+n2w 1)%w) /\w2n(i+n2w 1)%w<=lim /\w2n(i+n2w 1)%w=w2n i+1.
Proof.
intros Cap L Le Sh G[Bad|A];[lia|].
assert(Ei:w2n(i+n2w 1)%w=w2n i+1)by(apply YahY;unfold rows_cap,half in *;lia).
pose proof(rowed_step _ i L ltac:(unfold rows_cap in *;lia)A)as N1;rewrite Ei;split;[exact N1|split;[|reflexivity]].
destruct Sh as[->|Sh];[exact(rowed_cap _ _ N1)|lia].
Qed.
Ltac cwalk:=repeat first[match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota | |- Yb1O _ _ _ _=>unfold Yb1O;cbv beta iota end|progress lwalk].
Definition check_round:N:=1255862680000.
Definition check_loop k:=loop_at k(Yh guestFn_validate_block_access_list_gas_limit).
Ltac show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Definition slot_env(j rcap sr sc ad s i cap items g:panSem.v 64):env:=[(strlit "j",j);(strlit "rcap",rcap);(strlit "sr",sr);(strlit "sc",sc);(strlit "ad",ad);(strlit "s",s);(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
Theorem slots_check n lim(sr:word 64)sc ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->short lim(YgV w(sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+check_round*(lim+1) ->kx k) ->
(forall(j it':word 64)k,k<=h+10+check_round*(lim+1) ->kn(slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g)w k) ->
goes check_table(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Sh Ha Hx Hn;show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr)sc ad s i cap(ValWord it')g /\
rowed(YgV w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+check_round*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,check_table;reduce.
split;[apply Hx;unfold after,check_round in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
cwalk;try solve[apply Hx;unfold after,check_round,Yaro in *;lia].
all:try reflexivity.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1 & N2 & N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,check_round,Yaro in *;lia]]].
+ apply Hn;unfold after,check_round in *;lia.
Qed.

 
Definition account_check(sub:N):N:=200+check_round*(sub+1).
Definition accounts_env(i cap items g:panSem.v 64):env:=[(strlit "i",i);(strlit "cap",cap);(strlit "items",items);(strlit "block_gas_limit",g)].
 
Definition reads_short(w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n(YgV w(t+n2w 24)%w) ->ordinaryDomain(Ybhs w t o+n2w 0)%w ->ordinaryDomain(Ybhs w t o+n2w 8)%w ->short sub(YgV w(YgV w(Ybhs w t o+n2w 8)+n2w 24)%w).
Theorem accounts_check n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->
short lim(YgV w(t+n2w 24)%w) ->reads_short w t sub ->a<=h ->
(forall k,k<=h+10+account_check sub*(lim+1) ->kx k) ->
(forall(i it':word 64)k,k<=h+10+account_check sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g)w k) ->
goes check_table(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g /\
rowed(YgV w(t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+account_check sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,check_table;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:account_check sub*(lim+1)=account_check sub*lim+account_check sub)by lia.
assert(Mono:account_check sub*w2n i<=account_check sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(QaFc.signed_true i _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Mono1:account_check sub*(w2n i+1)<=account_check sub*lim+account_check sub)by lia.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1 & N2 & N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slots_check with(lim:=sub) (h:=a1);[exact CapS|(match goal with N:names w[panSem.Val(Word t);panSem.Val(Word i)] (panSem.RStruct[panSem.Val(Word ?x);_;_]),Z:(if word_cmp NotEqual ?x(n2w 0)then _ else _)<>_ |- _=>
let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0)by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);destruct(N Nz)as[Lt ->];apply(ShS i Lt);assumption end)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,account_check in *;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
cwalk.
all:try solve[apply Hx;unfold after,account_check in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold account_check in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition check_cap(lim sub:N):N:=5000+account_check sub*(lim+1).
Definition count_short(w:world) (lim:N):Prop:=forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->short lim(YgV w(t+n2w 24)%w).
Theorem check_goes lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->reads_short w t sub) ->(forall k,k<=check_cap lim sub ->kx k) ->
goes check_table 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
cwalk.
all:try solve[apply Hx;unfold after,check_cap in *;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply accounts_check with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,check_cap in *;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,check_table;reduce.
cwalk.
all:solve[apply Hx;unfold after,check_cap,YbqJ in *;lia].
Qed.
End QbL4.

Module QbBz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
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
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.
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
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.


Import Qa3 QJ Qax QQ Qaa QaKb Qa2o QazT Qtr QbcI.
Open Scope N_scope.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qcd Qd0 Qyy Qav0 Qag5 QbL4.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation checkbody:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
 
Theorem YiGc(start caller z:St)v ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbO caller bo arr pl rows n bs cell ->YbTb caller bs low arr ->
evaluate(listbody,set_locals ls(dec_clock caller))=(Some(panSem.Return v),z) ->
exists tab,FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord tab) /\YWW z tab(YFm 24) /\exists h,YcsV z h tab.
Proof.
intros Ms Bs At Mc Cat Ready Run;set(en:=set_locals ls(dec_clock caller))in *.
destruct(YcJf caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaC]) ->exists r,YaP caller bs row r /\Yay caller hq r /\forall b m,YV r b m ->X b m /\Y b m).
{ intros row In;destruct(YbCZ caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaO caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaC]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaC]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.Yv r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.Yv r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(Yjuq X Y start en z v hq acc grows R out Q parts records zones bs r8 r24 Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24 Run).
- exact(YOV X caller en hq acc grows R out Q eq_refl Rd).
- exact(YapL X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
Qed.
 
Definition key_rows:N:=Eval vm_compute in YFm 32.
Lemma YeDD {F}(s:state 64 F)h r:mapped s ->YaM s h r ->Yas r=32 ->YWW s(Qar.Yv r)key_rows.
Proof.
intros M(Ready & _)B;pose proof(YdBq s h r M Ready)as Cnt;refine(YfH4 _ _ _ _ _ Cnt).
destruct Ready as(_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _)).
pose proof Lay as(_ & _ & _ & _ & Wide & _);rewrite B in Wide.
change key_rows with((2952790016-2701131776-88)/(32+40)-1);unfold YFm;apply N.sub_le_mono_r;apply N.div_le_compat_l;lia.
Qed.






Lemma YhY8 {F}(y caller:state 64 F)site args:lreach list_site y site caller ->YJ site check_name args ->
exists ll lt body v z,QJ.entry_call y(strlit "build_block_access_list_rlp")[]body ll lt /\
evaluate(body,set_locals ll(dec_clock y))=(Some(panSem.Return v),z) /\globals caller=globals z /\memory caller=memory z /\memaddrs caller=memaddrs z /\be caller=be z.
Proof.
intros L Here;destruct check_shapes as((k & sh & E) & (xs & C) & No & _);rewrite E in L.
destruct(QazT.lreach_first _ _ _ _ L)as[(-> & _)|(r & u & Step & Rest)].
{ destruct Here as(Bad & _);discriminate Bad. }
inversion Step as[| | | | | | |k1 s1 f1 a1 q1 st1 bd ll lt v1 u1 Enter1 Run1 S1 S2];subst.
assert(caller=set_var k v1(set_locals(locals y)u1))as ->.
{ destruct(QazT.lreach_seq _ _ _ _ _ _ _ Rest Here)as[A|(t & _ & A)].
- rewrite C in A;destruct(QazT.lreach_first _ _ _ _ A)as[(_ & ->)|(r2 & u2 & Bad & _)];[reflexivity|inversion Bad].
- pose proof(QazT.YaIx _ _ _ _ _ _ A Here)as Yes;rewrite No in Yes;discriminate Yes. }
eexists ll,_,bd,v1,u1;split;[exact Enter1|split;[exact Run1|split;[reflexivity|split;[reflexivity|split;reflexivity]]]].
Qed.
End QbBz.

Module Qbmv.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
 
Theorem Yd3N {F} (s t:state 64 F)tab nodes root live tag size ret k price:
mapped s -> Ya s(strlit "t")tab -> Yaj s tab 0(n2w size) ->
Yaj s tab 40 nodes -> Yaj s tab 56 root ->
(root<>n2w 0 ->Yqv s nodes(n2w size*n2w 8)%w live tag /\ live root) -> size+32<dimword 64 ->
YbJ5 size root=Some price -> evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_has)s=Some k -> k<=price.
Proof.
intros M T Len Nodes Root Tree Fit Quote E W;unfold YbJ5 in Quote;destruct(YXh size)as[p|]eqn:P;try discriminate Quote.
change(Some(3+YMl root(size*8)+(31+p))=Some price)in Quote.
rewrite YiZ8 in E,W;destruct(Yczn _ _ _ _ _ _ _ _ _ E W)as
(vs & b & ls & sh & rv & z & fin & j & h & Args & L & Call & J & Tail & H & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;destruct(FLOOKUP(locals s)(strlit "key"));try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Price:j<=YMl root(size*8)).
{ eapply(YcW8 entry tab(n2w size)nodes root live tag(size*8)M eq_refl);[| | |exact Call|discriminate|exact J].
- intros off w[[= -> ->]|[[= -> ->]|[= -> ->]]];assumption.
- exact Tree.
- rewrite w2n_n2w,N.mod_small by lia;lia. }
pose proof(YzV entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Eq:cont=set_clock(clock cont) (set_var(strlit "leaf")rv s))by(apply YaYU;[reflexivity|exact Frame]).
assert(T0:Ya cont(strlit "t")tab)by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof(YiZ9 cont fin tab size ret h p(YP _ entry _ _ Call M)T0 ltac:(rewrite Eq;exact Len)Fit P Tail H).
change(3+(j+h)<=price);assert(price=3+YMl root(size*8)+(31+p))by congruence;lia.
Qed.

Definition YaO1:N:=Eval vm_compute in match YbJ5 32(n2w 1)with Some p=>p|None=>0 end.
Lemma Ygfs(root:word 64):exists p,YbJ5 32 root=Some p /\p<=YaO1.
Proof.
assert(C:exists c,YXh 32=Some c)by(vm_compute;eexists;reflexivity).
destruct C as(c & C);unfold YbJ5;rewrite C;eexists;split;[reflexivity|].
assert(Top:3+YMl(n2w 1)(32*8)+(31+c)<=YaO1).
{ vm_compute in C;injection C as <-;vm_compute;discriminate. }
refine(N.le_trans _ _ _ _ Top);unfold YMl,Ya51.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;destruct(bool_decide(root=n2w 0));unfold Ycq2;lia.
Qed.
End Qbmv.

Module QbEX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 Qb6 Qb3 Qml QpT QaLB QAL Qa4U QaFc QaRs QaVK Qa6c Qa7K Qbhd QaVI.
Import Qbda QJ Qei QJ9.

Import QjV Qgi Qgl QmQ.
Open Scope N_scope.

Import Qbx5 QbL4 Qbmv QgP QaI.
Local Opaque evaluate Yi source_work.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition quick_table(w:world) (t:word 64):Prop:=forall F(s:state 64 F),mapped s ->YLW s w ->exists nodes root live tag,
Yaj s t 0(n2w 32) /\Yaj s t 40 nodes /\Yaj s t 56 root /\(root<>n2w 0 ->Yqv s nodes(n2w 32*n2w 8)%w live tag /\live root).
Definition Ydyr:spec:=fun vs w kx kr=>(forall k,k<=Yaro ->kx k) /\forall v k,k<=Yaro ->(match vs with[panSem.Val(Word t);_]=>quick_table w t ->k<=YaO1|_=>True end) ->kr v w k.
Lemma YiZ6 F:@spec_ok F(strlit "htab_has")Ydyr.
Proof.
assert(D:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_has,One)))by(vm_compute;reflexivity).
pose proof(check_table_ok F(strlit "htab_has") (quiet Yaro)ltac:(reflexivity))as Q.
intros ps body sh D' s w vs kx kr M W L Sh[Hx Hr]r t k E Nt K.
pose proof D' as D2;rewrite D in D2;injection D2 as <- <- <-.
destruct vs as[|v0[|v1[|? ?]]];try discriminate Sh.
pose proof(Q _ _ _ D' s w[v0;v1] (fun k0=>k0<=Yaro) (fun v2 w2 k0=>w2=w /\k0<=Yaro)M W L Sh(conj(fun k0 H=>H) (fun v2 k0 H=>conj eq_refl H))r t k E Nt K)as G.
destruct r as[[]|];try exact(Hx k G).
destruct G as(w' & Wt & -> & Le);exists w;split;[exact Wt|apply Hr;[exact Le|]].
destruct v0 as[[t0]|?|? ?];try exact I.
intro Qt;destruct(Qt F s M W)as(nodes & root & live & tag & S0 & S40 & S56 & Tree).
destruct(Ygfs root)as(p & Price & Lp);refine(N.le_trans _ _ _ _ Lp).
refine(Yd3N s t t0 nodes root live tag 32 _ k p M _ S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E K).
unfold Ya;rewrite L;vm_compute;reflexivity.
Qed.
Definition YbwH:specs:=[(strlit "htab_item",Yb1O);(strlit "htab_has",Ydyr);(strlit "udiv",Ygt YbqJ)].
Lemma Ykmp F:@Qi2.specs_ok F YbwH.
Proof.
pose proof(check_table_ok F)as T;unfold YbwH;tables.
- exact(Ygdm F).
- exact(YiZ6 F).
- exact(T(strlit "udiv") (Ygt YbqJ)ltac:(reflexivity)).
Qed.
Definition YbMW:N:=Eval vm_compute in YaO1+2812.
Ltac row_fact R:=match goal with N:names _[panSem.Val(Word _);panSem.Val(Word ?i)] (panSem.RStruct[panSem.Val(Word ?x);_;_]),Z:(if word_cmp NotEqual ?x(n2w 0)then _ else _)<>_ |- _=>
let Nz:=fresh "Nz" in assert(Nz:x<>n2w 0)by(let Q:=fresh in intro Q;rewrite Q in Z;apply Z;reflexivity);
let Lt:=fresh "Lt" in let Eq:=fresh "Eq" in destruct(N Nz)as[Lt Eq];try rewrite Eq in *;apply(R i Lt);assumption end.
Ltac quick_cwalk:=repeat first[match goal with |- quiet _ _ _ _ _=>unfold quiet;cbv beta iota | |- Yb1O _ _ _ _=>unfold Yb1O;cbv beta iota | |- Ydyr _ _ _ _=>unfold Ydyr;cbv beta iota end|progress lwalk].
Ltac quick_show_check:=cbv beta iota zeta delta[check_loop inner loop_at whiles List.app List.nth guestFn_validate_block_access_list_gas_limit Yh panLang.body].
Theorem Ykmu n lim(sr sc:word 64)ad s i cap(it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->quick_table w sc ->short lim(YgV w(sr+n2w 24)%w) ->a<=h ->
(forall k,k<=h+10+Yaro+YbMW*(lim+1) ->kx k) ->
(forall(j it':word 64)k,k<=h+10+YbMW*(lim+1) ->kn(slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it')g)w k) ->
goes YbwH(Nat.add 20 n) (inner 0(check_loop 0)) (slot_env(ValWord(n2w 0)) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap Qt Sh Ha Hx Hn;quick_show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j it':word 64,l0=slot_env(ValWord j) (ValWord(YgV w(sr+n2w 24)%w)) (ValWord sr) (ValWord sc)ad s i cap(ValWord it')g /\
rowed(YgV w(sr+n2w 48)%w) (w2n j) /\w2n j<=lim /\a0<=h+YbMW*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & j & it' & -> & Ro & Lj & Co);unfold slot_env,YbwH;reduce.
split;[apply Hx;unfold after,YbMW in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
quick_cwalk;repeat match goal with H:quick_table _ _ ->_ |- _=>specialize(H Qt)end;try solve[apply Hx;unfold after,YbMW,YaO1,Yaro in *;lia].
all:try reflexivity.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w sr j lim Cap Ro Lj Sh G1 R)as(N1 & N2 & N3)end.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after,YbMW,YaO1 in *;lia]]].
+ apply Hn;unfold after,YbMW in *;lia.
Qed.

 
Definition YasH(sub:N):N:=200+YbMW*(sub+1).
 
Definition rows_ready(w:world) (t:word 64) (sub:N):Prop:=forall o,w2n o<w2n(YgV w(t+n2w 24)%w) ->ordinaryDomain(Ybhs w t o+n2w 0)%w ->ordinaryDomain(Ybhs w t o+n2w 8)%w ->
quick_table w(YgV w(Ybhs w t o+n2w 0)%w) /\short sub(YgV w(YgV w(Ybhs w t o+n2w 8)+n2w 24)%w).
Theorem Ykml n lim sub(t:word 64) (it:word 64)g w a(kx:N ->Prop)kb kn kr h:lim<=rows_cap ->sub<=rows_cap ->wg w(strlit "bal_accounts")=Some(ValWord t) ->
short lim(YgV w(t+n2w 24)%w) ->rows_ready w t sub ->a<=h ->
(forall k,k<=h+10+Yaro+YasH sub*(lim+1) ->kx k) ->
(forall(i it':word 64)k,k<=h+10+YasH sub*(lim+1) ->kn(accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g)w k) ->
goes YbwH(Nat.add 60 n) (check_loop 0) (accounts_env(ValWord(n2w 0)) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it)g)w a kx kb kn kr.
Proof.
intros Cap CapS Gl Sh ShS Ha Hx Hn;quick_show_check;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists i it':word 64,l0=accounts_env(ValWord i) (ValWord(YgV w(t+n2w 24)%w)) (ValWord it')g /\
rowed(YgV w(t+n2w 48)%w) (w2n i) /\w2n i<=lim /\a0<=h+YasH sub*w2n i)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|split;lia]]].
- intros l0 w2 a0(-> & i & it' & -> & Ro & Li & Co);unfold accounts_env,YbwH;reduce;rewrite ?Gl;cbv beta iota.
assert(Room:YasH sub*(lim+1)=YasH sub*lim+YasH sub)by lia.
assert(Mono:YasH sub*w2n i<=YasH sub*lim)by(apply N.mul_le_mono_l;exact Li).
split;[apply Hx;unfold after in *;lia|split;intro G].
+ destruct(QaFc.signed_true i _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Mono1:YasH sub*(w2n i+1)<=YasH sub*lim+YasH sub)by lia.
quick_cwalk.
all:try solve[apply Hx;unfold after,YasH in *;lia].
all:try reflexivity.
all:try match goal with E:Some _=Some ?v |- _=>is_var v;injection E as <-;unfold panSem.ValWord in *;cbv beta iota in * end.
all:match goal with R:YaKz _ _ _ |- _=>destruct(round_step w t i lim Cap Ro Li Sh G1 R)as(N1 & N2 & N3)end.
2:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold YasH in *;lia]]].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply Ykmu with(lim:=sub) (h:=a1);[exact CapS|match goal with |- quick_table _ _=>row_fact ShS end|row_fact ShS|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,YasH in *;lia|]end.
intros j it2 k2 Hk2;unfold slot_env;reduce.
quick_cwalk.
all:try solve[apply Hx;unfold after,YasH in *;lia].
all:try reflexivity.
all:eexists _,_;split;[reflexivity|split;[exact N1|split;[exact N2|rewrite N3;unfold after in *;unfold YasH in *;lia]]].
+ apply Hn;unfold after in *;lia.
Qed.
 
Definition Ycw2(lim sub:N):N:=5000+Yaro+YasH sub*(lim+1).
Theorem Ykmo lim sub g w(kx:N ->Prop):lim<=rows_cap ->sub<=rows_cap ->count_short w lim ->(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->rows_ready w t sub) ->(forall k,k<=Ycw2 lim sub ->kx k) ->
goes YbwH 100(Yh guestFn_validate_block_access_list_gas_limit) [(strlit "block_gas_limit",g)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Cap CapS Sh ShS Hx;unfold guestFn_validate_block_access_list_gas_limit.
quick_cwalk.
all:try solve[apply Hx;unfold after,Ycw2 in *;lia].
match goal with E:wg w _=Some(panSem.Val(Word ?t)) |- goes _ _ _ _ _ ?a1 _ _ _ _=>
eapply Ykml with(lim:=lim) (sub:=sub) (h:=a1);[exact Cap|exact CapS|exact E|exact(Sh t E)|exact(ShS t E)|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;unfold after,Ycw2 in *;lia|]end.
intros i it2 k2 Hk2;unfold accounts_env,YbwH;reduce.
quick_cwalk.
all:solve[apply Hx;unfold after,Ycw2,YbqJ in *;lia].
Qed.
End QbEX.

Module Qbvp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import panLang.
Import extra.
Import alignment.
Import QMH Qb2 QT Qb7 Qai QJ QeW Qaa QN QG Qlz.
Import words.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import asm.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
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
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.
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
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.


Import Qa3 QJ Qax QQ Qaa QaKb Qa2o QazT Qtr QbcI.
Open Scope N_scope.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qcd Qd0 Qyy Qav0 Qag5 QbL4.
Import QbBz Qbmv QbEX QnD QVm Qja QgP Qbd QcD QFL.

Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation checkbody:=(Yh guestFn_validate_block_access_list_gas_limit).
Local Abbreviation block:=(Yh guestFn_execute_block).
Local Abbreviation check_name:=(strlit "validate_block_access_list_gas_limit").
 
Lemma YczM(t:word 64):ordinaryDomain(t+n2w 48)%w ->ordinaryDomain(t+n2w 64)%w ->ordinaryDomain(t+n2w 56)%w.
Proof.
intros A B;assert(Top:w2n(t+n2w 64)%w+8<=33806089704)by exact(proj2(Qiz.YBS _ B));unfold ordinaryDomain in *;apply pan_globalsProof.in_addresses in A as(i & E & Li);apply pan_globalsProof.in_addresses.
change(i<3888119741)in Li;change((t+n2w 48)%w=(n2w sourceBase+n2w i*n2w 8)%w)in E.
assert(Up:forall d,(t+n2w(48+d))%w=(n2w(sourceBase+i*8+d):word 64)).
{ intro d;rewrite <-word_add_n2w,WORD_ADD_ASSOC,E,word_mul_n2w,!word_add_n2w;reflexivity. }
pose proof(Up 16)as U;change(48+16)with 64 in U;rewrite U,w2n_n2w in Top;change(dimword 64)with 18446744073709551616 in Top;change sourceBase with 2701131776 in Top.
rewrite N.mod_small in Top by lia.
exists(i+1);split;[|change(i+1<3888119741);lia].
change((t+n2w 56)%w=(n2w sourceBase+n2w(i+1)*n2w 8)%w);pose proof(Up 8)as V;change(48+8)with 56 in V;rewrite V,word_mul_n2w,word_add_n2w;f_equal;lia.
Qed.
 
Lemma Ye3A {F}(s0:state 64 F)h r w:mapped s0 ->wm w=memory s0 ->YaM s0 h r ->Yas r=32 ->quick_table w(Qar.Yv r).
Proof.
intros M0 Wm(Ready & Links)B G s M(Ws & _).
assert(Mem:memory s=memory s0)by exact(eq_trans Ws Wm).
assert(Dom:memaddrs s=memaddrs s0)by(rewrite(proj2 M),(proj2 M0);reflexivity).
assert(Slot:forall t off a,Yaj s0 t off a ->Yaj s t off a)by(intros t off a(D & C);unfold Yaj,Yj in *;rewrite Dom,Mem;exact(conj D C)).
destruct Links as[Empty|(pos & next & live & tag & slots & root & _ & Row)].
- destruct Ready as(_ & _ & _ & (_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & _)).
pose proof Lay as(_ & _ & _ & _ & _ & S0 & _ & _ & S40 & _ & S48);rewrite B in S0.
exists(array_nodes(table_arrays_at r)),(n2w 0),(fun _=>False),(fun _=>n2w 0).
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[|intro Bad;contradiction(Bad eq_refl)]]].
apply Slot;split;[|exact Empty].
pose proof(proj1 S48)as D48;pose proof(proj1(Head 64 next ltac:(auto)))as D64;rewrite(proj2 M0)in *;exact(YczM _ D48 D64).
- pose proof Row as(Lay & _ & _ & _ & _ & _ & (Index & _) & _).
destruct Index as(_ & _ & S0 & _ & S40 & _ & S56 & (Tree & Top & _) & _);rewrite B in S0,Tree.
exists(array_nodes(table_arrays_at r)),root,live,tag.
split;[exact(Slot _ _ _ S0)|split;[exact(Slot _ _ _ S40)|split;[exact(Slot _ _ _ S56)|]]].
intros _;split;[|exact Top].
unfold Yqv,Ykm,Yfa in *;rewrite Mem,Dom;exact Tree.
Qed.
Definition Ycw3:N:=Eval vm_compute in Ycw2 Yw3 key_rows.
Lemma YgJs:Ycw2 Yw3 key_rows=Ycw3 /\dead_cost checkbody<=Ycw3 /\Yw3<=rows_cap /\key_rows<=rows_cap.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma YhZf {F}(s:state 64 F):mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab(YFm 24) /\exists h,YcsV s h tab) ->
YbV s checkbody Ycw3.
Proof.
intros M(tab & Name & (pos & Slot & Le) & h & ns & ord & pos' & (_ & Cp) & (_ & Cn) & (_ & Co) & Each);rewrite Ydgm in Le.
destruct(YbAP F s[strlit "block_gas_limit"])as(vs & L & En).
destruct vs as[|g[|? ?]];try discriminate L.
refine(goes_work F YbwH 100 checkbody s _ Ycw3(Ykmp F)M En _);intros w(Wm & Wg);destruct Slot as(_ & Slot).
destruct YgJs as(Val & _ & Cap & CapK).
assert(At:forall a x,memory s a=panSem.Word x ->YgV w a=x)by(intros a x Eq;unfold YgV;rewrite <-Wm,Eq;reflexivity).
refine(Ykmo Yw3 key_rows g w _ Cap CapK _ _ _).
- intros t G;right;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Slot);exact Le.
- intros t G o Lt D0 D8;rewrite <-Wg,Name in G;injection G as <-;rewrite(At _ _ Cp)in Lt.
destruct(Each o Lt)as(i & v & Oi & Vi & Alt).
assert(Nv:Ybhs w tab o=v).
{ unfold Ybhs;rewrite(At _ _ Cn),(At _ _ Co);change(ord+o*n2w 8)%w with(Ye8 ord o);rewrite(At _ _ Oi);exact(At _ _ Vi). }
rewrite Nv in *;destruct Alt as[Low|(r & q & C0 & C8 & Rr & Br & Rq & Bq)].
+ exfalso;apply Qyy.Ya2V in D0;rewrite(proj1 WORD_ADD_0)in D0;unfold Qyy.YRR in D0;lia.
+ split;[rewrite(At _ _ C0);exact(Ye3A s h r w M(eq_sym Wm)Rr Br)|right].
destruct(YeDD s h q M Rq Bq)as(cn & (_ & Cc) & Lc);rewrite(At _ _ C8),(At _ _ Cc);exact Lc.
- intros k K;rewrite <-Val;exact K.
Qed.
Theorem Yhtp:phase_ok AccessCheck Ycw3.
Proof.
destruct YgJs as(Val & Dead & _).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YbWP Yf7)))).
intros input ctxt s0 k(D & (_ & Sites & _) & Arch & Meter & Runs & _)en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)Dead). }
destruct(YgLn start en(proj1 M)At)as(e & site & caller & args & ls & rt & Block & Path0 & Here & Enter & En);subst en.
change(clock caller-1<>0)in Live.
destruct check_shapes as(_ & _ & _ & Mark).
destruct(YBI list_mark check_name block list_site e caller site args Mark Path0 Here)as(y & PathY & Ly).
pose proof(Yn _ _ _ _ _ _ Block(Yac _ _ _ _(YEt _ _ _ _ _ PathY)))as Ry.
pose proof(path_mapped _ _ _ _ M Ry)as My.
pose proof(YaH _ _ _ _(Yac _ _ _ _ Ly))as Ty.
destruct(YhY8 y caller site args Ly Here)as(ll & lt & body & v & z & Eq0 & Run & Gl & Mem & Dom & Bem).
pose proof(Qaud.Y1v y _[]body ll lt listbody My Eq0 ltac:(vm_compute;do 2 eexists;reflexivity))as ->.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry YcWh Eq0)as Rl.
destruct(Ygjr _ _ _ Run)as(bs & Gb);change(FLOOKUP(globals y)(strlit "bs")=Some(ValWord bs))in Gb.
pose proof(QbQz.YbS9 input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch y[]ll lt bs Rl Eq0 ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+YH):word 64).
assert(Lw:w2n low=w2n lg+YH)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists y[]ll lt bs bo arr lg low Rl Eq0 ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
destruct(YiGc start y z v ll bs bo arr pl rows n cell low M(Yad _ _ _ D)Rl My Cat Ready Run)as(dir & Name & (pos & (Sd & Sc) & Le) & h & Rec).
refine(YhZf _ Me _ r t j E Good Work).
exists dir;split;[change(FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord dir));rewrite Gl;exact Name|].
split;[|exists h;apply(YeKJ caller);[reflexivity|reflexivity|reflexivity|exact(YeKJ z caller h dir Mem Dom Bem Rec)]].
exists pos;split;[|exact Le];split;[change(memaddrs caller(dir+n2w 24)%w);rewrite Dom;exact Sd|].
unfold Yj in *;change(memory caller(dir+n2w 24)%w=panSem.Word pos);rewrite Mem;exact Sc.
Qed.
End Qbvp.

Module QbBA.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QN QJ Qax Qbi.
Definition Ya5F(p:prog 64):=match p with Dec x _ _(Dec y _ _(DecCall z _ _ _ _))=>bool_decide(x=strlit "stride" /\ y=strlit "n" /\ z=strlit "out")|_=>false end.
Definition YaH2(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit["alloc";"bal_sort_gt";"bit_length64";"bswap64";"heap_mark";"heap_release";"htab_find_leaf";"htab_get";"htab_has";"memcpy";"memeq";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_put_u256";"rlp_write_header";"sort_elems";"trap_with";"u256_bit_length";"u256_byte_length";"u256_from_be";"u256_limb";"u256_to_be_min"]).
Lemma YaWz:List.forallb(YaE Ya5F YaH2)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_mark(p:prog 64):=match p with Dec x _ _(DecCall y _ f _(Seq _(DecCall z _ _ _ _)))=>bool_decide(x=strlit "p" /\ y=strlit "w" /\ f=strlit "rlp_encode_bytes" /\ z=strlit "mark")|_=>false end.
Definition YalS(f:funname):=List.existsb(fun k=>bool_decide(f=k))(List.map strlit["add_storage_read";"add_touched_account";"alloc";"bal_ensure_account";"bal_sort_gt";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_keys";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"lst_new";"memcpy";"memeq";"rlp_be_len";"rlp_encode_list_header";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"sort_elems";"trap_with"]).
Lemma YVq:List.forallb(YaE account_mark YalS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbBA.

Module Qa6f.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QJ Qi2.
 
Section Scoped.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition spec_ok(f:mlstring) (Sp:spec):Prop:=forall ps body sh,FLOOKUP Yi f=Some(ps,(body,sh)) ->
forall(s:state 64 F)w vs kx kr,reached root start body s ->mapped s ->YLW s w ->locals s=FEMPTY |++ ZIP(map fst ps,vs) ->
List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->
forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->
match r with Some(panSem.Return v)=>exists w',YLW t w' /\kr v w' k|_=>kx k end.
Definition specs_ok(T:specs):=forall f Sp,YaEl f T=Some Sp ->spec_ok f Sp.
Lemma specs_nil:specs_ok[].
Proof. intros f Sp H;discriminate H. Qed.
Lemma specs_cons f Sp T:spec_ok f Sp ->specs_ok T ->specs_ok((f,Sp)::T).
Proof. intros A B g R;cbn[YaEl];destruct(YfA g f)as[->|];[intros[= <-];exact A|apply B]. Qed.
Lemma call_paid T f args(s:state 64 F)e0 w kx kr vs body ls sh k r t:specs_ok T ->reached root start body(set_locals ls(dec_clock s)) ->mapped s ->env_is s e0 ->YLW s w ->
evs e0 w args(fun vs=>YaF0 T f vs w kx kr) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
match r with Some(panSem.Return v)=>exists w',YLW t w' /\kr v w' k|_=>kx k end.
Proof.
intros Ts At M E W H V L Run Nt K;pose proof(YfU0 s e0 w args _ vs M E W H V)as C;unfold YaF0 in C.
destruct(YaEl f T)as[Sp|]eqn:Q;[|destruct C].
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f Sp Q ps b ret D(set_locals _(dec_clock s))w vs kx kr At M W eq_refl _ C r t k Run Nt K).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Ltac here W:=pay W;rewrite ?N.add_0_r.
Ltac bad E W Hx:=injection E as <- <-;here W;exact Hx.
Ltac use_ev V H H1:=match type of V with eval ?s ?e=Some ?v=>match goal with M:mapped s,E0:env_is s ?l,W0:YLW s ?w |- _=>
pose proof(Yern s l w M E0 W0 e _ v H V)as H1;cbn beta in H1 end end.
Definition rest_ok(R:rest):=forall p(s:state 64 F)e0 w a kx kb kn kr,reached root start p s ->mapped s ->env_is s e0 ->YLW s w ->
R p e0 w a kx kb kn kr ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->
outcome r t(a+k)kx kb kn kr.
Theorem vc_sound T R:specs_ok T ->rest_ok R ->rest_ok(vc T R).
Proof.
intros Ts Rs;unfold rest_ok;fix IH 1;intros p s e0 w a kx kb kn kr At M E0 W0 H r t k E Nt W.
destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];
cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite <-!Ycvy in H;try solve[destruct H].
8:exact(Rs _ _ _ _ _ _ _ _ _ At M E0 W0 H r t k E Nt W).
all:rewrite Ybn in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- <-;here W;exists e0,w;auto.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
destruct(bool_decide _)eqn:Sh;[|bad E W Hx].
rewrite <-Ybn in W.
change(set_locals(locals s |+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaQ YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[o u]eqn:B;injection E as <- <-.
use_ev V H H1.
apply YdDt;eapply YPx;[exact(IH p(set_var x v s) ((x,v)::e0)w _ _ _ _ _(reached_child _ _ _ _ _ _ At(dec_run x sh e p s v V ltac:(apply bool_decide_spec in Sh;congruence)))M(YdtO s e0 x v E0)W0 H1 o u j B Nt J)|lia].
- destruct vk;destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;
try(bad E W Hx);use_ev V H H1;
(destruct(is_valid_value _ _ _ _);[|bad E W Hx]);
injection E as <- <-;here W;cbn[outcome set_kvar].
+ exists(upd x v e0),w;split;[apply YdtR;exact E0|split;[exact W0|exact H1]].
+ exists e0,(YbmE w x v);split;[exact E0|split;[|exact H1]].
split;[exact(proj1 W0)|intro y;cbn[set_global set_globals globals YbmE wg];rewrite FLOOKUP_UPDATE].
destruct(YfA x y),(decide(x=y));try congruence;apply(proj2 W0).
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct(mem_stores _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
injection E as <- <-;here W;cbn[outcome].
destruct v as[[u]|vs|nm fs];[|exists e0,(YbSx w m);split;[exact E0|split;[exact(Yd6a s w m W0)|exact(H2 m)]]..].
cbn[flatten mem_stores]in St;unfold mem_store in St;rewrite(proj2 M)in St;destruct(classical_dec _)as[Dm|];[|discriminate St].
injection St as <-;exists e0,(stored w c u);split;[exact E0|split;[|exact(H2 Dm)]].
split;[|exact(proj2 W0)];cbn[set_memory memory stored wm].
apply functional_extensionality;intro y;rewrite <-(proj1 W0);unfold combin.UPDATE;destruct(decide _);reflexivity.
- destruct H as[Hx H].
destruct(eval s d)as[dv|]eqn:D;[|bad E W Hx];use_ev D H H1.
destruct dv as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx];use_ev V H1 H2.
destruct v as[[u]|vs|nm fs];try(bad E W Hx).
destruct(mem_store_byte _ _ _ _ _)as[m|]eqn:St;[|bad E W Hx].
assert(B:YA6 c)by(unfold mem_store_byte in St;rewrite(proj2 M)in St;destruct(memory s _);destruct(classical_dec _)as[Dm|];[exact Dm|discriminate St]).
injection E as <- <-;here W;exists e0,(YbSx w m);split;[exact E0|split;[exact(Yd6a s w m W0)|exact(H2 B m)]].
-
destruct(evaluate(p,s))as[o u]eqn:A;destruct(YaQ YI p s)as[j J].
assert(No:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
pose proof(IH p s e0 w _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))M E0 W0 H o u j A No J)as Out.
destruct o as[o|].
+ cbn beta iota in W;rewrite <-?Ybn,J in W;injection E as <- <-;pay W;refine(YPx _ _ _ _ _ _ _ _(_:outcome _ _(a+YI(Seq p q)+j)_ _ _ _)_);[destruct o;exact Out|lia].
+ cbn beta iota in W;rewrite <-?Ybn,J in W;destruct(YaQ YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' & w' & E' & W' & H').
eapply YPx;[exact(IH q u l' w' _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)) (YP _ _ _ _ A M)E' W' H' r t h E Nt Hh)|lia].
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb]in E,W;rewrite <-Ybn in W.
+ pose proof(reached_child _ _ _ _ _ _ At(branch_run e p q s c V))as Tq;rewrite Z in Tq;apply bool_decide_spec in Z;destruct(YaQ YI q s)as[j J];rewrite J in W;pay W.
eapply YPx;[exact(IH q s e0 w _ _ _ _ _ Tq M E0 W0(Stop Z)r t j E Nt J)|lia].
+ assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
pose proof(reached_child _ _ _ _ _ _ At(branch_run e p q s c V))as Tp;rewrite Z in Tp;destruct(YaQ YI p s)as[j J];rewrite J in W;pay W.
eapply YPx;[exact(IH p s e0 w _ _ _ _ _ Tp M E0 W0(Go NZ)r t j E Nt J)|lia].
- injection E as <- <-;here W;exists e0,w;auto.
- unfold Yi4 in W;destruct kind as[[[[k0 x]|] [h|]]|];try(destruct k0);cbn[vc]in H;cbv zeta in H;unfold after in H;try rewrite <-!Ycvy in H;try solve[destruct H];destruct H as[Hx H].
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
all:rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
all:destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|].
all:rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
all:assert(No:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
all:destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
all:assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L(proj1(N.eqb_neq _ _)C))]).
all:pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ En))M E0 W0 H Args L B No J)as Out.
all:destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply YPx;[exact Out|lia]].
all:destruct Out as(w1 & W1 & Hy & Out);destruct(negb _);[injection E as <- <-;pay W;eapply YPx;[exact Hy|lia]|].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply YPx;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists(upd x v e0),w1;split;[apply(YdtR(set_locals(locals s)u));exact E0|split;[exact W1|exact Out]].
+ destruct(is_valid_value _ _ _ _);injection E as <- <-;pay W;(eapply YPx;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]);[|exact Hy].
exists e0,(YbmE w1 x v);split;[exact E0|split;[|exact Out]].
split;[exact(proj1 W1)|intro y;cbn[set_kvar set_global set_globals globals YbmE wg set_locals];rewrite FLOOKUP_UPDATE].
destruct(YfA x y),(decide(x=y));try congruence;apply(proj2 W1).
+ injection E as <- <-;pay W;(eapply YPx;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists e0,w1;split;[exact E0|split;[exact W1|exact Out]].
+ injection E as <- <-;pay W;(eapply YPx;[|rewrite N.add_0_r;symmetry;apply N.add_assoc]).
exists w1;split;[exact W1|exact Out].
- destruct H as[Hx H];unfold Yi4 in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|bad E W Hx].
rewrite(proj1 M)in E,W;destruct(lookup_code Yi f vs)as[[body[ls ret]]|]eqn:L;[|bad E W Hx].
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[o u]eqn:B.
assert(No:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
assert(En:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|rewrite(proj1 M);exact(conj L(proj1(N.eqb_neq _ _)C))]).
pose proof(call_paid T f args s e0 w _ _ vs body ls ret j o u Ts(reached_child _ _ _ _ _ _ At(bound_run x sh f args p s body ls ret En))M E0 W0 H Args L B No J)as Out.
destruct o as[o|];[destruct o|];cbn beta iota in W;cbn beta iota in Out;try contradiction;try solve[injection E as <- <-;pay W;eapply YPx;[exact Out|lia]].
destruct Out as(w1 & W1 & Hy & Out).
destruct(bool_decide(shape_of v=sh))eqn:Sh;cbn[andb]in E,W;[|injection E as <- <-;pay W;eapply YPx;[exact Hy|lia]].
destruct(bool_decide(shape_of v=ret))eqn:Rt;[|injection E as <- <-;pay W;eapply YPx;[exact Hy|lia]].
apply bool_decide_spec in Sh;cbn beta iota in E,W;idtac.
destruct(YaQ YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Q;injection E as <- <-.
apply YdDt.
eapply YPx;[refine(Rs p(set_var x v(set_locals(locals s)u)) ((x,v)::e0)w1 _ _ _ _ _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ En B Sh ltac:(apply bool_decide_spec in Rt;exact Rt)))_(YdtO(set_locals(locals s)u)e0 x v E0)W1(Out Sh)z y h Q Nt Hh);exact(YP _ _ _ _ B M)|lia].
- pay W;rewrite N.add_0_r;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as <- <-;exact H.
- destruct H as[Hx H];destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct(_ <=? _)%N;[|bad E W Hx].
injection E as <- <-;here W;exists w;split;[exact W0|exact H1].
- injection E as <- <-;here W;exists e0,w;auto.
Qed.

Lemma turn_sound T R e p I kx kb kn kr:specs_ok T ->rest_ok R ->(forall l w a,I l w a ->turn T R e p I l w a kx kn kr) ->
forall n(s:state 64 F)a w e0,clock s=n ->reached root start(While e p)s ->mapped s ->env_is s e0 ->YLW s w ->I e0 w a ->forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(While e p)s=Some k ->outcome r t(a+k)kx kb kn kr.
Proof.
intros Ts Rs Step;induction n as[n JH]using(well_founded_induction N.lt_wf_0);intros s a w e0 Cl At M E0 W0 H0 r t k E Nt W.
pose proof(Step _ _ _ H0)as[Hx H];unfold after in Hx,H;rewrite <-Ycvy in Hx,H.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[v|]eqn:V;[|bad E W Hx].
use_ev V H H1;destruct v as[[c]|vs|nm fs];try(bad E W Hx);cbn[word_of]in H1;destruct H1 as[Go Stop].
destruct(bool_decide(c=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;injection E as <- <-;here W;exists e0,w;exact(conj E0(conj W0(Stop Z))). }
assert(NZ:c<>n2w 0)by(intro e';apply(proj2(bool_decide_spec _))in e';congruence).
destruct(clock s=?0)eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(p,dec_clock s))as[o u]eqn:B.
rewrite <-Ybn in W;destruct(YaQ YI p(dec_clock s))as[j J];rewrite J in W.
assert(No:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
pose proof(vc_sound T R Ts Rs p(dec_clock s)e0 w _ _ _ _ _(reached_child _ _ _ _ _ _ At(while_body_run e p s c V NZ C))M E0 W0(Go NZ)o u j B No J)as Out.
pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound.
pose proof(YP _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaQ YI(While e p)u)as[h Hh].
destruct o as[o|];[destruct o|];cbn[YmW]in W;cbn[outcome]in Out;try contradiction.
all:try solve[injection E as <- <-;pay W;eapply YPx;[exact Out|lia]].
destruct Out as(l' & w' & E' & W' & I').
rewrite Hh in W;pay W.
eapply YPx;[exact(JH(clock u)ltac:(lia)u _ w' l' eq_refl(reached_child _ _ _ _ _ _ At(while_next_run e p s c _ u V NZ C B(or_introl eq_refl)))Mu E' W' I' r t h E Nt Hh)|lia].
Qed.
Theorem goes_sound T n:specs_ok T ->rest_ok(goes T n).
Proof.
intro Ts;induction n as[|n IH];intros p s e0 w a kx kb kn kr At M E0 W0 H;[destruct H|].
destruct p;try exact(vc_sound T _ Ts IH _ s e0 w a kx kb kn kr At M E0 W0 H).
destruct H as[(I & H0 & Step)|(j & J & Pay & Hx & H0 & Step)];[exact(turn_sound T _ e p I kx kb kn kr Ts IH Step _ s a w e0 eq_refl At M E0 W0 H0)|].
intros r t k E Nt W;pose proof(Pay F s M E0 W0 r t k E Nt W)as Le.
pose proof(turn_sound T _ e p(fun l w _=>J l w) (fun _=>True) (fun _ _ _=>False)_ _ Ts IH Step _ s 0 w e0 eq_refl At M E0 W0 H0 r t k E Nt W)as Out.
assert(Bd:a+k<=a+j)by lia;destruct r as[[]|];cbn[outcome]in *;try exact(Hx _ Bd);try contradiction.
- destruct Out as(? & ? & _ & _ & []).
- destruct Out as(w1 & W1 & Q);exists w1;split;[exact W1|exact(Q _ Bd)].
- destruct Out as(l1 & w1 & E1 & W1 & Q);exists l1,w1;split;[exact E1|split;[exact W1|exact(Q _ Bd)]].
Qed.
Lemma lift_spec f Sp:@Qi2.spec_ok F f Sp ->spec_ok f Sp.
Proof. intros H ps body sh D s w vs kx kr _;exact(H ps body sh D s w vs kx kr). Qed.
Lemma YeE9 T:@Qi2.specs_ok F T ->specs_ok T.
Proof. intros H f Sp E;apply lift_spec;exact(H f Sp E). Qed.
End Scoped.
End Qa6f.

Module QbIx.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import QJ Qi2 QoY QaRs Qa6f.
Section Site.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition Ybj9(p:prog 64)(P:panSem.v 64->Prop):Prop:=
forall s t v,reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->P v.

Lemma Ylx4 f p n P Q:
option_map(fun d=>fst(snd d))(FLOOKUP Yi f)=Some p ->
@Qi2.spec_ok F f(priced n P) ->
Ybj9 p Q ->
spec_ok root start f(priced n(fun vs v=>P vs v /\ Q v)).
Proof.
intros D Base Qs ps body sh Eq s w vs kx kr At M W L Sh(X & Y)r t j Run Nt J.
rewrite Eq in D;cbn in D;injection D as <-.
pose proof(Base ps body sh Eq s w vs kx(fun v w' k=>Q v ->kr v w' k)M W L Sh
(conj X(fun v w' k B V q=>Y v w' k B(conj V q)))r t j Run Nt J)as A.
destruct r as[[]|];try exact A.
destruct A as(w' & E & K);exists w';split;[exact E|apply K;eapply Qs;eassumption].
Qed.
Definition YcWc(b:N)(v:panSem.v 64):Prop:=match v with
|panSem.RStruct[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=b
|_=>False end.
Theorem Ye8q b:Ybj9(Yh guestFn_htab_keys)(YcWc b) ->
spec_ok root start(strlit "htab_keys")(priced(fun _=>Y1j)(fun _=>YcWc b)).
Proof.
intros Cap ps body sh Eq s w vs kx kr At M W L Sh(X & Y)r t j Run Nt J.
refine(Ylx4 _ _ _ _ _ _(YcTI F)Cap ps body sh Eq s w vs kx kr At M W L Sh
(conj X(fun v w' k B H=>Y v w' k B(proj2 H)))r t j Run Nt J).
vm_compute;reflexivity.
Qed.
End Site.
End QbIx.

Module QbL5.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=5000000000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=9000000000000000000.
Definition account_cap:N:=account_base+2*account_rate*(YcQ+300).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcQ /\1<=w2n c /\w2n d+w2n c<=YcQ+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=4852995536578124.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_affine n:Yjg n<=300+20*n.
Proof. unfold Yjg;lia. Qed.
Lemma string_affine n:Yr3 n<=800+20*n.
Proof. unfold Yr3;lia. Qed.
Lemma string_cap n:Yr3 n<=800+20*31104957928.
Proof. unfold Yr3,YjN;lia. Qed.
Import QbIx.
Definition read_limit:N:=3495251.
Definition local_rows:=YcWc read_limit.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_put_u256",priced(fun _=>YaxB) (fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>local_rows));
(strlit "htab_get",Ygt get_price);(strlit "htab_has",Ygt get_price);
(strlit "u256_from_be",priced YXE(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
Ybj9 root start(Yh guestFn_htab_keys)local_rows ->
Qa6f.specs_ok root start encode_table.
Proof.
intros R;unfold encode_table;repeat refine(Qa6f.specs_cons root start _ _ _ _ _).
all:try exact(Qa6f.specs_nil root start).
all:try exact(Ye8q root start _ R).
all:refine(Qa6f.lift_spec root start _ _ _).
exact(YaGX F). exact(YbYn F). exact(YcwT F). exact(Ybt3 F). exact(Ybej F). exact(YaaL F).
exact(YawN F). exact(Yas7 F). exact(sorted_keys_spec F). exact(Yezq F). exact(YdzO F). exact(YbZC F). exact(sort_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcQ+100.
Lemma small_add(x:word 64)k:w2n x<=YcQ+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1m;unfold wrap,YcQ in *;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcQ+1000 ->w2n y<=YcQ+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcQ in *;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcQ ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcQ+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcQ+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcQ in *;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcQ in *;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,YcQ in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
| H:local_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with |- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=4856995536578224.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,YHE in H;destruct H as(? & _)
| H:written _ _ _ _ |- _=>unfold written,YHE,YGV,panSem.ValWord in H;destruct H as(? & ? & ?)
| H:YGV _ _ _ |- _=>unfold YGV,panSem.ValWord in H;destruct H as(? & ?)
| H:YNy _ _ |- _=>unfold YNy in H;destruct H as(? & ? & ? & ? & ?)
| H:_<=Yr3 ?x |- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
| H:_<=Yjg ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YaxB,get_price,Y1j,far_sort_cost,YcQ in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:Yr3(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YXE[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcQ in *;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcQ in *;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcQ in *;lia)In)as(L1 & L2 & L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n(?x+n2w ?k)%w<_ |- _=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| H:w2n(?x+?y)%w<_ |- _=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcQ+_ |- _=>match A with
| context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcQ+9 |- _=>generalize dependent x;intros end;try payload.
End QbL5.

Module QbL6.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Import finite_map alist.
Import Qa6c Qbhd Qa7L Qav0 Qae Qag5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Import QY Qa0E QbIx QbL5 QJ Qbi QbBA Qax.
Local Abbreviation keys:=(Yh guestFn_htab_keys).
Lemma Yjnq {F}(s t:state 64 F)tab v:
mapped s ->locals s=FEMPTY |++ [(strlit "t",ValWord tab)] ->
YWW s tab read_limit ->
evaluate(keys,s)=(Some(panSem.Return v),t) ->local_rows v.
Proof.
intros M L(n & (_ & Cell) & Le)Run.
destruct(YaQ YI keys s)as(k & W).
unshelve epose proof(YgfJ F[(strlit "t",One)]keys(Comb[One;One])ltac:(vm_compute;reflexivity)
s _[ValWord tab] (fun _=>True) (fun v _ _=>local_rows v)M(YNF F s)L eq_refl
_ _ _ _ Run ltac:(discriminate)W)as A.
- split;[auto|];cbv beta iota;intros x w' j _.
change(w2n(YgV {|wm:=memory s;wg:=FLOOKUP(globals s)|} (tab+n2w 24)%w)<=read_limit).
unfold YgV;cbn[wm];unfold Yj in Cell;rewrite Cell;exact Le.
- destruct A as(w & _ & P);exact P.
Qed.

Definition YaRM {F}(s:state 64 F):=forall z v,evaluate(keys,s)=(Some(panSem.Return v),z) ->local_rows v.
Lemma YgfI {F}(s:state 64 F)tab ls b rt:
mapped s ->lookup_code(code s)(strlit "htab_keys")[ValWord tab]=Some(b,(ls,rt)) ->
YWW s tab read_limit ->
forall u,reached b(set_locals ls(dec_clock s))keys u ->YaRM u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP Yi(strlit "htab_keys")=Some([(strlit "t",One)],(keys,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(Ya5 _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- intros z v E;refine(Yjnq _ _ tab v _ _ _ E);[exact M|reflexivity|exact Count].
- let k:=eval hnf in(Yh guestFn_htab_keys)in change(Yh guestFn_htab_keys)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaT Ya5F YaH2 YaWz a st _ _ ltac:(exact(proj1 M))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.

Lemma Yjnn {F}(s:state 64 F)tab tmp ls b rt:
mapped s ->lookup_code(code s)(strlit "sorted_keys32")[ValWord tab;tmp]=Some(b,(ls,rt)) ->
YWW s tab read_limit ->
forall u,reached b(set_locals ls(dec_clock s))keys u ->YaRM u.
Proof.
intros M Look Count u Path.
assert(D:FLOOKUP Yi(strlit "sorted_keys32")=Some([(strlit "t",One);(strlit "tmp",One)],(Yh guestFn_sorted_keys32,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & y & C & Tail)];[discriminate Bad|].
let k:=eval hnf in(Yh guestFn_sorted_keys32)in change(Yh guestFn_sorted_keys32)with k in C.
inversion C;subst.
- match goal with A:QJ.entry_call ?st _ _ _ _ _|-_=>
destruct A as(vs & Args & Code & _);change(Some[ValWord tab]=Some vs)in Args;injection Args as <-;
exact(YgfI st tab _ _ _ M Code Count u Tail)end.
- match type of Tail with reached ?a ?st _ _=>pose proof(YaT Ya5F YaH2 YaWz a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YP _ _ _ _ B M))end)ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End QbL6.

Module QbL7.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbi QbBA.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb(YaE mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b(set_locals ls(dec_clock s))target t ->Post t.
Lemma avoid E p:excludes_site mark allow p=true ->visit E p.
Proof.
intros Off s((M & _) & _)t Path;pose proof(YaT _ _ Good _ _ _ _(proj1 M)Off Path);congruence.
Qed.
Lemma YcTN E f args:allow f=true ->on_call E f args.
Proof.
intros Ok s b ls rt((M & _) & _)En t Path.
pose proof(Yeh _ _ Good _ _ _ _ _ _(proj1 M)En Ok)as Off.
pose proof(YaT _ _ Good b(set_locals ls(dec_clock s))_ _(proj1 M)Off Path);congruence.
Qed.
Lemma YcE9 E a M b:mark(Seq a b)=false ->excludes_site mark allow a=true ->
Triple E a M(fun _=>True) ->visit M b ->visit E(Seq a b).
Proof.
intros N A T B s S t Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)].
- congruence.
- inversion C;subst;[exact(avoid E _ A _ S t Tail)|refine(B _ _ t Tail);match goal with H:evaluate _=(None,_)|-_=>exact(proj1(T _ _ _ S H)eq_refl)end].
Qed.

Lemma Ydef E x sh e p c:mark(Dec x sh e p)=false ->
(forall s v h,Sem E s ->eval s e=Some v ->Yo s h ->Den(locals s)h c v) ->
clean x c=true ->visit((x,c)::drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N D Cl Next s S t Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail).
eapply YcAX;[exact S|exact Cl|intros h H;apply D;[exact S|eassumption|exact H]].
Qed.
Lemma YcE7 E f args E1 oc x sh p:mark(DecCall x sh f args p)=false ->
on_call E f args ->Calls E f args E1 oc ->fresh_name x oc=true ->
visit(bind x oc E1)p ->visit E(DecCall x sh f args p).
Proof.
intros N On Cal Cl Next s S t Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
- eapply On;[exact S|eassumption|exact Tail].
- refine(Next _ _ t Tail).
match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);destruct(Cal s vs _ _ _ _ _ S Args Look B)as(En & h & H & Ho & D)
end.
eapply YbDD;eassumption.
Qed.

Lemma YcE8 E x sh e p:mark(Dec x sh e p)=false ->
visit(drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N Next s S t Path;destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail);eapply Ya9j;exact S.
Qed.
Lemma Yd4i E I g p J rest:mark(Seq(While g p)rest)=false ->
excludes_site mark allow(While g p)=true ->
withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->
Triple I p J(fun _=>True) ->withinb I J=true ->visit I rest ->visit E(Seq(While g p)rest).
Proof.
intros N Off A Op Ow Tp B Tr.
refine(YcE9 _ _ _ _ N Off _ Tr).
intros s t r S Run.
refine(Yhf9 s1 hp rows R out Q records zones d0 I g p _ Op Ow _ s t r
(YaZ0 s1 hp rows R out Q records zones d0 I E s A S)Run).
intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(Nm & Rt).
split;[intros Z;exact(YaZ0 s1 hp rows R out Q records zones d0 I J z B(Nm Z))|exact Rt].
Qed.
End Encoding.
End QbL7.

Module Qcn6.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbi QbBA.
Import QbL6 QbL7 Qav0 QbBy QbBz.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM).

Local Abbreviation keys:=(Yh guestFn_htab_keys).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys YaRM).
Lemma follow_seq a b(s t:state 64 F):
mapped s ->excludes_site Ya5F YaH2 a=true -> reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(Ya5 _ _ _ _ Rch)as[(Bad & _)|(q & u & C & Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(YaT _ _ YaWz _ _ _ _(proj1 M)A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma Yk4C E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(Ya5 _ _ _ _ Rch)as[(Bad & _)|(pp & ss & C & Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(Yeh _ _ YaWz _ _ _ _ _ _(proj1 M)A eq_refl)as Off;
pose proof(YaT _ _ YaWz b(set_locals ls(dec_clock s))_ _(proj1 M)Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);rename B into Body end.
pose proof(YP _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1 & Run1 & Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(YP _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2 & Run2 & Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _(YP _ _ _ _ Run2 Mx)eq_refl Rem2)as(u3 & Run3 & Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N(Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by
(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(YdDx s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez & h & H & Ho & _);
pose proof(YbDD s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as <-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(YdDv s x b ls _ M Look)as(n & ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(YdyN u0 z n v M eq_refl Body)as(w & -> & W9)end.
refine(proj1(YeKl s1 hp rows R out Q records zones d0 E hl q c k N(Seq(write_end q hl N)panLang.Skip)_(fun _=>True)_ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _(or_introl eq_refl)Sub)eq_refl).
+ apply YbzZ;apply t_skip.
+ unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+ rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+ intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End Qcn6.

Module Qcn7.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbi QbBA.
Import QbL6 QbL7 Qav0 QbBy QbBz.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM).
Lemma Ykux E x:List.In(x,Reads)E ->VisitCall E(strlit "htab_keys")[Var Local x].
Proof.
intros In s b ls rt S(vs & Args & Look & _)u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & q & Hq & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as <-.
refine(YgfI s _ ls b rt M Look _ u Path).
pose proof(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq)as(B32 & Row & _).
refine(YeDD s hp q M _ B32).
refine(Yed s1 s hp q Row(Ybel s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(YeWF X Y s1 hp acc rows R out Q parts records zones Rd Wc p q c k Hq Seg)(Yil s1 hp q c k Row Seg)C).
Qed.
Lemma YlfS E x y:List.In(x,Stor)E ->VisitCall E(strlit "sorted_keys32")[Var Local x;Var Local y].
Proof.
intros In s b ls rt S(vs & Args & Look & _)u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as <-.
refine(Yjnn s _ tv ls b rt M Look _ u Path).
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine(YeDD s hp r M _ B32).
refine(Yed s1 s hp r Row(Ybel s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(Ycz0 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(Yil s1 hp r c k Row Seg)C).
Qed.
End Encoding.
End Qcn7.

Module Qb61.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qcn6 QbL6 Qcn7 QbL7 QbBA.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yccs s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgV:=eapply(YbVt s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YbSS].
Local Ltac u256_at:=eapply(YbVs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YbRs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|eapply(YbzZ s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YaWK k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YbVr;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(Ydef s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YcTN s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);inside.
Lemma YfmK:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(YcKD s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yceb]).
eapply(YcE9 s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(YdlO s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(eapply YlfS;known)ltac:(eapply YdlR;known).
vd plus_nine.
eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);[inside|vt].
eapply(Yd4i s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply YcKF;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply YcKC).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with YgV. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(Yk4C s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|vt].
vd ltac:(eapply Yemr;known).
vb ltac:(eapply Ykux;known)ltac:(eapply Yef1;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_keys)YaRM Ya5F YaH2 eq_refl YaWz);inside.
Qed.
End Encoding.
End Qb61.

Module Qb62.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbi QbBA.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).

Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb(YaE mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->
forall t,reached b(set_locals ls(dec_clock s))target t ->Post t.
Lemma Yggb E I g p J rest:mark(Seq(While g p)rest)=false ->mark(While g p)=false ->
excludes_site mark allow rest=true ->withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J(fun _=>True) ->withinb I J=true ->visit I p ->visit E(Seq(While g p)rest).
Proof.
intros Sn Wn Off A Op Tp B V s S t Rch.
destruct(Ya5 _ _ _ _ Rch)as[(Eq & _)|(q & u & C & Tail)];[congruence|].
inversion C;subst.
2:
{ match goal with Run:evaluate _=(None,_)|-_=>
pose proof(YP _ _ _ _ Run(proj1(proj1 S)))as M;pose proof(YaT _ _ Good _ _ _ _(proj1 M)Off Tail);congruence end. }
clear C Rch;rename u into s;apply(YaZ0 s1 hp rows R out Q records zones d0 I E s A)in S.
remember(clock s)as fuel eqn:Hf;revert s Hf S Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
pose proof(Yc8J s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[congruence|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ p Op _ _ _ Run)as Fl;
destruct Alt as[->| ->];[refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(YaZ0 s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))|contradiction Fl]end.
Qed.
End Encoding.
End Qb62.

Module Qdea.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import Qbi QbBk Qb61 Qb62 QbL7 QbBA QbL5 QbIx QbL6.
Definition YehA(f:funname):= (YalS f || YaH2 f || bool_decide(f=strlit "sorted_keys32"))%bool.
Lemma Ych3:List.forallb(YaE account_mark YehA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ybla {F}(en:state 64 F):=Ybj9(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs & Args & Look & _)u Reach;pose proof S as(En & h & H & Ho).
destruct(Ho p _ Ip)as(pv & Lp & (d & -> & Bd));destruct(Ho m _ Im)as(mv & Lm & (f & l & -> & Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as <-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> & Ld & La).
pose proof(YaAW s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yaq3 s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as <- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(Ya5 _ _ _ _ Reach)as[(_ & Eq)|(q & y & C & Tail)].
- subst u;intros x z v At Run;exact(YfmK X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run).
- let k:=eval hnf in(Yh guestFn_bal_encode_account)in change(Yh guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaT account_mark YehA Ych3 a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
End Qdea.

Module QbQU.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qi2.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QJ QoY Qa6f.
Section SiteContracts.
Context {F:Type}(root:prog 64)(start:state 64 F).
Theorem body_ok T n f Sp ps body sh:(forall s,reached root start body s ->specs_ok body s T) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->distinct(map fst ps)=true ->
(forall vs w kx kr,List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->
goes T n body(entry_env ps vs)w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr) ->spec_ok root start f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr At M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as <- <- <-.
assert(En:env_is s(entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound body s T n(Ts s At)body s _ w 0 _ _ _ _(reached_root _ _)M En W(H vs w kx kr Sh S0)r t k E Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;destruct Out as(l & w' & _ & _ & Q);exact Q.
Qed.
Theorem goes_work T d p(s:state 64 F)l n:specs_ok root start T ->reached root start p s ->mapped s ->env_is s l ->
(forall w,YLW s w ->goes T d p l w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->Qdx.YbV s p n.
Proof.
intros Ts At M E H r t k Run Nt K.
pose proof(goes_sound root start T d Ts p s l _ 0 _ _ _ _ At M E(YNF F s) (H _(YNF F s))r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;[destruct Out as(l' & w' & _ & _ & Q)|destruct Out as(w' & _ & Q)|destruct Out as(l' & w' & _ & _ & Q)];exact Q.
Qed.
End SiteContracts.
End QbQU.

Module QcQq.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Import finite_map alist.
Import Qa6c Qbhd Qa7L Qav0 Qae Qag5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Import Qa0E QbL5.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YHE vs)v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::Qa0E.count_table.
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota | |- YbI3 _ _ _ _=>unfold YbI3;cbv beta iota end.
Ltac wstep::=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac lwalk::=repeat first[third|match goal with |- Ybgm _ _ _ _=>unfold Ybgm;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
inside(YgV w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> & j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YchP _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:YaKz _ _ _ |- _=>destruct R as[R|R];[exfalso;lia|apply YcpM in R;pose proof(YbKA _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YdCE _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w |- _=>rewrite YduW in R;pose proof(YdCF _ _ In ltac:(unfold rows_cap in *;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yw3 ->a<=h ->
(forall k,k<=h+YCW*(Yw3+1) ->kx k) ->
(forall i total' w' k,k<=h+10+YCW*Yw3 ->kn((strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=Yw3 /\a0<=h+YCW*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold Yw3;split;lia].
- intros l0 w2 a0(i & total' & -> & Ir & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
split;[apply Hx;unfold after,YCW,Yw3,rows_cap in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold Yw3,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yw3)by lia.
assert(Ei:=YahY i ltac:(unfold Yw3,rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,Yw3,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,YCW,Yw3,rows_cap,get_price in *;lia|]end.
intros j t2 k9 Ck;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,Yw3,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,YCW,Yw3,rows_cap,get_price in *;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,Yw3,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,YCW,get_price,Yw3,rows_cap in *;split;lia].
+ apply Hn;unfold after,YCW,Yw3,rows_cap in *;lia.
Qed.
Definition few_encode_cap:N:=account_turn*Yw3+account_rate*(YcQ+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=Yw3 ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (YafP p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i p:word 64,l0=YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=Yw3 /\
(p=p0 \/w2n p0<=w2n p<=YcQ+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold Yw3;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i & p & -> & Ir & Pp & Co);unfold count_table,Qa0E.count_table,list_table,YafP,YvV;reduce.
assert(Gap:w2n p-w2n p0<=YcQ+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*Yw3)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold Yw3,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=Yw3)by lia.
assert(Ei:=YahY i ltac:(unfold Yw3,rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,YHE in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcQ in *;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcQ in *;destruct Pp as[->|?];lia.
+ apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+YCW*(Yw3+1)+2*far_sort_cost+10*Y1j.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,YCW,Yw3,rows_cap,get_price,Y1j,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgV w(t+n2w 24)%w)<=Yw3) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YPs[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,Qa0E.count_table,list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[YPs guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgV ?v a=YgV w a,B:forall x,Yic x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgV v(t+n2w 24)%w)<=Yw3)by(rewrite A;apply Count;rewrite <-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YafP,YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End QcQq.

Module QcQr.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk QaRq QbEC QKS Qah QJ Qbbj.



Import Qyy QDB QE5 QaLB QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qc4 Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Local Definition sourceBase:N:=2701131776.
Import Qbms QbIx QbQU QbL5 QcQq.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YPs s(Yh guestFn_bal_encode_account)en ->
Ybj9(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
Qa6f.spec_ok YPs s(strlit "bal_encode_account")QcQq.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->Qa6f.specs_ok YPs s count_table.
Proof. intros A;refine(Qa6f.specs_cons _ _ _ _ _(Accounts s A)_).
exact(Qa6f.YeE9 _ _ _(Qa0E.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab(YFm 24)) ->
YbV s YPs few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le);rewrite Ydgm in Le.
destruct(YbAP F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QbQU.goes_work YPs s count_table 150 YPs s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold YgV;rewrite <-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
Yj en(Yv r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yv r24)24=Word c24 ->w2n c24<=scan_limit ->
YbV en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in *;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ydfm.
apply Y7z;intros sr E1.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
apply Y7z;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yv r24)24)=ValWord c24);refine(YaWN _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y7z;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Ys3;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;apply Y7z;intros ar E5.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yv r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yv r8)88)by(unfold YV,YJE,Ytq;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yv r8)24=Word c8)by exact Head.
clearbody s5;apply Ys3;[apply Ybbv|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Ys3;[apply Ybbv|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & E6 & ->);destruct(YIl _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(YaWN _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Ys3;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ydcs;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(YfAW X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End QcQr.

Module QdTj.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk Qb61 Qb62 QbL7 QbBA QbIx QbL6.
Import QbEC Qdea QcQr.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yccs s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgV:=eapply(YbVt s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YbSS].
Local Ltac u256_at:=eapply(YbVs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YbRs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|eapply(YbzZ s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YaWK k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YbVr;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YcTN s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);inside.
Local Ltac vsq T:=eapply(YcE9 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Ychv;first[apply Yceb|known]).
vb ltac:(vi)ltac:(eapply YefT;known).
vsq ltac:(eapply t_call;eapply Yef2;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yd4i s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YbDH;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply YefX).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(YcDi s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(YcDi s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi)ltac:(eapply Ychv;first[apply Yfj9|known]).
eapply(Ydef s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yggb s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YbDH;known).
bind_with ltac:(eapply(YcKE X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi)ltac:(eapply YbDH;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(YcKE X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Ybla account_mark YalS eq_refl YVq);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(YcPk X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c[]]].
Qed.
End QdTj.

Module QczF.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK QbL5.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcQ+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcQ+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcQ+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=YcQ+100 /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcQ in *;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j & cs & w1 & -> & Fc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcQ in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QczF.

Module QcQs.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK QbL5 QczF.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
* sums;unfold YcQ in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcQ+41)by(sums;unfold YcQ in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcQs.

Module Qdeb.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK QbL5 QczF QcQs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1) ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcQ in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdeb.

Module QdTk.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK QbL5 QczF QcQs Qdeb.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcQ ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcQ+9 ->
inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->
w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcQ+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcQ in *;lia)In)as(El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcQ in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcQ,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YbII p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qi2.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YbII];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=YcQ+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with
| Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=7160000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=7131000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
stage 7140000000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7150000000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 7160000000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdTk.

Module QdTl.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK QbL5 QczF QcQs Qdeb.
Import QdTk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->
a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in *.
match goal with P:YNy _ _ |- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcQ /\w2n st9+1<=w2n p<=YcQ+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcQ in *;lia);lia]);
assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt & Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdTl.

Module QdTm.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Import Qa7L QbL5 QdTl QcQq QbIx QbQU QcQr Qbfi.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->Qa6f.spec_ok YPs s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QbQU.body_ok YPs s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdTm.

Module Qcn8.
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
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.


Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
Import Qbms.
 
Import QdTj QdTm QcQr.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbV s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y7z _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbO caller bo arr pl rows n bs cell ->YbTb caller bs low arr ->
YbV(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(YcJf caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaC]) ->exists r,YaP caller bs row r /\Yay caller hq r /\forall b m,YV r b m ->X b m /\Y b m).
{ intros row In;destruct(YbCZ caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaO caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaC]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaC]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.Yv r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.Yv r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YOV X caller en hq acc grows R out Q eq_refl Rd).
- exact(YapL X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YbWP Yf7)))).
intros input ctxt s0 k(D & (_ & Sites & _) & Arch & Meter & Runs & _)en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YeFQ start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbQz.YbS9 input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+YH):word 64).
assert(Lw:w2n low=w2n lg+YH)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yad _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End Qcn8.

Module QdTn.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QbvD QAT QnM QmQ QjV Qbuy QbPw QbQJ Qbvg Qb0v Qb0z QbEO Qb0A Qbhg QbVk QbLW QbVl QJv Q0K Qt9 Qa1 QJ Qgi Qgl QhM QkJ.
Open Scope N_scope.

Import QBz QbVm Qb6H Qb6I Qbop QE2 Qb6O Q6Z Q8b.
Import Qb6P QQI QbQP Qbmp QbkB Qa4S QbVf.
Import Qced QRR.
Import QcnX QRX.

Import Qdd9 QbBz.
Import Qbvp Qcn8.
Definition YgjY:=replaced union_phases AccessCheck Ycw3.
Lemma Yjvr:YHQ YgjY.
Proof. exact(YBZ _ _ _ union_phases_ok Yhtp). Qed.
Definition YdtE:=replaced YgjY AccessList Qcn8.few_list_literal.
Lemma YfTx:YHQ YdtE.
Proof. exact(YBZ _ _ _ Yjvr Qcn8.access_list_few). Qed.
Definition union_quote:=Qbuy.clock_quote(YbDX(YbmP YdtE)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YT6 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(Yd8Y _ YfTx). Qed.
Print lowered_bound.


Eval vm_compute in(YbmP YdtE,Qcn8.few_list_literal).
End QdTn.

Module QczG.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y0V cached.
Proof.
refine(YbJb refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YbVh:N:=Eval vm_compute in match Ya4B table_limit QQ1.set_price(over cached)YS4 with Some n=>n|None=>0 end.

Lemma YfyZ:Ya4B table_limit QQ1.set_price(over cached)YS4=Some YbVh /\dead_cost replay<=YbVh.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Ya4B QQ1.set_price over YS4 YbVh cached.
Theorem YhTf:phase_ok StateRoot YbVh.
Proof.
refine(Yb9 _ _ _(YaI _ _ YbWQ(YaI _ _ cached_prices_ok(YaI _ _ YbrT(funded_mpt _ Yeks))))).
intros input ctxt s0 k(Counts & Env & Bw & Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)(proj2 YfyZ)).
- refine(funded_root_paid replay en table_limit QQ1.set_price YS4(over cached)_(Counts en At _)_ _ _ _(proj1 YfyZ)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ intros s1 As;exact(Fund s1(Yn _ _ _ _ _ _ At As)).
Qed.

Print YbVh.
End QczG.

Module QdTo.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QbvD QAT QnM QmQ QjV Qbuy QbPw QbQJ Qbvg Qb0v Qb0z QbEO Qb0A Qbhg QbVk QbLW QbVl QJv Q0K Qt9 Qa1 QJ Qgi Qgl QhM QkJ.
Open Scope N_scope.

Import QBz QbVm Qb6H Qb6I Qbop QE2 Qb6O Q6Z Q8b.
Import Qb6P QQI QbQP Qbmp QbkB Qa4S QbVf.
Import Qced QRR.
Import QcnX QRX.

Import Qdd9 QbBz.
Import Qbvp Qcn8.
Import QdTn QczG.
Definition Ydlq:=replaced YdtE StateRoot YbVh.
Lemma YfyN:YHQ Ydlq.
Proof. exact(YBZ _ _ _ YfTx YhTf). Qed.
Definition union_quote:=Qbuy.clock_quote(YbDX(YbmP Ydlq)).

Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(YT6 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;exact(Yd8Y _ YfyN). Qed.
Print lowered_bound.


Eval vm_compute in(YbmP Ydlq,YbVh).
End QdTo.

Module QIB.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg.
Import QiJ Qh4 QRM QJ Qaa QcA Qcu QbO Qax QbP Qah QaS.
Import alist.
Open Scope N_scope.
Import Qts.

Local Opaque evaluate Yi source_work.
 
Section Rules.
Context {F:Type}.
Variable C:N.
Implicit Types s t u z:state 64 F.
Lemma at_grow gap s key sh f args q a b:mapped s ->has_heap s ->
(forall body ls rt,QJ.entry_call s f args body ls rt ->Qdx.YbV(set_locals ls(dec_clock s))body a) ->floor_ok(DecCall key sh f args panLang.Skip)=true ->
(forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s) ->(forall en,child_run(DecCall key sh f args q)s q en ->mapped en ->has_heap en ->(forall x,x<>key ->FLOOKUP(locals en)x=FLOOKUP(locals s)x) ->Yga C en q b) ->
Yga C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*gap))).
Proof.
intros M H P Ok Less Q r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(Yip _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn[evaluate_body]in E,D0.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:Bd.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(P _ _ _ En _ _ _ Bd Good J)as X.
assert(Mz:mapped z)by exact(YP _ _ _ _ Bd M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve[injection W as <-;injection E as <- <-;injection D0 as <- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U & _);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn[evaluate_body]in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
pose proof(Less _ _ _ _ _ En Bd)as Lt.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h Hw];rewrite Hw in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Qe;
destruct(Q entry ltac:(eapply continuation_run;eassumption)Mz Y ltac:(intros x Dx;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)o2 y h Qe)as(X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;split;[change(owed C o2(set_locals ?l y))with(owed C o2 y);clear -X X2 Lt;assert(C*room z+C*gap<=C*room s)by nia;lia|exact Y2].
Qed.
End Rules.
Definition alloc_name:mlstring:=strlit "alloc".
Lemma alloc_decl:FLOOKUP Yi alloc_name=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_less {F} gap(s:state 64 F)e n body ls rt v z:mapped s ->has_heap s ->eval s e=Some(ValWord n) ->gap<=w2n n ->
QJ.entry_call s alloc_name[e]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+gap<=room s.
Proof.
intros M H Ev Pos(vs & Args & L & Ck)E;cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as <-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)in L;[|discriminate L];injection L as <- <- <-.
refine((fun Q=>_)(Qbx8.alloc_takes _ z n v(M:mapped(set_locals _(dec_clock s)))H _ E)).
- destruct Q as[Q _];match type of Q with _<=room ?x=>change(room x)with(room s)in Q end;lia.
- unfold Ya;cbn;reflexivity.
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YPa T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
 
Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint grow fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
| Dec x _ e q=>plus(Some(YI p)) (grow fuel(setr x(range l e)l)q)
| Seq a b=>plus(Some 1) (plus(flat_at l a) (grow fuel(behind a l)b))
| DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(match args with[e]=>if andb(Yic f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else grow fuel(rdrop x l)q
|_=>grow fuel(rdrop x l)q end))else None
| _=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YHg root start f args out.
Hypothesis Xs:YPt root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YbtB p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact R.
- destruct(Ya4F a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YfA x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem grow_ok fuel:forall p l n(s:state 64 F),grow fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yga C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yga C s q m).
{ intros q m Qm Rq;destruct(Yaak T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YMS C s q m Ok M H B). }
destruct p;cbn[grow]in Q;try exact(Fl _ _ Q Re).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YP _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with |-Yga C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qdx.YbV(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as <-;
pose proof En as(vs & V & L & _);rewrite(proj1 M)in L;
exact(proj1(Yabj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:grow fuel(rdrop y l)q=Some b ->Yga C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply YcHU;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yic ?f _=_=>destruct(YfA f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+ intros body ls rt v z En E;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as <-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w & ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+ intros en Step Me He Oth;destruct(Yaak T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YMS C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QIB.

Module Qcej.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.

 
Definition lean_rate:N:=300000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YHg root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YPt root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yeg Yi8)sharp_rows.
Definition curves:rows_fun:=known YOR YRJ.
Definition digits:rows_fun:=least base_rows(known(fst Qbkx.sharp_state) (snd Qbkx.sharp_state)).
Local Abbreviation grown T p:=(grow lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n) ->Yfc lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yfc lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YeT:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yg1(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yg1(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yg1(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:Yg1(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:Yg1(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:Yg1(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:Yg1(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yg1(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490318.


Lemma new_computed:Yg1(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Lemma base_hold:holds root start base_rows.
Proof. exact(YmZ root start Yi8 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YOR YRJ Y7l Y95)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Qbkx.sharp_state).
{ unfold Qbkx.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@QaVP.Yar6 F)|constructor;[exact(Qbkx.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Yfc lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YhP _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YhP _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YhP _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YhP _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YhP _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YhP _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YhP _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YhP _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yfc lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ych lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ych lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YhP _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qcej.

Module QcQt.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import Q4e.
Import Q6A QDV Qgi Qgl.
Import QLq Qazy QKF QMo Q0Z Qcej.
Local Opaque evaluate Yi guestAst evaluate_decls Ynd Yeg walk.
Lemma pre_entry {F} root(start:state 64 F)n:
Ych lean_rate root start run_body n ->
Yfc lean_rate root start(Ykb n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QQE.run_decl)). subst body.
exact(P s R M H).
Qed.

Lemma funded_check:Yg1(Ynd[Ykb pre_new]lean_rate Yrg[84;85;240;245]YUT)YaHv=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem done_rate:Ys9 Yi8 ->covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)lean_rate YaHv).
Proof.
intro G;refine(Yb9 _ _ _(YaI _ _ G(YaI _ _ YIk done_pairs_hold)));intros input ctxt s0 k(H & Site & Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(YaKL YU s[Ykb pre_new]lean_rate Yrg[84;85;240;245]YUT YaHv
Gm(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _))
(YhP _ _ funded_check)s t j(reached_root _ _)M Heap E W)).
Qed.
End QcQt.

Module QbL8.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import Qcej.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Import QcQt Q4e QLq.
Definition split_rows price m:=YkZ lean_rate(known m sharp_rows)Yii 200 Y5b(YV3++Ya9g lean_rate m[Ykb price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yeg Yrg in YID lean_rate m(split_rows price m)split_all.

 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,done_flat)]Ygf with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaZ(Yeg Yrg)) [(dispatch_name,done_flat)]Ygf=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:
Yfc lean_rate root start(Ykb price) ->
(let m:=Yeg gs in YID lean_rate m(split_rows price m)split_all=Some q) ->
List.Forall(Ycg root start)gs ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Pre Check G E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ Check).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Ya9g;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Import Qazy.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,
reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga lean_rate s YU price).
Theorem finished_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Given done_pairs_hold) (YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k(((G & Pair) & Site & Union) & E & Logs & Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,done_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg pre_new done_flat(QcQt.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(28+revert_exit_flat))eq_refl _).
refine(Yaq8 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End QbL8.

Module QaaX.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT Qaw Q0M Qtk QuJ QqE QDs.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN Qyt.
Import Qkz QkE Qyp Qod Qq6 Q4z QW6 QXA QvA.
Import QkM Q5A QpT Q5z Q6B QPo QUo Qam Qdn Q4G.
Import Q7i QUz QxP.
Import words.
Import Qs4 QvX QY Qb3 Qay Qb6 QJ Qa5 Qf2 Qyd QiV QfD QFm QQK.
Import Qcc Q6b QcY QY9 Qdx Qu6 QA7 Qrp QkS Qbh QNw Qbj.
Import QaQ QaH QdG Qtt QQ Qa1 Q5M.
Import QcdY QiJ Qh4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
 
Lemma dec_at {F} C(s:state 64 F)key sh e v q n:eval s e=Some v ->Yga C(set_var key v s)q n ->Yga C s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros V Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite V in E,W.
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;split;[cbn[owed resumes];lia|discriminate]].
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q o z j B Nt J)as(P & G).
change(room(set_var key v s))with(room s)in P.
split;[change(YI(Dec key sh e q)+j+owed C o z<=YI(Dec key sh e q)+n+C*room s);lia|exact G].
Qed.
Lemma seq_at {F} C(s:state 64 F)p q a b:Yga C s p a ->(forall u,evaluate(p,s)=(None,u) ->has_heap u ->Yga C u q b) ->Yga C s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(P _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C(Some z)u<=1+(a+b)+C*room s);lia|exact Y].
- destruct(YaQ YI q u)as[h Hw];rewrite Hw in W.
destruct(P _ _ _ L ltac:(discriminate)J)as(X & Y);cbn[owed resumes]in X.
destruct(Q u eq_refl(Y eq_refl)_ _ _ E Nt Hw)as(X2 & Y2).
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
Lemma return_at {F} C(s:state 64 F):has_heap s ->Yga C s(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
intros H r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>destruct c end;injection E as <- <-.
- split;[change(2+C*room s<=2+C*room s);lia|intros _;exact H].
- split;[change(2+0<=2+C*room s);lia|discriminate].
Qed.
Lemma idle_loop_end {F}(s:state 64 F)r t:~Yoc s ->evaluate(Ycc,s)=(r,t) ->(r=None /\t=s) \/r=Some Error.
Proof.
intros Off E;unfold Ycc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Yap)as[[[w]| |]|]eqn:G;try solve[injection E as <- _;now right].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E;[injection E as <- <-;left;auto|].
exfalso;apply Off;exists w;split;[exact G|intro H;apply(proj2(bool_decide_spec _))in H;congruence].
Qed.
Section Ledger.
Context {F:Type} (root:prog 64) (start:state 64 F) (P:state 64 F->N->Prop) (unit cheap dear terminal rate:N).
Definition ledger_rounds:=forall s u n p k,
reached root start Ycc s ->mapped s ->Yoc s ->clock s<>0 ->Yfv s n ->P s p ->has_heap s ->
evaluate(YU,dec_clock s)=(None,u) ->Yoc u ->
source_work YI YU(dec_clock s)=Some k ->
exists p',P u p' /\((p'<=p /\k+rate*room u<=cheap+rate*room s) \/p'+unit<=p).
Hypothesis U:0<unit.
Hypothesis Steps:Y6H root start.
Hypothesis Rounds:ledger_rounds.
Hypothesis Dear:Ych rate root start YU terminal.
Hypothesis Done:forall s t,reached root start YU s ->
evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU dear.
Lemma unit_paid p' p:p'+unit<=p ->dear*(p'/unit)+dear<=dear*(p/unit).
Proof using U.
intro Le;assert(A:p'/unit+1<=p/unit)by(rewrite <-(N.div_add p' 1 unit)by lia;apply N.div_le_mono;lia).
assert(B:dear*(p'/unit+1)<=dear*(p/unit))by(apply N.mul_le_mono_l;exact A).
rewrite N.mul_add_distr_l,N.mul_1_r in B;exact B.
Qed.
Lemma ledger_step n m a b j e e' o h x:m<n ->j+a+e'<=cheap+b+e ->h+o<=4+(4+cheap)*m+x+a+e' ->4+(j+h)+o<=4+(4+cheap)*n+x+b+e.
Proof using U.
intros L A B.
assert(C:(4+cheap)*(m+1)<=(4+cheap)*n)by(apply N.mul_le_mono_l;lia).
rewrite N.mul_add_distr_l,N.mul_1_r in C;lia.
Qed.
Theorem ledger_loop:forall n p s r t k,Yfv s n ->P s p ->has_heap s ->reached root start Ycc s ->mapped s ->
evaluate(Ycc,s)=(r,t) ->r<>Some TimeOut ->source_work YI Ycc s=Some k ->
k+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s /\(resumes r=true ->has_heap t).
Proof using U Steps Rounds Dear Done.
intro n;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros p s r t k Pot Second Heap Site M E NT W.
pose proof(YbMh s n Pot)as Positive.
assert(Idle:forall x h,~Yoc x ->has_heap x ->evaluate(Ycc,x)=(r,t) ->source_work YI Ycc x=Some h ->
h+owed rate r t<=4+rate*room x /\(resumes r=true ->has_heap t)).
{ intros x h Off Hx Ex Hw;pose proof(YbH7 x Off _ _ _ Ex NT Hw)as Few.
destruct(idle_loop_end x r t Off Ex)as[(-> & ->)| ->];
[change(owed rate None x)with(rate*room x);split;[lia|intros _;exact Hx]|change(owed rate(Some Error)t)with 0;split;[lia|discriminate]]. }
destruct(classical_dec(Yoc s))as[On|Off];[|destruct(Idle s k Off Heap E W)as(A & B);split;[lia|exact B]].
pose proof On as(v & G & NZ).
unfold Ycc in E,W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;rewrite G in E,W;cbn beta iota delta[ValWord]in E,W.
destruct(bool_decide(v=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|].
cbn[negb andb]in E,W.
destruct(clock s=?0)eqn:C;[injection E as <- _;contradiction|].
apply N.eqb_neq in C.
cbn[negb andb]in W;destruct(evaluate(YU,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI YU(dec_clock s))as[j J].
assert(Inside:reached root start YU(dec_clock s))by(eapply reached_child;[exact Site|eapply while_body_run;[exact G|exact NZ|exact C]]).
destruct(Dear(dec_clock s)Inside M Heap res u j B nt J)as(Full & Kept);change(room(dec_clock s))with(room s)in Full.
rewrite <-Ybn,J in W;change(YI(While Yap YU))with 4 in W.
assert(Least:4+cheap<=(4+cheap)*n)by(rewrite <-(N.mul_1_r(4+cheap))at 1;apply N.mul_le_mono_l;lia).
assert(Stop:4+(j+0)+owed rate res u<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s)by lia.
assert(Go:(res=None \/res=Some panSem.Continue) ->forall h,source_work YI Ycc u=Some h ->evaluate(Ycc,u)=(r,t) ->
4+(j+h)+owed rate r t<=4+(4+cheap)*n+terminal+dear*(p/unit)+rate*room s /\(resumes r=true ->has_heap t)).
{ intros Way h H Rest.
assert(res=None)as -> by(destruct Way as[->| ->];[reflexivity|exfalso;exact(YamX _ _ _ B)]).
assert(Next:reached root start Ycc u)by(eapply reached_child;[exact Site|eapply while_next_run;[exact G|exact NZ|exact C|exact B|auto]]).
pose proof(YP _ _ _ _ B M)as Mu.
pose proof(Kept eq_refl)as Hu;change(owed rate None u)with(rate*room u)in Full.
destruct(classical_dec(Yoc u))as[Active|Off].
- destruct(Steps _ _ _ Site M On C Pot B Active)as(m & Pm & Less).
destruct(Rounds _ _ _ _ _ Site M On C Pot Second Heap B Active J)as(p' & Pp & Pay).
destruct(IH m Less p' u _ _ _ Pm Pp Hu Next Mu Rest NT H)as(Sum & Ha);split;[|exact Ha].
apply(ledger_step n m(dear*(p'/unit)) (dear*(p/unit))j(rate*room s) (rate*room u) (owed rate r t)h terminal Less);[|exact Sum].
destruct Pay as[(Le & K)|Le].
+ assert(dear*(p'/unit)<=dear*(p/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia);lia.
+ pose proof(unit_paid p' p Le).
pose proof(proj1(Done(dec_clock s)u Inside B M Heap None u j B nt J))as Charged.
change(j+rate*room u<=dear+rate*room s)in Charged;lia.
- destruct(Idle u h Off Hu Rest H)as(A & Ha);split;[lia|exact Ha]. }
destruct(YaQ YI Ycc u)as[h H].
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[apply YaKC in W;subst k;injection E as <- <-;split;[exact Stop|exact Kept]|contradiction nt;reflexivity|exfalso;exact(YamX _ _ _ B)];
change(While Yap YU)with Ycc in E,W;rewrite H in W;
change(Some(4+(j+h))=Some k)in W;apply YaKC in W;subst k;apply Go;auto.
Qed.
Definition ledger_total cap tokens:=5+(4+(4+cheap)*cap+terminal+dear*(tokens/unit)).
Hypothesis SameP:forall s t n,memory t=memory s ->globals t=globals s ->P s n ->P t n.
Theorem ledger_run_frames cap tokens:
(forall s,reached root start(Yh guestFn_run_frames)s ->mapped s ->exists n p,Yfv s n /\n<=cap /\P s p /\p<=tokens) ->
Ych rate root start(Yh guestFn_run_frames)(ledger_total cap tokens).
Proof using U Steps Rounds Dear Done SameP.
intros Initial s Re M Heap.
destruct(Initial s Re M)as(n & p & Pot & Hn & Pp & Hp).
assert(Low:(4+cheap)*n<=(4+cheap)*cap)by(apply N.mul_le_mono_l;exact Hn).
assert(Low2:dear*(p/unit)<=dear*(tokens/unit))by(apply N.mul_le_mono_l,N.div_le_mono;lia).
replace(ledger_total cap tokens)with(2+(1+((4+(4+cheap)*cap+terminal+dear*(tokens/unit))+2)))by(unfold ledger_total;lia).
refine(dec_at rate s(strlit "go")One(panLang.Const(n2w 1))_(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))_ eq_refl _).
refine(seq_at rate _ Ycc _ _ 2 _(fun u _ Hu=>return_at rate u Hu)).
set(x:=set_var(strlit "go")(ValWord(n2w 1))s)in *.
assert(Rx:reached root start(Seq Ycc(panLang.Return(panLang.Const(n2w 0))))x)by(eapply reached_child;[exact Re|eapply dec_run;reflexivity]).
intros q u i L Good I.
destruct(ledger_loop n p x q u i(YOs s x n eq_refl eq_refl Pot) (SameP s x p eq_refl eq_refl Pp)Heap
(reached_child _ _ _ _ _ _ Rx(seq_left_run Ycc _ x))M L Good I)as(A & G).
split;[lia|exact G].
Qed.
End Ledger.
End QaaX.

Module QdTp.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws.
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
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qdu Qac QbN.
Import Qca QAI QaY.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qh4 Qws QVZ.
Import QU QaC Qca Qdu QAI QaY QLp Q9v Qqg.
Import QMZ Q9J Q87 QWR.
Import QNY.
Import QN7 Q0Z QJv QKE.
Import Qaa8 QaaW QKF Q88.
Import Q4n Qaa9 Qaba.
Import Qcej.
Open Scope N_scope.
Local Opaque walk known Yeg Yii.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:
floor_ok p=true ->Ych witness_rate root start p n ->
Ych lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L & G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in *;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(Yip p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):
Yfq witness_rate root start(QnC.Ydb Yh9) ->
List.Forall(Yfc lean_rate root start)YV3.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 YRZ))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _ <- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.

Definition split_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 Y5b(YV3++Yatt lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YHg root start f args out) ->
List.Forall(Yfc lean_rate root start)R ->
YID lean_rate m R split_all=Some n ->
Ych lean_rate root start(Yh guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(YanE s(strlit "op")split_all eq_refl)as(a & Ia & Kn).
destruct(YQJ(YYi lean_rate m R)split_all n a C Ia)as(j & Q & Le).
unfold YYi in Q.
destruct(walk_ok lean_rate _ Yii R root start A
(Yot root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay & Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yeg Yrg in YID lean_rate m(split_rows m)split_all.

 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Yeg gs in YID lean_rate m(split_rows m)split_all=Some q) ->
List.Forall(Ycg root start)gs ->
Yfq witness_rate root start(QnC.Ydb Yh9) ->
Ych lean_rate root start(Yh guestFn_op_dispatch)q.
Proof.

intros Check G E.
refine(split_cost root start _ _ _(YmZ _ _ _ G)_ Check).
unfold split_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(YbwQ _ _ _ _ G)].
Qed.
Definition exit_rows m:=YkZ lean_rate(known m sharp_rows)Yii 200 YacJ[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)Yii(exit_rows m)200[]Ybv.

Definition lower_given:=List.app restore_given[(strlit "destroy_storage",Yqd)].
Lemma revert_exit_checked:Yg1(exit_cost(Yeg lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yeg YaZ Ybv walk known Yii.
Lemma revert_exit_paid {F} root(start:state 64 F):
List.Forall(Ycg root start)lower_given ->
Ych lean_rate root start Ybv revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ Yii _ root start(YmZ _ _ _ G)
(Yot root start)_ 200%nat _[]_ s(YhP _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Yup;[exact(YmZ _ _ _ G)|apply Yot|constructor].
- intros x a v A;discriminate A.
Qed.

Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YyE YU(Yh guestFn_destroy_storage)Yqd ->Ys9 Yi8 ->YGj lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Given(YaI _ _ Sm scratch_inside_rounds)) (YaI _ _ YJe(YaI _ _ YawG undo_inside_rounds)))).
intros input ctxt s0 k((G & Site & Union) & E & Logs & Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ycg YU s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yfq witness_rate YU s(QnC.Ydb Yh9)).
{ intros f ps body rt n D Q;exact(YoE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yfq lean_rate YU s(QnC.Ydb[(dispatch_name,mark_flat)])).
{ apply YLy.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yaac in D;injection D as _ <- _;exact(marked_dispatch _ _ Yrg mark_flat mark_checked Gm B). }

pose proof(YRn _ _ _ Gm)as Env.
assert(GU:List.Forall(Ycg YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YhB _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(Ycg YU s)new_given).
{ constructor;[|exact G].
refine(YhB _ _ "incorporate_child_on_success" Y1s scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(Ycg YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YhB _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(Ycg YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq Ygf Ybv) (Ya2 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq Ygf Ybv)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq Ygf Ybv) (1+(mark_select+5))eq_refl _).
refine(Yaq8 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YP _ _ _ _ L(M:mapped(Ya2 s)))Hu).
Qed.
End QdTp.

Module Qdec.
Import QzZ QiF QmL QY Qya QlI Qdd Qu9 QGv Qgw Qjq Qcz.
Import QPg Qjy QPt QJq QLE Qm5 QBc QcK QcW QZ Qap Qcc.
Import QaE Qc6 QaZ QbE QbS Qcy Qq7 QdX Qmm Qsa QPZ.
Import Qsm Qjz QwM QOf QuU Qky Qac Q5i Q5J QAD Q5x Q5w.
Import Q5K Q5L Q5j QbA QDF QPy Qo9 Qa3 QjL QoJ Qad Qae.
Import Basic.
Import Qdt Qau QkM Qam QsZ QsE Qod Qkz QkE QvA QpJ QhO.
Import QrN Qqf QKW QJP QLF QD0 QGn QMc QKm Qlg.
Import Qxx Qwv Qdn Qjw Qx3 Q6z.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qo3 Qj0 Qpz QLy QCJ Qj2 QnJ QdA QT QFm QDH Qkc.
Import QU Qmw QyP QaK Qek QiV Qbj Qzy Qak Qaj QaL QL9 QEv.
Import QEA QaV Qpb QQ Qex QZ8 Q0l Q5f Q5g Q3Q Q4R QR3 QZR.
Import QZ9 QSy Q5h Q4X Q26 Q0a Qyi QNG QO0 QjI Qab Qkv.
Import QcO Qgd QIp Qk8 Qkf Qga QmW QYo Q0Y Q0j.
Import Qps Qkm QTe QFR QXT QAr Q1B Qnb QRs.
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
Import QnM.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QNC QRw Qgj Qfm Qhq Qku Qb2 QvS.
Import QwD Qkq QeP Qk1 QkF Qai.
Import Qkx Qe6 Qfg Qeo QjQ Qec Qxd Qi1.
Import QcY QFr Qx5 QwP Qu4 Qju QkB QNB Qk4 QFJ QCK.
Import Qxj Qsq QvU QuC Qmp Q0J QaN Qqb QMR.
Import Qms Qaa QN Q3p QSg QWE QX7 Q20 Q6K Q3y Qwr Q3k.
Import QFj QGB Qaz QRi QhR QgS QkS QaQ Qb6 Qay QaH.
Import Qtt QJ Qbp QgZ QaC Qca Qa1 Qdi Qor Qcx Q3G.
Import Q3E Qa5 QEj Q5I QmQ QjV Qgi Qgl QhM QkJ QJV QXU.
Import Q3H QPT QY9 QcL Qyh QsD Q0k QPF QCB QcB QdC.
Import Qaw QHL Qjp Qia Qbh Q4m Qji Q5M Q0b Q3Y Q6a QXL.
Import QuR Qt9 Qao QV6 Q3F Qd7 Qbe QEi Qxu Qd1 Qis.
Import Qbr QiJ Qh4 QnC Q5y Q7z QLp QB9 Qyk QIH QIA QKe.






Import QIH QIA QKe.
Open Scope N_scope.
Import ListNotations.
Import QDV Qws QJv QKE Q0K Qaao QaaH.
Import Q8Q Q8W QPn QjQ Qam.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Q70 QMZ QnC.
Import QNY.
Import QbL8 QaaX.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+YUn<=cheap ->
covered_starts(fun _ _ s0 k=>YTD QG.entry_call(set_clock k s0)rate cheap) ->YGj rate YU terminal ->
covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yga rate s YU dear) ->
YGj rate(Yh guestFn_run_frames) (ledger_total 98 cheap dear terminal YBY(YBY+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Split)(YaI _ _(YaI _ _(YaI _ _ Dear Done)Yc7c)
(YaI _ _ Ydh(YaAs _ 3(YaI _ _ Ydh Yf7)))))).
intros input ctxt s0 k((D & Rounds) & ((Row & Fin) & Fund) & Facts & Late & Meter & _).
unfold start_setup in D;unfold Ygu in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_ & _ & _ & _ & Pay & _);destruct Late as(_ & Checked & _).
pose proof(YasJ input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YaXp 98 cheap dear terminal rate ltac:(lia)Pay(Yc3B input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)
Row Fin _ _ _ Fund).
intros s t q Me G;exact(YcZG s t q Me G).
Qed.

Import QadZ QN7 QKF QMo QLq Qcej QdTp QcQt.
Definition low_total:N:=Eval vm_compute in ledger_total 98 YaHv done_exit revert_exit YBY(YBY+98).
Theorem low_frames:Ys9 Yi8 ->YGj lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 YaHv done_exit revert_exit YBY(YBY+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear YIk G)(finished_dear YIk G));vm_compute;discriminate.
Qed.
End Qdec.

Module QdTq.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 Qt9 QuR QJ9 Q6k Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn QwZ.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Import Q0K QUg QuR Qdec Qcej QbL1 QKF Qt9 Q6k.
Lemma sign_check:Yg1(YbFr lean_rate(Yae9 Yrg))Yajl=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque YbFr Yae9.
Theorem delegation_paid_lower:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)Yajl).
Proof.
intros O;refine(Yb9 _ _ _(YaI _ _ O YbP7));intros input ctxt s0 k(G & Clear)s At.
assert(Gm:List.Forall(Ycg(Yh guestFn_set_delegation)s)Yrg).
{ constructor;[refine(YhB _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(Yeni(Yh guestFn_set_delegation)s lean_rate(Yae9 Yrg)_ Yajl(YhP _ _ sign_check)s(reached_root _ _)).
exact(YcdP _ _ _(YRn(Yh guestFn_set_delegation)s Yrg Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",Yajl)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 YoU)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yh7 YoU)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ycg root start)YoU ->Ych lean_rate root start(Yh guestFn_run_frames)low_total ->
Ych lean_rate root start(Yh guestFn_set_delegation)Yajl ->Yfq lean_rate root start(Ydb low_rows).
Proof.
intros G R D;refine(Ybkn lean_rate root start[] (Yh7 YoU)chain_names(YIu root start YoU G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YLy lean_rate root start[(strlit "set_delegation",Yajl)]_ _ _ _);[refine(YLy lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Ybqk as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjj YDV YDg ->YJF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(Ycg QG.entry_call start)YoU /\Yfq lean_rate QG.entry_call start(Ydb low_rows)).
Proof.
intros A C;pose proof(low_frames(Ybki(Y9T YU _ _ A)C))as R.
pose proof(delegation_paid_lower(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Yb9 _ _ _(YaI _ _(Ydi1 A C)(YaI _ _ R D))).
intros input ctxt s0 k(G & Hr & Hd);cbv zeta;pose proof(YdGF _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdTq.

Module Qded.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaSb QcL Qaw QdC Qax.
 

Import QdTq QcQn QbkB Qbmp Qa4S Qws Q5l QbEN Qa2v QaRr Qbmu Qbvo QOT Qcej.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->Ych lean_rate Ysy sys YaiT Qbvo.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(Yb9 _ _ _ Qbvo.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YPG witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",Qbvo.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yh7 system_list)system_rows Ysy with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YOa(row_price[] (Yh7 system_list)system_rows Ysy)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yh7 YoU low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ycg QG.entry_call start)YoU ->Yfq lean_rate QG.entry_call start(Ydb low_rows) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ycj Ysy sys merge_program Y50) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ych lean_rate Ysy sys YaiT Qbvo.system_builder_literal) ->
Ych lean_rate QG.entry_call start Ysy system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ycg Ysy x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ YaNq(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Ysy x system_list Gl)as E.
assert(Seed:Yfq lean_rate Ysy x(Ydb system_seed))by exact(Y38 _ _ _ _ _ _ _ Ybp9(Builder x Rx) (YdtP _ _ _ _ Rx _ _ Rows)).
pose proof(Ybkn lean_rate Ysy x[] (Yh7 system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Yatu lean_rate Ysy x[] (Yh7 system_list)system_rows Ysy system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->YGj lean_rate Ysy system_flat.
Proof.
intros G Bl M B;refine(Yb9 _ _ _(YaI _ _(low_lists G Bl)(YaI _ _ M B))).
intros input ctxt s0 k((L & Rows) & Mg & Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in YbSe(YaGd system_flat).
Definition tail_small:N:=Eval vm_compute in YbSe(YayX checked_small).
Lemma small_computed:YOa(YaGd system_flat)checked_small=true /\YOa(YayX checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+Qbmu.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+Qbmu.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjj YDV YDg ->YJF ->YaSb ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D & Facts) & Sys).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(Ya65 _ _ _ _ _ Sys u r z j At Mu(Ydb7 _ u M B U P At)E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(Yd07 _ u M B U P At));lia.
Qed.
End Qded.

Module Qdee.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq.
Local Opaque Yi guestAst.


Import Qiz Qbre QxH QG9.
Local Opaque evaluate.
Lemma byte_tail {F} i n b:YaAi i n 1 b ->
forall(s:state 64 F)x z,Ya s i x ->Ya s n z ->
clock s<=w2n z-w2n x+clock(snd(evaluate(While(chunk_guard i n 1 false)b,s))).
Proof.
intros(Delta & Keep & Zero & Stores)s x z.
remember(w2n z-w2n x)as j eqn:J;revert s x J.
induction j as[j IH]using(well_founded_induction N.lt_wf_0).
intros s x -> X Z;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold chunk_guard at 1;cbn[eval];rewrite X,Z;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n x)(w2n z))as[More|Done].
2:change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s =? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(Yor i b 1 Delta(dec_clock s)_ X)as D.
pose proof(Yor n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YCX _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[Yuo]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(YaLg _ _ _ Stores E).
- cbn[Yuo]in D,K;rewrite(proj1 WORD_ADD_0)in K.
assert(Step:w2n(x+n2w 1)%w=w2n x+1).
{ rewrite <- (n2w_w2n x)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt z);lia]. }
specialize(IH(w2n z-w2n(x+n2w 1)%w)ltac:(rewrite Step;lia)t _ eq_refl D K).
cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma YcCt {F} i n(s:state 64 F):
eval s(chunk_guard i n 8 true)=Some(ValWord(n2w 0)) ->
exists x z,Ya s i x /\Ya s n z /\ w2n z-w2n x<=7.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybc s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) := _ in c)with(negb(word_lo z(x+n2w 8)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
rewrite <-(n2w_w2n x),word_add_n2w,w2n_n2w in L.
pose proof(N.Div0.mod_le(w2n x+8) (dimword 64));lia.
Qed.
Lemma branches {F} g p q a b c(s:state 64 F):
clock s<=a+clock(snd(evaluate(p,s))) ->
(forall t,evaluate(p,s)=(None,t)->clock t<=b+clock(snd(evaluate(q,t)))) ->
clock s<=c+clock(snd(evaluate(q,s))) ->
clock s<=N.max(a+b)c+clock(snd(evaluate(Seq(If g p panLang.Skip)q,s))).
Proof.
intros A B C;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _).
- destruct(evaluate(p,s))as[[r|]t]eqn:E;cbn[snd]in A|-*;[lia|specialize(B t eq_refl);lia].
- rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];lia.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yj2 32+Yj2 8)+(0+(7+0)))(Yj2 8+(7+0)).
Theorem thin_budget {F} d : Ybbq d ->Ya2X d ->
@Ybnz F(Yh d)thin_ticks.
Proof.
unfold Ybbq,Ya2X. destruct(Y1U d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_ & _ & W & B & L)s D. unfold Y2b.
apply YafD with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yj2 32+Yj2 8)+(0+(7+0)))(Yj2 8+(7+0))).
unfold scan_suffix;apply branches.
- apply YcHF;[exact(scan_window _ _ _ wide ltac:(lia))|exact(scan_window _ _ _ medium ltac:(lia))|exact D].
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YOE;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YcCt _ _ _ Off)as(x & z & X & Z & Few);apply YOE;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YCX(panLang.Return _)0 eq_refl a). }
- apply YOE;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all: intros v Loop;destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];
destruct(YcCt _ _ _ Off)as(x & z & X & Z & Few);
apply YOE;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];
intros a _;exact(YCX(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End Qdee.

Module QczH.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq.
Local Opaque Yi guestAst.


Import Qiz Qbre QxH QG9.
Local Opaque evaluate.
Import Qdee.
 
Lemma Yhrx {F} i n b:YaAi i n 8 b ->
forall j(s:state 64 F)x z,Ya s i x ->Ya s n z ->
w2n z<w2n(x+n2w(8+8*N.of_nat j))%w ->
clock s<=N.of_nat j+clock(snd(evaluate(chunk i n 8 b,s))).
Proof.
intros(Delta & Keep & Zero & Stores)j.
induction j as[|j IH];intros s x z X Z Bound;unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;
unfold chunk_guard at 1;cbn[eval];rewrite(Ybc s i _ _ X),Z;cbn[ValWord word_cmp];unfold word_hs;
change(let '(_,_,c,_) := _ in c)with(negb(word_lo z(x+n2w 8)%w));rewrite word_lo_w2n;
destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[Done|More];cbn[negb];
try solve[change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia].
- change(w2n z<w2n(x+n2w 8)%w)in Bound;exfalso;exact(N.lt_irrefl _(N.lt_le_trans _ _ _ Bound More)).
- change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s =? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(Yor i b 8 Delta(dec_clock s)_ X)as D.
pose proof(Yor n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YCX _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
+ destruct r;cbn[Yuo]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(YaLg _ _ _ Stores E).
+ cbn[Yuo]in D,K;rewrite(proj1 WORD_ADD_0)in K.
specialize(IH t _ _ D K).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in IH.
replace(8+(8+8*N.of_nat j))with(8+8*N.of_nat(Datatypes.S j))in IH by lia.
specialize(IH Bound);unfold chunk in IH;cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma Yhpn {F} i n(s:state 64 F):
eval s(chunk_guard i n 32 true)=Some(ValWord(n2w 0)) ->
exists x z,Ya s i x /\Ya s n z /\ w2n z<w2n(x+n2w 32)%w.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybc s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) := _ in c)with(negb(word_lo z(x+n2w 32)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 32)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
exact L.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yj2 32+3)+(0+(7+0)))(Yj2 8+(7+0)).
Theorem thin_budget {F} d : Ybbq d ->Ya2X d ->
@Ybnz F(Yh d)thin_ticks.
Proof.
unfold Ybbq,Ya2X. destruct(Y1U d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_ & Wide & W & B & L)s D. unfold Y2b.
apply YafD with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yj2 32+3)+(0+(7+0)))(Yj2 8+(7+0))).
unfold scan_suffix;apply branches.
- apply YOE;[apply scan_window with(d:=32);[exact wide|lia|exact D]|].
intros t E;destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 Wide))))E)as[_ Stop].
destruct(Yhpn _ _ _ Stop)as(x & z & X & Z & Off).
exact(Yhrx _ _ _ W 3%nat t x z X Z Off).
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YOE;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YcCt _ _ _ Off)as(x & z & X & Z & Few);apply YOE;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YCX(panLang.Return _)0 eq_refl a). }
- apply YOE;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all: intros v Loop;destruct(while_exit _ _ _ _(fun x y=>YaLg _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];
destruct(YcCt _ _ _ Off)as(x & z & X & Z & Few);
apply YOE;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];
intros a _;exact(YCX(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End QczH.

Module QaQR.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import option.
Import mlstring.
Import asm.

Import panLang.
Import panSem.
Import QhQ.
Open Scope N_scope.

Import QU.

Import Qdz.
Import Ast.
Import string.

Import panProps.
Import QT QN QtJ QoM.

Import Qa0.
Import Qwm.


Import QkY Qmq.
Local Opaque Yi guestAst.


Import Qiz Qbre QxH QG9.
Local Opaque evaluate.
Import Qa5 Qoy QaH Qdt QczH Qb3 Qay QQ QBd QQE.
Definition copy:=Eval vm_compute in 38+96*thin_ticks.
Definition zero:=Eval vm_compute in 36+65*thin_ticks.
Lemma Yacq F:@YMz F(fact "memcpy" copy).
Proof.
refine(QBd.named "memcpy" (Yh guestFn_memcpy)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(Yas0 YI _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(thin_budget _(proj1 checked_memory_routines) (proj1 actual_scans)s D).
change copy with(38+96*thin_ticks);lia.
Qed.
Lemma zero_bound F:@YMz F(fact "memzero" zero).
Proof.
refine(QBd.named "memzero" (Yh guestFn_memzero)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(Yas0 YI _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(thin_budget _(proj2 checked_memory_routines) (proj2 actual_scans)s D).
change zero with(36+65*thin_ticks);lia.
Qed.
Print copy.
Print zero.
End QaQR.

Module QdTr.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaH QdG Qa5 Qay.
Open Scope N_scope.

 
Theorem Ykqj {F} charge g body(inv:state 64 F -> N -> Prop)price final
(step:forall s n v r u,inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k -> k<=match r with None | Some panSem.Continue =>price | _=>final end) /\
match r with
| None | Some panSem.Continue => exists m,m<n /\ inv u m
| _ => 0<n end) :
forall n s r t,inv s n -> evaluate(While g body,s)=(r,t) -> r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=final+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;lia|].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as[bound next].
destruct(YaQ charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite <- Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection W as <-;nia].
all: destruct next as(m & smaller & next);
destruct(YaQ charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as <-;nia.
Qed.
End QdTr.

Module QdTs.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qiz Qb6.
Import Qa6t Qjd Qbd QaP.
Lemma Ygkd {F} (s:state 64 F)e v:
eval s(LoadByte e)=Some v ->exists x:word 8,v=ValWord(w2w x).
Proof.
cbn[eval];destruct(eval s e)as[[[w]|ps|nm ps]|];try discriminate.
destruct(mem_load_byte _ _ _ _)as[x|];try discriminate;intros[= <-];exists x;reflexivity.
Qed.
Lemma YjMY {F} (s t:state 64 F):
evaluate(YFh,s)=(None,t) ->eval s Yboq=Some(ValWord(n2w 0)).
Proof.
intro E;pose proof E as D;rewrite diff_structure in D.
destruct(YdH _ _ _ _ _ _ D)as(v & u & V & _).
assert(P:exists x y:word 8,v=ValWord(n2w(N.lxor(w2n x)(w2n y)))).
{ unfold Yboq,probe in V;cbn[extra.OPT_MMAP eval]in V.

destruct(eval s(LoadByte YasO))as[a|]eqn:A;[|cbn[eval]in A;rewrite A in V;discriminate V].
destruct(eval s(LoadByte(Op Add[local_arg "b";local_arg "i"])))as[b|]eqn:B;[|cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V;discriminate V].
assert(R:eval s(LoadByte YasO)=Some a)by exact A.
cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V.
destruct(Ygkd _ _ _ R)as[x ->];destruct(Ygkd s(Op Add[local_arg "b";local_arg "i"])b B)as[y ->].
exists x,y;change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some v)in V;injection V as <-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
destruct P as(x & y & ->);destruct(decide(x=y))as[->|Ne];[now rewrite N.lxor_nilpotent in V|].
exfalso;exact(Yeov _ _ _(Ydlj _ _ Ne)V E).
Qed.
Lemma YhY1 {F}(s t:state 64 F)j:
evaluate(YFh,s)=(None,t) -> source_work YI YFh s=Some j ->j<=22.
Proof.
intros E J;rewrite QdG.Ybn,diff_structure in J;cbn[work_layer]in J.
rewrite(YjMY _ _ E)in J.
set(mid:=set_var(strlit "x") (ValWord(n2w 0))s)in *.
assert(Skip:evaluate(If branch_guard YbbJ panLang.Skip,mid)=(None,mid)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(evaluate(panLang.Skip,mid)=(None,mid));rewrite evaluate_eqn;reflexivity. }
unfold mid,set_var in Skip;rewrite Skip in J.
cbn[work_layer]in J.
assert(G:eval mid branch_guard=Some(ValWord(n2w 0)))by reflexivity.
unfold mid,set_var in G;rewrite G in J.
rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[negb work_layer YazA]in J;injection J as <-;vm_compute;discriminate.
Qed.
End QdTs.

Module QdTt.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qiz Qb6.
Import QdTr QdTs.
 
Definition Ybpt:=1+Yj2 1.
Theorem Yh7b {F}:@Ycm F YI(Yh guestFn_htab_first_diff) (236+26*Ybpt).
Proof.
intros s r t k M E Ok Work.
replace(236+26*Ybpt)with(2+(234+26*Ybpt))by lia.
eapply(Yqr(strlit "i")One(Const(n2w 0))_ s t r k(234+26*Ybpt));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as <-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in *.
replace(234+26*Ybpt)with(1+((229+26*Ybpt)+4))by lia.
refine((Ys3 st(While Y7F YFh) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (229+26*Ybpt)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(rank:=fun p:state 64 F=>1+Yahd p 1).
assert(B:total<=229+26*rank st).
{ refine(Ykqj YI Y7F YFh(fun p n=>mapped p /\ n=rank p)22 225 _(rank st)st res fin(conj M eq_refl)Loop Nt total W).
intros p n v out mid(Map & ->)Guard Nz Cl Body GoodBody.
split.
* intros j J;pose proof(Ya4y _ 8 _(eq_refl:YaHp YFh 8=Some 225) (Y9q _ _ Yeot) (dec_clock p)_ _ _ Map Body GoodBody J)as Exp.
destruct out as[oo|];[destruct oo|];try exact Exp.
all: destruct(YdrZ(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[Nor _];try discriminate;exact(YhY1 _ _ _ Body J).
* destruct out as[oo|];[destruct oo|];try solve[unfold rank;lia].
all: destruct(YdrZ(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[_ Less];
exists(rank mid);split;[unfold rank;apply N.add_lt_mono_l;exact Less|split;[exact(YP _ _ _ _ Body Map)|reflexivity]].
}
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,Ybpt;apply N.add_le_mono_l;unfold Yahd,Yj2.
destruct(eval st YasO)as[[[w]|xs|nm xs]|];try lia. unfold Ywx;rewrite !N.div_1_r;lia.
- intros mid _ res fin val _ _ Ret;rewrite QdG.Ybn in Ret;now injection Ret as <-.
Qed.
End QdTt.

Module Qbyc.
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
Import Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm QUx QavZ Qboz QaUU.
Import Qbft.
Import Qbfg Qaq2 Qdn Qml Qaxk Qu1 QMd Qa3P QaoU QUn QBx QJ Qpc.
Import Qbmm QGV QAi Qbhw Qbfz QbN Qbd QbbI QaP Qbe QbvP QbbJ QbbK QbcX QM9 Qrp QaOY Qa45 Qat Qfb Qdx QaTB Qa1J Qa46 Qb6 QqD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QbIs QDB QaQR QdTt.
Definition setters:=List.fold_left YarZ(List.map strlit["htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"])
(header_table |+ (strlit "memcpy",QaQR.copy) |+ (strlit "htab_first_diff",236+26*Ybpt)).
Lemma Yg5u F:@Ydk F(YaZ setters).
Proof.
assert(C:YmF(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yh guestFn_memcpy)One)by look_up.
assert(D:YmF(strlit "htab_first_diff") [(strlit "a",One);(strlit "b",One);(strlit "key_len",One)] (Yh guestFn_htab_first_diff)One)by look_up.
unfold setters;apply Ya58.
exact(YmI _ _ _ _ _ _(YmI _ _ _ _ _ _(Yb0q F)C(Yacq F _ _ _ C))D Yh7b).
Qed.
Definition Yk9e:=normal_quote_using YeBl(YaZ setters) (Yh guestFn_htab_set).
Definition YbPQ:=Eval vm_compute in match Yk9e with Some v=>v|None=>0 end.
Print YbPQ.
Lemma YbyW F:@Ycm F YI(Yh guestFn_htab_set)YbPQ.
Proof.
refine(YAk _ _(Yg5u F)_ _ YgbV _).
vm_compute;reflexivity.
Qed.
End Qbyc.

Module QdTu.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qvy Qdf Qbv Qac QaP Qav QaW QazD Qbs QcE QKy QaM Qc0 QaB QaZ Qq8 QaD QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR Qj8 QauB ProtectedGlobal Qah QqC Qa4e QaPb QaQ6 QaOD Qay QaH Qab QbB.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Open Scope N_scope.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(YavS++YajM)).
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.
Open Scope N_scope.
Import Qat4.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).

 
Definition merge_callee(x:N)(f:mlstring):option N:=
if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 6349299548827 else None.

Definition merge_step:N:=7605162226600.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->f<>strlit "htab_set" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N S;destruct(decide _)as[E|_];[contradiction|].
do 3(destruct(decide _)as[->|_];[injection H as <-;vm_compute;reflexivity|]).
destruct(decide _)as[E|_];[contradiction|discriminate].
Qed.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k /\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m /\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:Ycj merge_program s YA9 n ->@Ykr F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as <-|contradiction].
assert(E:p=YA9).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YA9,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _ <- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+ vm_compute in D;injection D as <- <- <-.
change(Some 6349299548827=Some k)in P;injection P as <-.
exact(Yfu _ _ _ _(Qbyc.YbyW F)).
+ exact(Yfu _ _ _ _(YN6 _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:Ycj merge_program s YA9 n ->Ycj merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k & Q & Le).
intros u r t j At M E Good W.
pose proof(Y4f merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:Ycj merge_program s YA9 n ->outer_entries s M ->
Ycj merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:Qdx.YbV u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in *.
assert(Exact:Qdx.YbV u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YbdB;intros v V.
destruct(Outer u v At V)as(c & -> & Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YbdB;intros z Z;cbn[eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in *.
assert(Mx:mapped x)by exact Map.
apply(YGN _ finish _ 2 x Mx);[|exact(@Ye7 F _ YN6 finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(YbQa c)Le)].
refine(@YcAt F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(price_round Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Theorem priced_merge_work M:mapped s ->Ycj merge_program s YA9 n ->outer_entries s M ->
Qdx.YbV s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m & Q & Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply Y3M;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as <- <-;exact(price_stage M Sites Outer). }
pose proof(Y4f merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in *;lia.
Qed.
End Budget.
End QdTu.

Module Qdef.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Open Scope N_scope.
Import QcQk Qcn5 Qbyb QbIw Qa83 QiJ QbBx QY QpJ QhO.
Import finite_map.
Import mlstring.
Import Qdd3 Qdd4 Q5k Q1c Qab.
Import words.
Import Qdd5 Qb6R QdTu.
Import QcPN Qgl QhM QkJ QbkB QbQJ QiJ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls merge_program Y50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Definition YcDe:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YltP:priced_merge(union_allowance inner_limit)inner_limit=YcDe.
Proof. vm_compute;reflexivity. Qed.
Theorem YltN:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->
Qdx.YbV s merge_program YcDe).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YhfH Ydh Yf7))).
intros input ctxt s0 k(Facts & Seeds)sys s Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(Seeds sys s Root At)as(bs & tx & arr & extra & H & Old & hp & old & others & Src & bw & ow & T & Fc & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(YgoQ _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(YgoO _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_ & Outer).
rewrite <-YltP.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition Yd02:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->Ycj Ysy sys merge_program YcDe).
Theorem YfcX:Yd02.
Proof.
refine(Yb9 _ _ _ YltN).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YcDe.
End Qdef.

Module Qam6.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YcmU:=881.


Theorem YiJr {F} (s t:state 64 F)ev balance q r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->
Yaa9(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(YaPZ,s)=(None,t) ->
exists left,memory t(ev+n2w 64)%w=panSem.Word left /\w2n left+Yaa9(w2n q)=w2n balance /\w2n q<=YcmU.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Run & _ & ->).
change(match eval s YbLN with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(YdK3 s q r QR)in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Y45 entry mid ev balance(n2w(Yaa9(w2n q)))ret Ev eq_refl Gas Run)as(left & Cell & Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold Yaa9 in Eq;unfold YcmU;lia]].
Qed.
Lemma YcP8 {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:
code charge=Yi ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->
eval charge(Ya7(strlit "ev")64)=Some(ValWord balance) ->
FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->
Yaa9(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(YaPZ,charge)=(None,paid) ->
evaluate(length_guard,paid)=(None,at_call) ->
entry_call at_call(strlit "bn254_pairing_check")Ybct pc ls rt ->
pc=Yh guestFn_bn254_pairing_check /\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q /\w2n q<=YcmU.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(YeE0 _ _ Guard);subst at_call.
destruct(YiJr _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left & _ & _ & Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(QaY.YxW _ _ _ _ E))).
destruct Entry as(vs & Args & Look & _).
change(Ybct)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yh guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YfXC {F} (s:state 64 F):=exists ev balance q rem,
code s=Yi /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya7(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
Yaa9(w2n q)<dimword 64 /\w2n balance<=30002500.

Definition YbYV {F} (s:state 64 F):=forall caller,
caller_path Yai0 YE7 caller Yqe s ->exists charge paid,
YfXC charge /\evaluate(YaPZ,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YesX {F} (s:state 64 F):=exists ev bal,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya7(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YiJm {F} (s t:state 64 F):
Yx t=Yx s ->memaddrs t=memaddrs s ->
YesX s ->YesX t.
Proof.
intros Frame Domain(ev & bal & Ev & Read & Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ya7 in Read|-*;cbn[eval]in Read|-*.
rewrite(Ydy s _ _ _ Ev)in Read;rewrite(Ydy t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YiJl {F} (s caller:state 64 F)n:
mapped s ->Ycvf s n ->w2n n<=2^32 ->YesX s ->
caller_path Yai0 YE7 caller Yqe s ->
exists charge paid,YfXC charge /\evaluate(YaPZ,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Ydfx _ _ _(proj1 M)Len Path)as(charge & paid & Frame & Code & QR & R & Fee & Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YiJm s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)
as(ev & bal & Ev & G & Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold Yaa9;rewrite w2n_n2w,N.mod_small;[apply YePR;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YiJq {F} (s:state 64 F):= exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s(ev+n2w 112)%w /\Yj s ev 112=panSem.Word msg /\
memaddrs s(msg+n2w 96)%w /\Yj s msg 96=panSem.Word n /\
memaddrs s(ev+n2w 64)%w /\Yj s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.
Lemma YiJo {F} (s:state 64 F):mapped s ->YiJq s ->YbYV s.
Proof.
intros M(ev & msg & n & gas & Ev & DM & Msg & DN & Len & DG & Gas & Fit & Cap)caller.
apply(YiJl s caller n M).
- exists msg;split;[exact(YeC _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(YeC _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg /\
Yj s msg 96=panSem.Word n /\Yj s ev 64=panSem.Word gas /\w2n n<=2^32 /\w2n gas<=30002500.

Lemma frame_values_preserved {F} (s t:state 64 F):
Yx t=Yx s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap);unfold Yx in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in *;rewrite Mem,Gl;auto 8.
Qed.
Theorem YcP9 {F} (s:state 64 F):mapped s ->frame_values s ->YbYV s.
Proof.
intros Map(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl P)as(v & Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(Y5U s(Yfl(strlit "ev")112)_ v(Ydy s _ ev _ Ev)Read).
pose proof(YeC s ev 112 msg Ev DM Msg)as M.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl NPath)as(v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(Y5U st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybc st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Ycvf s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Ydfx _ _ _(proj1 Map)L Path)as(charge & paid & Frame & C & QR & R & Fee & Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(YePx charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YiJo s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End Qam6.

Module QcQu.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import QaAv QYr QaxK QbRo QYq QYg Q9g QaFx Qas5 QaAJ Qdn Qml Qb6 Qay Qb3 QAi Qdx QU.
Import QbMN QcS8 Qcfs QHs Qcpl QaAY.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs Qbfw Qa7T QAb Qaw QVs.
Import Parameters SourceSemantics.

Import Qiz QcpB QbqC Qvj QaJ.
Import QcfT QsY QcB5 QcpP Qae QZ.
Import QcfU QcpA.
Import Base Classical.
Import words alignment.
Import list.
Import asm.

Import SourceSemantics.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 Qyy.


Import QbEL Qyy Qas3 QaP Qdn Qb6 QqD.
Import Qnj.

Import Qdn QaVP QazU Qtx.
Import Qbu QaFO QaNK QaSf QaET Qa3L QVs.
Import QcpA QdcA Qcy7 QaAv.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Definition YkUW:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YdTF:state2:=List.fold_left(take trial_text)YkUW YcpW.
Definition YczO:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YdTF 420 YaKs[])=Some YczO.
Proof. vm_compute;reflexivity. Qed.
Lemma YkUX F:good F YdTF.
Proof. unfold YdTF;apply(plan_good F trial_text(trial_text_ok F));exact(YgcW F). Qed.
Lemma Ylkk {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Ycm F YI p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as <-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YkU1 {F}:@Ycm F YI YaKs YczO.
Proof. exact(Ylkk YdTF 420 YaKs YczO(YkUX F)rotate_checked). Qed.
Local Opaque YczO.
Definition YdTH:N:=1+(913789+YczO).
Definition YczP:N:=1000+YdTH.
Theorem Ylx2 {F} (s:state 64 F)a b qb n lead inv v:
n<13 ->YamW lead inv ->Yzn a b ->Yzn qb a ->Yzn qb b ->
YaHt s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YXm s a 13 v ->
Qdx.YbV s YJr YdTH.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(YfRB s a v Slot Cert)as[fuel Index].
apply(YGN(panLang.While YO4 division_iteration)YaKs 913789 YczO s(proj1 Ctx)).
- exact(Yf2e s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YkU1 F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YblX:=YI YLm+(YI YLm+(before+YczP))*14.
Hypothesis Before:@Ycm F YI(before_mark Yad2 YDj)before.
Hypothesis Finish:@Ycm F YI YaWj finish.
Hypothesis Start:@Ycm F YI(before_mark Yany QaET.inverse_body)start.
Local Opaque YDj YJr YaZ YGL source_work evaluate.
Lemma Ylx1(s t:state 64 F)r k:mapped s ->YbrZ s ->
evaluate(YDj,s)=(r,t) ->r<>Some TimeOut ->source_work YI YDj s=Some k ->k<=before+YczP.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(YbFe _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u & Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YczP,YdTH in *;lia.
- destruct(YdLk _ _ _ _ _ Path _ _ E)as(last & Run).
destruct(YaQ YI YJr u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(Ydxb _ _ M Arrays Path)as(n & Inputs).
destruct Inputs as(a & b & qb & x & y & tmp & lead & inv & v & Small & Inv & AB & QA & QB & C & D & Deg & _).
pose proof(Ylx2 u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YczP,YdTH in *;lia.
Qed.
Lemma YhhP(s t:state 64 F)r k:mapped s ->YaWi s ->
evaluate(YLm,s)=(r,t) ->r<>Some TimeOut ->source_work YI YLm s=Some k ->k<=YblX.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st /\YaWi st /\n=1+YUt st).
assert(B:k<=YI YLm+(YI YLm+(before+YczP))*(1+YUt s)).
{ eapply(YnI YI Ycmg YDj inv(before+YczP));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a & b & qb & x & y & tmp & Init) ->]]G NZ C Run NT.
pose proof(Yfea _ _ _ _ _ _ _ Init)as At.
assert(A:YbrZ(dec_clock st))by(apply YevM;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(Ylx1(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yc1k _ _ _ Run)].
exists(1+YUt u);split.
- pose proof(Yevz(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YUt(dec_clock st)=YUt st).
{ unfold YUt;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YdON;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YP _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YevL(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YblX;pose proof(YepF s);nia.
Qed.
Local Opaque YLm YaWj.
Lemma YlxY(s t:state 64 F)r k:mapped s ->YaWi s ->
evaluate(YajY,s)=(r,t) ->r<>Some TimeOut ->source_work YI YajY s=Some k ->
k<=1+YblX+finish.
Proof.
intros M I E NT W;rewrite YaU2 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(evaluate(YLm,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaQ YI YLm s)as(j & J).
pose proof(YhhP _ _ _ _ M I Loop NT J);rewrite <-!Ybn,J in W;injection W as <-;change(1+j<=1+YblX+finish);lia.
- destruct(YaQ YI YLm s)as(j & J).
pose proof(YhhP _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaQ YI YaWj mid)as(h & H).
pose proof(Finish mid r t h
(YP _ _ _ _ Loop M)E NT H).
rewrite <-!Ybn,J,H in W;injection W as <-;change(1+(j+h)<=1+YblX+finish);lia.
Qed.
Theorem YlxZ(s t:state 64 F)r k:
mapped s ->YevD s ->evaluate(QaET.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI QaET.inverse_body s=Some k ->k+1<=start+(1+YblX+finish).
Proof.
intros M Init E NT W;exact(YbhG _ _ _ _ start(1+YblX+finish)s r t k YclC Start ltac:(lia)
(fun u P Mu r' t' j=>YlxY u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem Ylx0(s t:state 64 F)r k:
mapped s -> evaluate(QaET.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI QaET.inverse_body s=Some k ->k+1<=start+(1+YblX+finish).
Proof.
intros M E NT W;apply(YlxZ s t r k M);try assumption.
intros u Path;destruct(YeVC s u M Path)as(hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YOO List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YeAv st u hp Map Ptr Init)as Dom.
assert(Space:YbIF hp).
{ split;[exact(proj1(YBS _ Dom))|split;[rewrite(YdOR hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YLw hp Dom)]]. }
refine(Yeaj u hp _ Space(YeEA st u hp(YeVF st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YZY _ _ _ _ _ Init _ _(reached_root YajV st))).
Qed.
End Sharp.
Definition Yd12:N:=Eval vm_compute in start_price+(1+YblX before_price+finish_price).
Print Yd12.
Section Sound.
Context {F:Type}.
Local Opaque YLs YaZ YcpW.
Theorem Ylx3:@Ycm F YI(Yh guestFn_fq12_inv)Yd12.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(Ylx0 before_price finish_price start_price(YctI _ _ _ A) (YctI _ _ _ C) (YctI _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YblX before_price+finish_price))with Yd12 in L;lia.
Qed.
End Sound.
End QcQu.

Module Qb0K.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn QqD QaVP QaXm Qhw QpK.
Import Qi2 Qnj Q5r QTk Qcy7.
Import QcQu.
Open Scope N_scope.

 
Definition Y3k:=Ybdv |+ (strlit "fq12_inv",Yd12).
Lemma YbYW {F}:@Ydk F(YaZ Y3k).
Proof.
assert(D:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(YmI _ _ _ _ _ _ Ycku D Ylx3).
Qed.
Definition YavC:list row:=Eval vm_compute in List.fold_left(YanY Y3k)YaTA([]:list row).
Lemma few_computed:list_eqb YbOT(List.fold_left(YanY Y3k)YaTA[])YavC=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YiJn:List.fold_left(YanY Y3k)YaTA[]=YavC.
Proof. exact(Yb2N _ row_same _ _ few_computed). Qed.
Theorem YduV {F}:List.Forall(row_fine F)YavC.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YdrD Y3k YaTA YbYW[] (List.Forall_nil _))_ YiJn). Qed.
End Qb0K.

Module QaZs.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QaZB QaIC Qawg.
Import QU Q5r Qi2 Qnj QTk QbQF.
Local Opaque evaluate Yi source_work.
Import Qam6 QcQu Qb0K.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,YcmU))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price Y3k YavC 6000 YaP1 few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Ydk F(YaZ m) ->List.Forall(row_fine F)T ->
match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->YbV s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite <-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque Y3k YavC body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YcmU ->YbV s YaP1 few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(YfA x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as <-.
unfold Ya in Q;rewrite Q in V;injection V as <-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known Y3k YavC 6000 YaP1 few_pairs few_check_price s YbYW YduV few_computed M K).
Qed.
Definition few_wrapper_price:N:=Y8w+YI YE7+few_check_price+YaYc.
Theorem few_wrapper_work {F} root(start s:state 64 F):
reached root start Yqe s -> mapped s ->
YbYV s ->
YbV s Yqe few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YE7+(few_check_price+YaYc)).
assert(Suffix:forall u,caller_path Yai0 YE7 u Yqe s ->mapped u ->YbV u YE7 suffix).
{ intros u Path Mu.
pose proof(YZY _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge & paid & Values & Meter & Guard).
destruct Values as(ev & bal & q & rem & C & Ev & G & QR & Fit & Cap).
change(YbV u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Ybct Y8y)
(YI YE7+(few_check_price+YaYc))).
apply(YbYu _ _ _ _ _ few_check_price YaYc _ Mu).
- intros body ls rt Entry.
destruct(YcP8 _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> & Count & Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Ye7 F _ Yalc _ _ post_price). }
pose proof(YbhG _ _ _ _ Y8w suffix s r t k checker_cut
(@Ye7 F _ Yalc _ _ prefix_price)
ltac:(unfold suffix,YaYc;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in *;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start Yqe s ->mapped s ->frame_values s ->YbV s Yqe few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YcP9 s M V)). Qed.
End QaZs.

Module QaRv.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

 
Local Transparent Yi guestAst.
Lemma shift_decl:YmF(strlit "nlz32") [(strlit "x",One)] (Yh guestFn_nlz32)One.
Proof. look_up. Qed.
Lemma big_decl:YmF(strlit "bn_divmnu") [(strlit "q",One);(strlit "r",One);(strlit "u",One);(strlit "m",One);(strlit "v",One);(strlit "n",One);(strlit "un",One);(strlit "vn",One)] (Yh guestFn_bn_divmnu)One.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Definition down_state(E:env)x c top(l:env) (_:world) (a:N):Prop:=exists i,i<=512 /\l=upd x(ValWord(n2w i))E /\a+c*i<=top.
Definition down_with(E:env)x y c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=513 /\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*i<=top.
Definition up_state(E:env)x m c top(l:env) (_:world) (a:N):Prop:=exists i,i<=m /\l=upd x(ValWord(n2w i))E /\a+c*(m-i)<=top.
Lemma more_left i:i<wrap ->(if word_cmp Lower(n2w 0) (n2w i:word 64)then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<i.
Proof. intros B G;destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]. Qed.
Lemma more_up i m:i<wrap ->m<wrap ->(if word_cmp Lower(n2w i:word 64) (n2w m)then n2w 1 else n2w 0:word 64)<>n2w 0 ->i<m.
Proof. intros A B G;apply Yv4 in G;cbn[word_cmp]in G;rewrite YqS,!small_word in G by assumption;apply N.ltb_lt;exact G. Qed.
Definition up_with(E:env)x y m c top(l:env) (_:world) (a:N):Prop:=exists i v,i<=m /\l=upd x(ValWord(n2w i)) (upd y(ValWord v)E) /\a+c*(m-i)<=top.
Definition trial_state(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r g,w2n q<2^32 /\l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*(w2n q+(if g then 1 else 0))<=top.
Lemma trial_down(q x y:word 64):(if word_cmp Lower x(q*y)%w then n2w 1 else n2w 0:word 64)<>n2w 0 ->0<w2n q.
Proof.
intro G;apply Yv4 in G;destruct(N.eq_dec(w2n q)0)as[Z|];[|lia].
assert(q=n2w 0)as -> by(apply word_eq_w2n;exact Z);cbn[word_cmp]in G.
replace(n2w 0*y)%w with(n2w 0:word 64)in G by(rewrite <-(n2w_w2n y),word_mul_n2w,N.mul_0_l;reflexivity).
rewrite YqS in G;apply N.ltb_lt in G;change(w2n(n2w 0:word 64))with 0 in G;lia.
Qed.
Lemma one_less(q:word 64):0<w2n q ->w2n(q-n2w 1)%w=w2n q-1.
Proof. intro H;rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Ltac parts:=match goal with H:YbMZ ?v |- _=>destruct H as(? & ? & -> & ?)end.
Ltac open_tracked:=match goal with |- tracked _ _ _ _ _ _ _=>refine(conj _(conj _ _));cbv beta;[try exact I| |]end.
Definition big_round:N:=257698200000.  
Section Size.
Variable width:N.
Hypothesis bound_width:width<=512.
Definition big_price:N:=(width+1)*big_round+250000.
Ltac fin Hx:=try(apply Hx;unfold after,big_price,big_round in *;lia).
Ltac fields:=progress(repeat match goal with |-context[EL ?i(?x::?l)]=>let v:=eval lazy in(EL i(x::l))in change(EL i(x::l))with v end);cbv iota beta.
Section Steps.
Variables(T:specs) (d:nat).
Definition kept p e w a kx kb kn kr:Prop:=vc T(goes T d)p e w a kx kb kn kr.
Lemma kept_goes p e w a kx kb kn kr:match p with While _ _=>False|_=>True end ->kept p e w a kx kb kn kr ->goes T(Datatypes.S d)p e w a kx kb kn kr.
Proof. intros N0 H;destruct p;try contradiction N0;exact H. Qed.
Lemma kept_seq p q e w a kx kb kn kr:kept p e w(after a(pcost(Seq p q)))kx kb(fun l w a=>kept q l w a kx kb kn kr)kr ->kept(Seq p q)e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_dec x sh t q e w a kx kb kn kr:kx(after a(pcost(Dec x sh t q))) ->
ev e w t(fun v=>kept q((x,v)::e)w(after a(pcost(Dec x sh t q)))kx(fun l=>kb(drop_name x l)) (fun l=>kn(drop_name x l))kr) ->kept(Dec x sh t q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_if t p q e w a kx kb kn kr:kx(after a(pcost(If t p q))) ->
ev e w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept p e w(after a(pcost(If t p q)))kx kb kn kr) /\(c=n2w 0 ->kept q e w(after a(pcost(If t p q)))kx kb kn kr))) ->kept(If t p q)e w a kx kb kn kr.
Proof. exact(fun A B=>conj A B). Qed.
Lemma kept_open p e w a kx kb kn kr:vc T(goes T d)p e w a kx kb kn kr ->kept p e w a kx kb kn kr.
Proof. exact(fun H=>H). Qed.
Lemma kept_turn t q I l w a(kx:N ->Prop) (kn:env ->world ->N ->Prop)kr:kx(after a(pcost(While t q))) ->
ev l w t(fun v=>word_of v(fun c=>(c<>n2w 0 ->kept q l w(after a(pcost(While t q)))kx kn I kr) /\(c=n2w 0 ->kn l w(after a(pcost(While t q)))))) ->turn T(goes T d)t q I l w a kx kn kr.
Proof. exact(fun A B=>conj A B). Qed.
End Steps.
Global Opaque kept.
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,big_round in *;lia|reduce;split;intro G].
Ltac one_step:=lazymatch goal with
| |- goes _ _(While _ _)_ _ _ _ _ _ _=>fail
| |- goes _ _ _ _ _ _ _ _ _ _=>apply kept_goes;[exact I|]
| |- kept _ _(While _ _)_ _ _ _ _ _ _=>apply kept_open;cbn[vc]
| |- kept _ _ ?p _ _ _ _ _ _ _=>first[apply kept_seq|apply kept_dec|apply kept_if|apply kept_open];reduce end.
Ltac downs:=match goal with |-context[(n2w ?i-n2w 1)%w]=>rewrite(YbqP i)by(unfold wrap;lia)end.
Ltac lwalk:=repeat first[exact I|parts|downs|progress intros|progress values|shifts|fields|open_tracked|unknown|one_step|match goal with |- _ /\ _=>split end].
Lemma span_word m n:n<=m ->m<=512 ->(n2w m-n2w n+n2w 1:word 64)%w=n2w(m-n+1).
Proof. intros A B;apply word_eq_w2n;rewrite sum_value;rewrite ?sub_value;rewrite ?small_word;unfold wrap;try lia;change(w2n(n2w 1:word 64))with 1;lia. Qed.
Definition big_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word _);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _)]=>0<w2n n /\w2n n<=w2n m /\w2n m<=width|_=>False end.
Definition big_table:specs:=[(strlit "div64by32",tracked YdcD 4000(fun _ _ v _=>YbMZ v));(strlit "nlz32",Ygt 200)].
Lemma fixed_low F f n m ps body sh:YmF f ps body sh ->YaFu f=Some m ->m<=n ->@spec_ok F f(Ygt n).
Proof.
intros D P Le;refine(YyI F f ps body sh n D _);intros s r t k M E Nt W;pose proof(@YaMl F _ _ _ _ _ D P s r t k M E Nt W);lia.
Qed.
Lemma big_table_ok F:@specs_ok F big_table.
Proof. apply specs_cons;[apply YdsH|apply specs_cons;[|apply specs_nil]]. apply(fixed_low F _ 200 79 _ _ _ shift_decl);[vm_compute;reflexivity|vm_compute;discriminate]. Qed.
Lemma plus_one i:(n2w i+n2w 1:word 64)%w=n2w(i+1).
Proof. apply word_add_n2w. Qed.
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in *;lia]]end.
Ltac next_down j:=match goal with |- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in *;lia]]end.
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r /\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Theorem big_spec F:@spec_ok F(strlit "bn_divmnu") (tracked big_args big_price(fun _ _ _ _=>True)).
Proof.
apply(body_ok F big_table 40 _ _ _ _ _(big_table_ok F)big_decl eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(q & v1 & -> & S1);destruct(next_word _ _ S1)as(r & v2 & -> & S2);destruct(next_word _ _ S2)as(u & v3 & -> & S3);
destruct(next_word _ _ S3)as(m & v4 & -> & S4);destruct(next_word _ _ S4)as(v & v5 & -> & S5);destruct(next_word _ _ S5)as(n & v6 & -> & S6);
destruct(next_word _ _ S6)as(un & v7 & -> & S7);destruct(next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as(N1 & NM & Mx).
assert(Hr':forall v w' k,k<=big_price ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in *;set(mm:=w2n m)in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,big_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in *;lia.
- lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_state l(strlit "i")100 60000))end.
{ exists(n-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
intros l u1 a(i & Le & -> & Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_state l(strlit "i")100 120000))end.
{ exists(m-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear i Le a Pay;intros l u2 a(i & Le & -> & Pay);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
all:exists(i-1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_with l(strlit "j") (strlit "i")big_round((width+1)*big_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,big_round in *;lia]]. }
clear Pay a;intros l u3 a(j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+big_round<=(width+1)*big_round+130000)by(unfold big_round in *;lia).
assert(Hx':forall k,k<=a+big_round ->kx k)by(intros;apply Hx;unfold big_price,big_round in *;lia).
lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:clear G;match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(trial_state l(a+257698043000)))end.
1,3:do 2 eexists;exists true;split;[|split;[reflexivity|]];[first[assumption|reflexivity]|];cbv iota;unfold after;
first[change(w2n(n2w 4294967295:word 64))with 4294967295;lia|match goal with H:w2n ?x<2^32 |-context[w2n ?x]=>change(2^32)with 4294967296 in H;lia end].
all:intros l u4 b(qh & rh & g & Small & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0 |- trial_state _ _ _ _ _=>apply trial_down in L;pose proof(one_less x L)as Q1;
do 2 eexists;exists true;split;[|split;[reflexivity|]];rewrite Q1;[|unfold after];change(2^32)with 4294967296 in *;cbv iota in *;lia
| |- trial_state _ _ _ _ _=>do 2 eexists;exists false;split;[|split;[reflexivity|]];[assumption|unfold after;cbv iota in *;lia]end.
 
all:assert(Cost':b<=a+257698043000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+257698100000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+257698100000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+257698160000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,big_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+257698160000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,big_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "j")513 60((width+1)*big_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a(j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "i")n 100((width+1)*big_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a(i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,big_price,big_round in *;lia.
Qed.

End Size.
End QaRv.

Module QbQV.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Import Qb6 Qdn QaVP Qnj QazU Qtx Qb0r Qbve.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLs YaZ length_state.

Import QaRv.
Section Narrow.
Variable width:N.
Hypothesis small_width:width<=512.
Definition YcYD:state2:=take trial_text(YLs,[]) (Row 600 "digits_len" [top;(0,width)]).
Definition Ydoz:=22*width+7.
Hypothesis table_len:snd YcYD=[(strlit "digits_len",([top;(0,width)],(Ydoz,(0,width))))].
Lemma YjK6 F:good F YcYD.
Proof. unfold YcYD;apply take_good;[apply trial_text_ok|apply Yhai]. Qed.
Definition mod_table:specs:=[(strlit "digits_len",row_spec[top;(0,width)]Ydoz(0,width));(strlit "memcpy",Ygt copy_price);(strlit "memzero",Ygt clear_price);
(strlit "bn_divmnu",tracked(big_args width) (big_price width) (fun _ _ _ _=>True))].
Lemma mod_table_ok F:@specs_ok F mod_table.
Proof.
apply specs_cons;[|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[apply big_spec;exact small_width|apply specs_nil]]]].
- pose proof(proj2(YjK6 F))as R;rewrite table_len in R;exact(Ydab F _ _ _ _(List.Forall_inv R)).
- refine(YyI F _ _ _ _ _ copy_decl _);exact(@Yar6 F _ _ _ _ _ copy_decl(f_equal fst leaves_checked)).
- refine(YyI F _ _ _ _ _ YcLs _);exact(@Yar6 F _ _ _ _ _ YcLs(f_equal snd leaves_checked)).
Qed.
Definition mod_price:N:=(big_price width)+copy_price+clear_price+Ydoz+1000.
Definition mod_args:list rng:=[top;(0,width);top;(1,512);top;top;top;top].
Lemma next_word l(vs:list(panSem.v 64)):One::l=List.map(shape_of(a:=64))vs ->exists w r,vs=panSem.Val(Word w)::r /\l=List.map(shape_of(a:=64))r.
Proof. destruct vs as[|[[w]|fs|n fs]r];cbn;intro H;try discriminate H;injection H as H;exists w,r;split;[reflexivity|exact H]. Qed.
Lemma next_range a A x(r:list(panSem.v 64)):List.Forall2 ranged(a::A) (panSem.Val(Word x)::r) ->inside a(w2n x) /\List.Forall2 ranged A r.
Proof. intro H;inversion H as[|? ? ? ? P Q];split;[exact P|exact Q]. Qed.
Theorem bn_mod_spec F:@spec_ok F(strlit "bn_mod") (row_spec mod_args mod_price top).
Proof.
apply(body_ok F mod_table 40 _ _ _ _ _(mod_table_ok F)Ydkf eq_refl).
intros vs w kx kr Sh(A & Hx & Hr);unfold mod_args in A.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(next_word _ _ Sh)as(u & v1 & -> & S1);destruct(next_word _ _ S1)as(m & v2 & -> & S2);destruct(next_word _ _ S2)as(v & v3 & -> & S3);
destruct(next_word _ _ S3)as(n & v4 & -> & S4);destruct(next_word _ _ S4)as(r & v5 & -> & S5);destruct(next_word _ _ S5)as(q & v6 & -> & S6);
destruct(next_word _ _ S6)as(un & v7 & -> & S7);destruct(next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
(destruct(next_range _ _ _ _ A)as[_ A1];destruct(next_range _ _ _ _ A1)as[M1 A2];destruct(next_range _ _ _ _ A2)as[_ A3];destruct(next_range _ _ _ _ A3)as[N1 _];clear A A1 A2 A3).
(apply YaOM in M1;[|lia];apply YaOM in N1;[|lia]).
assert(Hr':forall v w' k,k<=mod_price ->kr v w' k)by(intros;apply Hr;[assumption|apply top_all]);clear Hr;rename Hr' into Hr.
unfold guestFn_bn_mod,mod_table;cbn[Yh body].
Ltac guards:=match goal with |- List.Forall2 ranged _ _=>constructor;[apply top_all|constructor;[apply inside_of;cbn[fst snd];lia|constructor]]end.
Ltac pay Hx Hr:=solve[apply Hx;unfold after,mod_price in *;lia|apply Hr;unfold after,mod_price in *;lia].
Ltac value:=match goal with |- shape_of ?v=One ->_=>destruct v as[[?]|?|? ?];intro;[|discriminate|discriminate]
|H:ranged(0,width) (panSem.Val(Word _)) |- _=>apply YaOM in H;[|lia]end.
(repeat first[pay Hx Hr|guards|value|progress unfold row_spec|progress lwalk]).
 
match goal with L:(if word_cmp Lower ?x n then _ else _)=n2w 0 |- big_args _ _ _=>apply YAx in L;cbn[word_cmp]in L;rewrite YqS in L;apply N.ltb_ge in L end.
unfold big_args;lia.
Qed.
Definition mod_row:row:=(strlit "bn_mod",(mod_args,(mod_price,top))).
Lemma mod_row_fine F:row_fine F mod_row.
Proof. exact(YbOV F _ _ _ _(bn_mod_spec F)). Qed.

End Narrow.
Print mod_row_fine.
Eval vm_compute in snd(YcYD 16).
End QbQV.

Module Qbbp.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Lemma YeII(y:word 64)c k:w2n y<2^32 ->k<=32 ->c=2^32-2^k ->w2n(word_and y(word_and(n2w c) (word_1comp(n2w 0))))=w2n y/2^k*2^k.
Proof.
intros B K ->.
assert(C:N.ldiff(N.ones 32)(N.ones k)=2^32-2^k).
{ rewrite N.ldiff_ones_r,N.shiftr_div_pow2,N.shiftl_mul_pow2,!N.ones_equiv.
assert(P:2^32=2^(32-k)*2^k)by(rewrite <-N.pow_add_r;f_equal;lia).
assert(0<2^k)by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(0<2^(32-k))by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(D:N.pred(2^32)/2^k=2^(32-k)-1).
{ symmetry;apply(N.div_unique _ _ _(2^k-1));[lia|]. rewrite P;nia. }
rewrite D,N.mul_sub_distr_r,<-P,N.mul_1_l;reflexivity. }
assert(0<2^k)by(apply N.neq_0_lt_0,N.pow_nonzero;discriminate).
assert(S0:w2n(n2w(2^32-2^k):word 64)=2^32-2^k)by(apply small_word;unfold wrap;change(2^32)with 4294967296;lia).
assert(S1:word_and(n2w(2^32-2^k):word 64) (word_1comp(n2w 0))=n2w(2^32-2^k)).
{ unfold word_and at 1;rewrite S0;change(w2n(word_1comp(n2w 0:word 64)))with(N.ones 64);rewrite N.land_ones,N.mod_small;[reflexivity|change(2^64)with 18446744073709551616;change(2^32)with 4294967296;lia]. }
rewrite S1;unfold word_and;rewrite S0,<-C.
assert(L:N.land(w2n y)(N.ldiff(N.ones 32)(N.ones k))=w2n y/2^k*2^k).
{ replace(N.land(w2n y)(N.ldiff(N.ones 32)(N.ones k)))with(N.ldiff(N.land(w2n y)(N.ones 32))(N.ones k)).
- rewrite N.land_ones,N.mod_small by exact B;rewrite N.ldiff_ones_r,N.shiftr_div_pow2,N.shiftl_mul_pow2;reflexivity.
- apply N.bits_inj;intro i;rewrite ?N.ldiff_spec,?N.land_spec,?N.ldiff_spec;destruct(N.testbit(w2n y)i),(N.testbit(N.ones 32)i),(N.testbit(N.ones k)i);reflexivity. }
rewrite L;apply small_word;unfold wrap;pose proof(N.Div0.mul_div_le(w2n y)(2^k));change(2^32)with 4294967296 in B;lia.
Qed.
Lemma YjDo(y:word 64)c k:(if word_cmp Equal(word_and y(word_and(n2w c) (word_1comp(n2w 0)))) (n2w 0)then n2w 1 else n2w 0:word 64)<>n2w 0 ->
c=2^32-2^k ->k<=32 ->w2n y<2^32 ->w2n y<2^k.
Proof.
intros G C K B;apply Yv4 in G;cbn[word_cmp]in G;apply bool_decide_spec in G;apply(f_equal w2n)in G.
rewrite(YeII y c k B K C)in G;change(w2n(n2w 0:word 64))with 0 in G.
assert(Z:w2n y/2^k=0)by(apply N.eq_mul_0 in G;destruct G as[G|G];[exact G|exfalso;revert G;apply N.pow_nonzero;discriminate]).
apply N.div_small_iff in Z;[exact Z|apply N.pow_nonzero;discriminate].
Qed.
Lemma YjDn(y:word 64)c k:(if word_cmp Equal(word_and y(word_and(n2w c) (word_1comp(n2w 0)))) (n2w 0)then n2w 1 else n2w 0:word 64)=n2w 0 ->
c=2^32-2^k ->k<=32 ->w2n y<2^32 ->2^k<=w2n y.
Proof.
intros G C K B;apply YAx in G;cbn[word_cmp]in G.
destruct(N.le_gt_cases(2^k)(w2n y))as[L|L];[exact L|exfalso].
match type of G with bool_decide ?P=false=>assert(Q:P);[|rewrite(proj2(bool_decide_spec P)Q)in G;discriminate G]end;apply word_eq_w2n.
rewrite(YeII y c k B K C),N.div_small by exact L;reflexivity.
Qed.
Definition lifts(n s:N):Prop:=2^31<=n*2^s /\n*2^s<2^32 /\s<=31.
Ltac pows:=repeat match goal with
|H:context[2^N.pos ?a] |- _=>let p:=eval vm_compute in(2^N.pos a)in change(2^N.pos a)with p in H
| |- context[2^N.pos ?a]=>let p:=eval vm_compute in(2^N.pos a)in change(2^N.pos a)with p end.
Ltac seen:=match goal with
|B:w2n ?y<2^32,G:(if word_cmp Equal(word_and ?y(word_and(n2w ?c)_))_ then _ else _)<>_ |- _=>
let k:=eval vm_compute in(N.log2(2^32-c))in let L:=fresh"L"in pose proof(YjDo y c k G ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)B)as L;clear G;
try match goal with H:context[word_lsl y ?s] |- _=>let E:=fresh"E"in let B1:=fresh"B"in pose proof(YcBq y s B ltac:(vm_compute;discriminate))as E;
assert(B1:w2n(word_lsl y s)<2^32)by(rewrite E;clear -L;pows;lia)end
|B:w2n ?y<2^32,G:(if word_cmp Equal(word_and ?y(word_and(n2w ?c)_))_ then _ else _)=_ |- _=>
let k:=eval vm_compute in(N.log2(2^32-c))in let L:=fresh"L"in pose proof(YjDn y c k G ltac:(vm_compute;reflexivity)ltac:(vm_compute;discriminate)B)as L;clear G end.


Theorem lift_spec F t(P:0<w2n t) (U:w2n t<2^32):
@spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord t])200(fun _ w v w'=>w'=w /\exists s,v=ValWord(n2w s) /\lifts(w2n t)s)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in *;lia]|progress intros|progress values|
match goal with |- match wordLang.word_sh ast.Lsl ?a(w2n(n2w ?k))with _=>_ end=>change(wordLang.word_sh ast.Lsl a(w2n(n2w k:word 64)))with(Some(word_lsl a k));cbv iota end|
open_step|match goal with |- _ /\ _=>split end].
all:match goal with |- ?K(panSem.Val(Word ?x))_ _=>let s:=eval vm_compute in(w2n x)in
apply Hr;[unfold after in *;lia|split;[reflexivity|exists s;split;[vm_compute;reflexivity|]]]end.
all:clear Hx Hr;repeat seen;unfold lifts;pows;repeat match goal with H:w2n(word_lsl _ _)=_ |- _=>rewrite H in * end;split;[|split];lia.
Qed.
End Qbbp.

Module QbsZ.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m /\w=w0 /\
l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->YiT w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YeEU eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite <-(n2w_w2n n)in *;rewrite small_word in * by apply Ymv;set(m:=w2n n)in *;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(YfE(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i & Le & -> & -> & Zero & Pay);reduce;split;[apply Hx;unfold after in *;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YbqP by(unfold wrap;lia).
walk;try(apply Hx;unfold after in *;lia).
+ apply Hr;[unfold after in *;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply Yv4 in H1;cbn[word_cmp]in H1;exact(YdH3 _ H1)]]]]].
+ exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in *;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_ |- _=>apply YAx in H1;exact(Yd6G _ H1)end.
- assert(i=0)as -> by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAx in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in *;lia).
apply Hr;[unfold after in *;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End QbsZ.

Module Qcek.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Definition large(x:word 64):Prop:=2^31<=w2n x /\w2n x<=2^32.
Lemma Ygih(t b:word 64)s:w2n t<2^32 ->lifts(w2n t)s ->large(masked(word_or(word_lsl t s) (word_or b(n2w 0)))).
Proof.
intros U(A & B & C);unfold large,masked;rewrite YbJP.
pose proof(YcBq t s U ltac:(lia))as E.
pose proof(N.mod_lt(w2n(word_or(word_lsl t s)(word_or b(n2w 0))))(2^32)ltac:(discriminate))as Up.
split;[|lia].
set(o:=word_or b(n2w 0));unfold word_or;rewrite E;clearbody o.
assert(V:w2n(n2w(N.lor(w2n t*2^s)(w2n o)):word 64)=N.lor(w2n t*2^s)(w2n o)).
{ apply small_word;unfold wrap;pose proof(Ymv o)as O;unfold wrap in O.
change 18446744073709551616 with(2^64)in *;apply Ya6N;[reflexivity|change(2^64)with 18446744073709551616;change(2^32)with 4294967296 in B;lia|exact O]. }
rewrite V;destruct(N.le_gt_cases(2^31)(N.lor(w2n t*2^s)(w2n o)mod 2^32))as[L|L];[exact L|exfalso].
assert(T:N.testbit(w2n t*2^s)31=true).
{ assert(Q:w2n t*2^s/2^31=1)by(symmetry;apply(N.div_unique _ _ _(w2n t*2^s-2^31));change(2^31)with 2147483648 in *;change(2^32)with 4294967296 in *;lia).
rewrite N.testbit_eqb,Q;reflexivity. }
assert(T2:N.testbit(N.lor(w2n t*2^s)(w2n o)mod 2^32)31=true)by(rewrite N.mod_pow2_bits_low by reflexivity;rewrite N.lor_spec,T;reflexivity).
rewrite N.testbit_eqb,N.div_small in T2 by exact L;discriminate T2.
Qed.
 
Lemma Yd6C p:p=cell p 0.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Definition quick_round:N:=22000.
Definition quick_long:N:=17*quick_round+20000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n)]=>
(0<w2n n /\w2n n<=w2n m /\w2n m<=16) /\exists base,wg w(strlit "u256_ws")=Some(ValWord base) /\v=area base 560 /\YiT w v(w2n n-1)=t|_=>False end.
Definition quick_table t:specs:=[(strlit "div64by32",tracked YdcD 4000(fun _ _ v _=>YbMZ v));
(strlit "nlz32",tracked(fun vs _=>vs=[ValWord t])200(fun _ w v w'=>w'=w /\exists s,v=ValWord(n2w s) /\lifts(w2n t)s))].
Lemma YgJx F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(quick_table t).
Proof. intros P U;apply specs_cons;[apply YdsH|apply specs_cons;[exact(lift_spec F t P U)|apply specs_nil]]. Qed.
 
Definition shifting(E:env)c top base t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=n-1 /\l=upd(strlit "i") (ValWord(n2w i))E /\a+c*i<=top /\wg w=g /\YiT w(area base 560) (n-1)=t /\(i<n-1 ->large(YiT w(area base 144) (n-1))).
Definition shifted(E:env)c top m base n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd(strlit "i") (ValWord(n2w i))E /\a+c*i<=top /\large(YiT w(area base 144) (n-1)).
Definition Ycw4(E:env)top(l:env) (_:world) (a:N):Prop:=exists q r(g:bool)c,c<=2 /\c*2^31<=w2n r /\
l=upd(strlit "again") (ValWord(n2w(if g then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\a+60*((2-c)+(if g then 1 else 0))<=top.
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in *;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in *;lia|reduce;split;intro G].
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in *;lia]]end.
Ltac next_down j:=match goal with |- down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]end.
Lemma Yfo2(r x:word 64)c:large x ->c<=2 ->c*2^31<=w2n r ->
(if word_cmp Lower r(n2w 4294967296)then n2w 1 else n2w 0:word 64)<>n2w 0 ->c<=1 /\(c+1)*2^31<=w2n(r+x)%w.
Proof.
intros(A & B)C D G;apply Yv4 in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_lt in G.
change(w2n(n2w 4294967296:word 64))with 4294967296 in G.
rewrite sum_value by(unfold wrap;change(2^32)with 4294967296 in *;lia);change(2^31)with 2147483648 in *;change(2^32)with 4294967296 in *;lia.
Qed.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(YgJx F t Tp Tl)YcrO eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
destruct vs as[|[[q]|?|? ?] [|[[r]|?|? ?] [|[[u]|?|? ?] [|[[m]|?|? ?] [|[[v]|?|? ?] [|[[n]|?|? ?] [|? ?]]]]]]];try discriminate Sh;clear Sh;destruct Few as((N1 & NM & Mx) & base & Glob & -> & Top).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in *;set(mm:=w2n m)in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_with l(strlit "j") (strlit "k")4100 80000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
- lwalk;fin Hx.
{ change([ValWord(YiT w(area base 560) (n-1))]=[ValWord t]);rewrite Top;reflexivity. }
rewrite Glob in H,H0;injection H as <-;injection H0 as <-.
match goal with Y:_=w /\exists s,_ |- _=>destruct Y as(->&s&Eq&Lf);injection Eq as -> end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(shifting l 100 3000 base t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i & Le & -> & Pay & Gu & Tu & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z |- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YaWE in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|split]]]].
- match goal with |- YiT(stored _ _ ?c)_ _=t=>change(YiT(stored u1(cell(area base 144)i)c)(area base 560)(n-1)=t)end;rewrite Y9m by(apply Yamn;lia);exact Tu.
- intros _;match goal with |- large(YiT(stored _ _ ?c)_ _)=>change(large(YiT(stored u1(cell(area base 144)i)c)(area base 144)(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+ unfold cell;rewrite Ybqt,N.eqb_refl by lia;change(YgV u1(area base 560+n2w(n-1)*n2w 8)%w)with(YiT u1(area base 560)(n-1));rewrite Tu;exact(Ygih t _ s Tl Lf).
+ rewrite Y9m by(apply Yamn;lia);apply Big;lia. }
apply YbhA in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(shifted l 100 6000 m base n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(YiT(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell(area base 144)0)by apply Yd6C;assert(EY:Y=cell(area base 0)m)by reflexivity;rewrite EX,EY end.
rewrite !Y9m by(apply Yamn;lia);exact Big. }
clear Le a Pay Big;intros l u2 a(i & Le & -> & Pay & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(YiT(stored _ _ ?c)_ _)=>change(large(YiT(stored u2(cell(area base 0)i)c)(area base 144)(n-1)))end.
rewrite Y9m by(apply Yamn;lia);exact Big. }
apply YbhA in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with |-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with |- large(YgV(stored _ ?X ?c)_)=>assert(EX:X=cell(area base 0)0)by apply Yd6C;rewrite EX;change(large(YiT(stored u2(cell(area base 0)0)c)(area base 144)(n-1)))end.
rewrite Y9m by(apply Yamn;lia);exact Big. }
rewrite(span_word m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(down_with l(strlit "j") (strlit "i")quick_round(17*quick_round+8000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]. }
clear Pay a;intros l u3 a(j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=17*quick_round+8000)by(unfold quick_round in *;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in *;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:clear G;match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(Ycw4 l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh & rh & g & tc & Tc & Low & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0 |- Ycw4 _ _ _ _ _=>
destruct(Yfo2 r vtop tc Bv Tc Low L)as(T1&T2);
do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in *;lia]]]
| |- Ycw4 _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in *;lia]]]end.
 
all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+9000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+9000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+12000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+12000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite(span_word m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "j")17 60(17*quick_round+10000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a(j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "i")n 100(17*quick_round+14000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a(i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
Qed.
End Qcek.

Module Qbmw.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qcek.





Lemma YdJ2 w p i c:YiT(stored w(cell p i)c)p i=c.
Proof. unfold cell,YiT,YgV,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma Yc0b p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n /\w2n n<=w2n m /\w2n m<=512) /\YiT w v(w2n n-1)=t /\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
 
Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=n-1 /\l=upd(strlit "i") (ValWord(n2w i))E /\a+c*i<=top /\wg w=g /\YiT w v(n-1)=t /\(i<n-1 ->large(YiT w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=
exists i,i<=m /\l=upd(strlit "i") (ValWord(n2w i))E /\a+c*i<=top /\large(YiT w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in *;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in *;lia|reduce;split;intro G].
Ltac next_up i:=match goal with |- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in *;lia]]end.
Ltac next_down j:=match goal with |- QaRv.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(YgJx F t Tp Tl)QaRv.big_decl eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QaRv.next_word _ _ Sh)as(q & v1 & -> & S1);destruct(QaRv.next_word _ _ S1)as(r & v2 & -> & S2);destruct(QaRv.next_word _ _ S2)as(u & v3 & -> & S3);
destruct(QaRv.next_word _ _ S3)as(m & v4 & -> & S4);destruct(QaRv.next_word _ _ S4)as(v & v5 & -> & S5);destruct(QaRv.next_word _ _ S5)as(n & v6 & -> & S6);
destruct(QaRv.next_word _ _ S6)as(un & v7 & -> & S7);destruct(QaRv.next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1 & NM & Mx) & Top & ApartV & ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite <-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in *;set(mm:=w2n m)in *;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yh body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(QaRv.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j & k' & Le & -> & Pay);enter Hx.
+ apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in *;lia]].
+ lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
- lwalk;fin Hx.
{ change([ValWord(YiT w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w /\exists s,_ |- _=>destruct Y as(->&s&Eq&Lf);injection Eq as -> end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i & Le & -> & Pay & Gu & Tu & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z |- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YaWE in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|split;[exact Gu|split]]]].
- match goal with |- YiT(stored _ _ ?c)_ _=t=>change(YiT(stored u1(cell vn i)c)v(n-1)=t)end;rewrite Y9m by(apply ApartV;lia);exact Tu.
- intros _;match goal with |- large(YiT(stored _ _ ?c)_ _)=>change(large(YiT(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+ rewrite YdJ2;change(YgV u1(v+n2w(n-1)*n2w 8)%w)with(YiT u1 v(n-1));rewrite Tu;exact(Ygih t _ s Tl Lf).
+ rewrite Y9m by(apply Yc0b;lia);apply Big;lia. }
apply YbhA in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(YiT(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply Yd6C;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite Y9m by(apply ApartU;lia). rewrite Y9m by(apply Yc0b;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i & Le & -> & Pay & Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in *;lia|]]].
match goal with |- large(YiT(stored _ _ ?c)_ _)=>change(large(YiT(stored u2(cell un i)c)vn(n-1)))end.
rewrite Y9m by(apply ApartU;lia);exact Big. }
apply YbhA in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with |-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with |- large(YgV(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply Yd6C;rewrite EX at 1;change(large(YiT(stored u2(cell un 0)c)vn(n-1)))end.
rewrite Y9m by(apply ApartU;lia);exact Big. }
rewrite((QaRv.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(QaRv.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in *;lia]]. }
clear Pay a;intros l u3 a(j & z & Lej & -> & Pay);enter Hx.
+   apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in *;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in *;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:clear G;match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(Ycw4 l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh & rh & g & tc & Tc & Low & -> & Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try match goal with
| L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0 |- Ycw4 _ _ _ _ _=>
destruct(Yfo2 r vtop tc Bv Tc Low L)as(T1&T2);
do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in *;lia]]]
| |- Ycw4 _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in *;lia]]]end.
 
all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1 & k1 & Le1 & -> & Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:try(next_down j).
all:match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2 & k2 & Le2 & -> & Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in *;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in *;lia].
all:next_down j.
+ clear G;lwalk;fin Hx.
rewrite((QaRv.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u4 a(j2 & Lj & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx.
match goal with |- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(YfE(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]. }
clear Pay a;intros l u5 a(i2 & Li & -> & Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in *;lia.
Qed.
End Qbmw.

Module QbBB.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Definition short(vs:list(panSem.v 64)) (_:world):Prop:=Yaws vs<=4096.
Definition YaiQ:=tracked short 51000(fun _ _ _ _=>True).
Lemma YaID F f b r P:r<=96 -> b<=38 ->
@spec_ok F f(guarded fits(fun vs=>scan_steps b r(Yaws vs))P) ->
@spec_ok F f YaiQ.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A & X & Y).
unfold short in A.
assert(C:scan_steps b r(Yaws vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(Yaws vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(Yaws vs/8+Yaws vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YaiQ);(strlit "memzero",YaiQ);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YiI5 F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YaID F _ 38 96 _(N.le_refl _) (N.le_refl _) (YaW3 F)).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
Qed.
End QbBB.

Module QbL9.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Definition YcYj(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with
[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n /\ w2n n<=512 /\ w2n m<=512) /\YiT w v(w2n n-1)=t /\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition Ya4d:=quick_long+130000.
Theorem YlU0 F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YcYj vs w t)Ya4d(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YiI5 F t Tp Tl)Qbve.Ydkf eq_refl).
intros vs w kx kr Sh(Few & Hx & Hr).

(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QaRv.next_word _ _ Sh)as(u & v1 & -> & S1);destruct(QaRv.next_word _ _ S1)as(m & v2 & -> & S2);destruct(QaRv.next_word _ _ S2)as(v & v3 & -> & S3);
destruct(QaRv.next_word _ _ S3)as(n & v4 & -> & S4);destruct(QaRv.next_word _ _ S4)as(r & v5 & -> & S5);destruct(QaRv.next_word _ _ S5)as(q & v6 & -> & S6);
destruct(QaRv.next_word _ _ S6)as(un & v7 & -> & S7);destruct(QaRv.next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1 & NM & Mx) & Top & ApartV & ApartU).

unfold guestFn_bn_mod,fast_table,YaiQ;cbn[Yh body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,Ya4d in *;lia|apply Hr;[unfold after,Ya4d in *;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply Yv4 in H1;cbn[word_cmp]in H1;rewrite YqS in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite <-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply Yv4 in H1;cbn[word_cmp]in H1;rewrite YqS in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite <-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply YAx in H1;cbn[word_cmp]in H1;rewrite YqS in H1;apply N.ltb_ge in H1.
destruct H0 as(-> & j & E & Le & _);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QbL9.

Module QbMa.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.


Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with
[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>
QaJO.Ykl a H q(8*w2n m) /\ QaJO.Ykl a H r(8*w2n n) /\
QaJO.Ykl a H un(8*w2n m+8) /\ QaJO.Ykl a H vn(8*w2n n)
|_=>False end.
Theorem Ykjo F t a H:0<w2n t ->w2n t<2^32 -> H<dimword 64 ->
@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t /\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few & Space)& Hx & Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx
(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QaRv.big_decl as B;unfold YmF in B;rewrite B in D;injection D as <- <- <-.

(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QaRv.next_word _ _ Sh)as(q & v1 & -> & S1);destruct(QaRv.next_word _ _ S1)as(r & v2 & -> & S2);destruct(QaRv.next_word _ _ S2)as(src & v3 & -> & S3);
destruct(QaRv.next_word _ _ S3)as(m & v4 & -> & S4);destruct(QaRv.next_word _ _ S4)as(divisor & v5 & -> & S5);destruct(QaRv.next_word _ _ S5)as(n & v6 & -> & S6);
destruct(QaRv.next_word _ _ S6)as(un & v7 & -> & S7);destruct(QaRv.next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.

destruct Few as((N1 & NM & Mx)&_);destruct Space as(Q&R&U&V).
rewrite <-(proj1 W'),<-(proj1 W).
refine(QcYc.YfRw s u a _ H(proj1 M)Hd _ E).
refine(QcYd.YfRz a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as <-;assumption.
Qed.
End QbMa.

Module QbMb.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.



Definition YbKJ a H:=tracked(fun vs w=>short vs w /\ match vs with panSem.Val(Word p)::_=>QaJO.Ykl a H p(Yaws vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YeIT F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YbKJ a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short & Space)& Hx & Hr)res u k E Nt K.
pose proof(YaID F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YaW3 F)ps p sh D s w vs kx
(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbw.YbD0 _ _ _ _ D)as Ch.
pose proof Qbve.copy_decl as B;unfold YmF in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QaJO.Ykl a H dst(w2n len))in Space;unfold QaJO.Ykl in Space.
rewrite <-(proj1 W'),<-(proj1 W).
refine(Qbw.YgH _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q4s.Yb3B s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YjEP F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YbKJ a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short & Space)& Hx & Hr)res u k E Nt K.
pose proof(YaID F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YaIw F)ps p sh D s w vs kx
(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' & W' & C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbw.YbD0 _ _ _ _ D)as Ch.
pose proof Qbve.YcLs as B;unfold YmF in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QaJO.Ykl a H dst(w2n len))in Space;unfold QaJO.Ykl in Space.
rewrite <-(proj1 W'),<-(proj1 W).
refine(Qbw.YgH _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(QapV.Ya6l s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End QbMb.

Module QbQW.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Definition YeDs t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YbKJ a H);(strlit "memzero",YbKJ a H);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t /\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YjmK F t a H:0<w2n t ->w2n t<2^32 -> H<dimword 64 ->@specs_ok F(YeDs t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YeIT F a H Hd)|apply specs_cons;[exact(YjEP F a H Hd)|apply specs_cons;[exact(Ykjo F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YcYk a H(vs:list(panSem.v 64)):=match vs with
[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YjmH F t a cap:0<w2n t ->w2n t<2^32 -> cap<dimword 64 ->@spec_ok F(strlit "bn_mod")
(tracked(fun vs w=>YcYj vs w t /\ YcYk a cap vs)Ya4d(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YeDs t a cap)40 _ _ _ _ _(YjmK F t a cap Tp Tl Hd)Qbve.Ydkf eq_refl).
intros vs w kx kr Sh((Few & Space)& Hx & Hr).


(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QaRv.next_word _ _ Sh)as(u & v1 & -> & S1);destruct(QaRv.next_word _ _ S1)as(m & v2 & -> & S2);destruct(QaRv.next_word _ _ S2)as(v & v3 & -> & S3);
destruct(QaRv.next_word _ _ S3)as(n & v4 & -> & S4);destruct(QaRv.next_word _ _ S4)as(r & v5 & -> & S5);destruct(QaRv.next_word _ _ S5)as(q & v6 & -> & S6);
destruct(QaRv.next_word _ _ S6)as(un & v7 & -> & S7);destruct(QaRv.next_word _ _ S7)as(vn & v8 & -> & S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1 & NM & Mx) & Top & ApartV & ApartU).


destruct Space as(Q & R & U & V).
unfold guestFn_bn_mod,YeDs,YbKJ;cbn[Yh body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,Ya4d in *;lia|apply Hr;[unfold after,Ya4d in *;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> & j & E & Le & _);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply Yv4 in H1;cbn[word_cmp]in H1;rewrite YqS in H1;apply N.ltb_lt in H1;
rewrite small_word in H1 by(unfold wrap;lia);
assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);
assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by
(rewrite <-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in *;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QaJO.Ykl a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QaJO.Ykl in *;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QaJO.Ykl a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QaJO.Ykl in *;rewrite sum_value;unfold wrap in *;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply YAx in H1;cbn[word_cmp]in H1;rewrite YqS in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QaJO.Ykl in *;intuition lia.
Qed.
End QbQW.

Module Qbyd.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Local Transparent Yi guestAst.
Lemma YjKv:YmF(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yh guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256 /\w2n nb<=256 /\
(forall i,i<w2n na+w2n nb ->cell dst i<>x)
|_=>False end.
Definition YgwB x w E n step cap(l:env) (u:world)k:Prop:=
up_state E(strlit "i")n step cap l u k /\wm u x=wm w x.
Definition YjeP x w E n step cap(l:env) (u:world)k:Prop:=
up_with E(strlit "j") (strlit "carry")n step cap l u k /\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma Ydbq x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YcYs:N:=5300000.
Theorem YjKy F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YcYs(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YjKv eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A & B & Away).
rewrite <-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in *;set(n:=w2n nb)in *;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yh body];unfold YcYs in *.
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YgwB x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i & Le & -> & Pay) & Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+ exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
+ rewrite Ydbq;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YgwB x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in *;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i & Le & -> & Pay)&Same);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(YjeP x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j & cr & Lj & -> & P)&S);rename G into Less;iterate X.
* apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
-- rewrite Ydbq;[exact S|unfold cell in *;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite <-N.mul_add_distr_r;rewrite <-word_mul_n2w;apply Away;lia].
* lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
-- rewrite Ydbq;[exact S|unfold cell in *;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite <-N.mul_add_distr_r;rewrite <-word_mul_n2w;apply Away;lia].
+ lwalk;spend X;apply R;[unfold after in *;lia|exact Same].
Qed.
End Qbyd.

Module QbVt.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.

Definition YdHb:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YcYs(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YdG1 cap:spec:=fun vs w kx kr=>exists t a,0<w2n t /\ w2n t<2^32 /\
tracked(fun vs w=>YcYj vs w t /\ YcYk a cap vs)Ya4d(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YbCV H:specs:=[(strlit "bn_mul",YdHb);(strlit "bn_mod",YdG1 H)].
Lemma YdjI F H:H<dimword 64 ->@specs_ok F(YbCV H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YjKy F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YjmH F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with
|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b)
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yh guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YcIZ i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YhKn bound(l:env) (w:world)k:Prop:=exists i,i<=8192 /\l=YcIZ i /\YgV w x=t /\k+186000000*i<=bound.
Lemma YhKw w j k d tail(kx:N->Prop)kb kn kr:
0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->
YcYj args w t ->YcYk x cap args ->j<=8192 ->
(forall a,a<=k+186000000*j+100 ->kx a) ->
(forall u a,YgV u x=t ->a<=k+186000000*j+100 ->kn(YcIZ 0)u a) ->
goes(List.app(YbCV cap)tail) (Datatypes.S d)bit_loop(YcIZ j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes & Top & A & B).
change(YgV w x=t)in Top.
unfold bit_loop;cbn[Yh guestFn_modexp body loops_of List.app List.hd YbCV].
apply(YfE(YhKn(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i & Li & -> & U & Pay).
unfold YcIZ;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite Qa0C.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with
| |- YdHb _ _ _ _=>exists x
| |- YdG1 _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]
end];try solve[apply X;unfold after,Ya4d,quick_long,quick_round,YcYs in *;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold YgV;repeat match goal with H:wm ?a x=wm ?b x |- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with |- YiT ?u _ _=_=>change(YgV u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,Ya4d,quick_long,quick_round,YcYs in *;lia]]].
- rewrite Qa0C.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End QbVt.

Module QbQX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qae QAL.
Local Transparent Yi guestAst.
Lemma reserve_decl:YmF(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YiSp(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,
v=ValWord p /\heap_at w p /\heap_at u q /\w2n p+w2n n<=w2n q /\wm u=wm w
|_=>False end.
Definition Yf1N:=tracked(fun _ w=>exists p,heap_at w p)100 YiSp.
Lemma YiSw F:@spec_ok F(strlit "alloc")Yf1N.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr & Ptr & Bound)& Hx & Hr)r t k E Nt K.
pose proof(Y2G F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_ & _ & Le).
pose proof reserve_decl as B;unfold YmF in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdK s t n _(proj1 M)N0 E)as(p & P & G & Hi & V & Mem & Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|apply Hr;[exact Le|]].
exists p,(Yaa p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yi guestAst.
Lemma mark_decl:YmF(strlit "heap_mark") [] (Yh guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YjDT:YmF(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yh guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition mark_result :=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Ycsh F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_ & X & R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yh body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with
[panSem.Val(Word a);panSem.Val(Word b)]=>u=w /\exists z,v=ValWord z /\w2n z=N.max(w2n a)(w2n b)
|_=>False end.
Definition YdFU:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YdFU.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YjDT eq_refl).
intros vs w kx kr Sh(_ & X & R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yh body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_ |- _=>apply Yv4 in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_lt in H;lia
|H:(if word_cmp Lower _ _ then _ else _)=_ |- _=>apply YAx in H;cbn[word_cmp]in H;rewrite YqS in H;apply N.ltb_ge in H;lia end.
Qed.
End QbQX.

Module QbVu.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Qu8 Qyy.


Import QbEL Qyy Qas3 QaP Qdn Qb6 QqD.
Import Qnj.

Open Scope N_scope.
Import Qdn QaVP QazU Qtx.
Local Opaque evaluate source_work.

 
Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YLs,[]).

Import Qbe QSm.
Local Transparent Yi guestAst.
Lemma Ybjb:arithmetic_read_only(arithmetic_reader 2) (Yh guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykuf:YmF(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yh guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition Yedc:rng:=(18446744073709551615,8191).
Lemma YhKv:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,Yedc)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,Yedc).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Yar6 F)|constructor]. }
destruct G as(_&Rows);rewrite YhKv in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged Yedc v /\u=w).
Lemma YfVU F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le & Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof Ykuf as T;unfold YmF in T;rewrite T in D;injection D as <- <- <-.
pose proof(Ydf _(@YbP F 2)_ Ybjb s u _(proj1 M)E)as P.
unfold Qag.Yx in P;injection P as U G;unfold YLW;rewrite U,G;exact W.
Qed.
End QbVu.

Module Qcn9.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qbmw Qbyd.
Lemma shr2 a(z:word 64):
wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as <-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):
w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite <-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):
w2n a<2^32 ->
wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->
w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YaWE in S;[subst y|lia].
pose proof(Qas3.Yche b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite YcBq by(unfold radix32;change(2^32)with 4294967296 in *;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Ya6N;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Ya6N;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition Ya9O w d n:=forall j,j<n ->w2n(YiT w d j)<2^32.
Lemma Yg8F w d n i y:i<n ->n<=256 ->Ya9O w d n ->w2n y<2^32 ->
Ya9O(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YdJ2;exact Y|].
rewrite Y9m by(apply Yc0b;lia);apply S;exact J.
Qed.
End Qcn9.

Module QbVv.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qbmw Qbyd.

Import Qcn9.
Local Transparent Yi guestAst.
Lemma from_decl:YmF(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
Ya9O u d m /\same_away d m w u /\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=
exists i,i<=cnt /\l=upd(strlit "i") (ValWord(n2w i))E /\k+c*(cnt-i)<=cap /\
Ya9O u d(if first then i else n) /\same_away d n w u /\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite Ydbq by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->Ya9O w d i ->Ya9O(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YdJ2;reflexivity|].
rewrite Y9m by(apply Yc0b;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite <-(n2w_w2n nb);set(n:=w2n nb)in *;clearbody n;clear nb.
set(m:=(n+3)/4)in *;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i & Le & -> & Pay & Small & Same & Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAx in G;cbn[word_cmp]in G;rewrite YqS,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|auto]]]. }
clear k Pay;intros l u1 k(i & Li & -> & Pay & Ready & Out & Wg);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply Yg8F;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+ lwalk;spend X;apply R;[unfold after in *;lia|auto].
Qed.
End QbVv.

Module QczI.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.
Local Transparent Yi guestAst.
Lemma Yly0:YmF(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yh guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YfTs F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil Yly0 eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite <-(n2w_w2n nb);set(n:=w2n nb)in *;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- lwalk;spend X;apply R;[unfold after in *;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YbKJ a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YdFU);
(strlit "alloc",Yf1N);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YaiQ);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygt 100)].
Definition mod_specs:=List.app(YbCV 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YbCV List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YdjI F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YdHb eq_refl). }
{ exact(YdjI F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YdG1 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Ycsh.
- apply max_ok.
- apply YiSw.
- apply from_spec.
- apply QbsZ.count_spec.
- apply YfVU.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YeIT F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply YfTs.
- apply Yas7.
- apply specs_nil.
Qed.
End QczI.

Module Qdeg.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import QczI.

Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma Ydld p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=
0<w2n n /\ w2n n<=w2n nmd /\ w2n nmd<=256 /\w2n nbd<=256 /\
w2n big=N.max(w2n nbd) (2*w2n n) /\
w2n md+8*w2n nmd+8<=w2n bd /\ w2n bd+8*w2n big+8<=w2n base /\
w2n base+8*w2n n<=w2n r /\ w2n r+8*w2n n<=w2n prod /\
w2n prod+16*w2n n<=w2n q /\ w2n q+8*w2n big+8<=w2n un /\
w2n un+8*w2n big+16<=w2n vn /\ w2n vn+8*w2n n<=2952790016.

Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1 & N2 & N3 & N4 & N5 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8).
Lemma Yhoy: w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YkhR i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply Ydld;lia. Qed.
Lemma YhHs i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply Ydld;lia. Qed.
Lemma YkoV:QaJO.Ykl(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof Yhoy;layout;unfold QaJO.Ykl;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YgPY p m dst w t:w2n m<=w2n big ->YgV w(cell md(w2n n-1))=t ->
YcYj(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply Ydld;lia.
- intros i I;intro E;symmetry in E;refine(Ydld un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YgPZ p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->
YcYk(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof Yhoy;layout;intros;cbn[YcYk reduce_args rooms];unfold QaJO.Ykl;repeat split;try right;lia.
Qed.
End Layout.
End Qdeg.

Module Qdeh.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import QczI.

Import Qdeg Qcn9.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.


Lemma YeFr b(v:word 64):w2n b<=1024 ->
wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->
w2n v=(w2n b+3)/4 /\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YdcJ(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite <-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YccL(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite <-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma Ykam(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YccL,?small_word;unfold wrap;try lia;rewrite ?YccL,?small_word by(unfold wrap;lia);lia. Qed.
Lemma Yh1J d n w m:Ya9O w d m ->0<n ->n<=m ->YiT w d(n-1)<>n2w 0 ->
0<w2n(YiT w d(n-1)) /\w2n(YiT w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(YiT w d(n-1)))0)as[E|];[exfalso;apply C;rewrite <-E,n2w_w2n;reflexivity|lia].
Qed.
End Qdeh.

Module Qdei.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qbmw Qbyd.

Import Qcn9 Qcek.
Local Transparent Yi guestAst.
Lemma from_decl:YmF(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yh guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with
[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
Ya9O u d m /\same_away d m w u /\wg u=wg w /\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=
exists i,i<=cnt /\l=upd(strlit "i") (ValWord(n2w i))E /\k+c*(cnt-i)<=cap /\
Ya9O u d(if first then i else n) /\same_away d n w u /\wg u=wg w /\ (0<(if first then i else n) -> ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite Ydbq by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->Ya9O w d i ->Ya9O(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YdJ2;reflexivity|].
rewrite Y9m by(apply Yc0b;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite <-(n2w_w2n nb);set(n:=w2n nb)in *;clearbody n;clear nb.
set(m:=(n+3)/4)in *;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z |- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i & Le & -> & Pay & Small & Same & Globals & First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAx in G;cbn[word_cmp]in G;rewrite YqS,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in *;lia|auto]]]. }
clear k Pay;intros l u1 k(i & Li & -> & Pay & Ready & Out & Wg & Ok);iterate X.
+ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in *;lia|]]].
split;[apply Yg8F;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+ lwalk;spend X;apply R;[unfold after in *;lia|auto].
Qed.
End Qdei.

Module Qdej.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qae QAL.
Local Transparent Yi guestAst.
Lemma reserve_decl:YmF(strlit "alloc") [(strlit "n",One)] (Yh guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.

Import QbQX Qdeh.
Lemma YjPY p b:ordinaryDomain p ->w2n b<=4096 ->
w2n p+w2n b<=w2n(Yaa p b).
Proof.
intros O B;destruct(Ya2V p O)as[_ A];unfold YcQ in A.
unfold Yaa;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition Yf07(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,
v=ValWord p /\cursor w=w2n p /\cursor u<=2952790016 /\wm u=wm w /\
(cursor w<=2952790016 \/ ordinaryDomain p /\ w2n n<=4096 ->w2n p+w2n n<=cursor u)
|_=>False end.
Definition Yevb:=tracked(fun _ _=>True)100 Yf07.
Lemma YiRI F:@spec_ok F(strlit "alloc")Yevb.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_ & Hx & Hr)r t k E Nt K.
pose proof(Y2G F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_ & _ & Le).
pose proof reserve_decl as B;unfold YmF in B;rewrite B in D;injection D as <- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdK s t n _(proj1 M)N0 E)as(p & P & G & Hi & V & Mem & Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YjPY p n O Bn)].
Qed.
Lemma YbHc p u v bytes:Yf07[ValWord bytes]u(ValWord p)v ->
cursor u=w2n p /\ (cursor u<=2952790016 \/ ordinaryDomain p /\ w2n bytes<=4096 -> w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016 /\wm v=wm u.
Proof. intros(q & E & U & C & M & B);injection E as <-;auto. Qed.
End Qdej.

Module QdTv.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.
Import QczI Qdei Qdej.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YbKJ a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YdFU);
(strlit "alloc",Yevb);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YaiQ);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygt 100)].
Definition mod_specs:=List.app(YbCV 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YbCV List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YdjI F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YdHb eq_refl). }
{ exact(YdjI F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YdG1 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Ycsh.
- apply max_ok.
- apply YiRI.
- apply from_spec.
- apply QbsZ.count_spec.
- apply YfVU.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YeIT F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply YfTs.
- apply Yas7.
- apply specs_nil.
Qed.
End QdTv.

Module QdTw.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import QczI Qdeg Qdeh.
Import QdTv Qdei Qdej.
Local Transparent Yi guestAst.
Lemma mod_decl:YmF(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yh guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition YgEK(vs:list(panSem.v 64)) (_:world):Prop:=match vs with
[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>
w2n blen<=1024 /\ w2n elen<=1024 /\w2n mlen<=1024|_=>False end.
Definition YdMJ:N:=1530000000000.
Theorem Ykcn F:@spec_ok F(strlit "modexp") (tracked YgEK YdMJ(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QaRv.next_word _ _ Sh)as(bp & vs1 & -> & Sh1).
destruct(QaRv.next_word _ _ Sh1)as(blen & vs2 & -> & Sh2).
destruct(QaRv.next_word _ _ Sh2)as(ep & vs3 & -> & Sh3).
destruct(QaRv.next_word _ _ Sh3)as(elen & vs4 & -> & Sh4).
destruct(QaRv.next_word _ _ Sh4)as(mp & vs5 & -> & Sh5).
destruct(QaRv.next_word _ _ Sh5)as(mlen & vs6 & -> & Sh6).
destruct(QaRv.next_word _ _ Sh6)as(out & vs7 & -> & Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl & El & Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YdFU,Yevb,YaiQ,exponent,YdMJ in *;cbn[Yh body List.app YbCV].
Ltac pay X R:=solve[apply X;unfold after in *;lia|apply R;[unfold after in *;lia|exact I]].
lwalk;try(pay X R).


- exact Ml.
- change(w2n w1<=512);pose proof(YeFr _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YeFr _ _ Ml Sh)as(Me & Mlim);destruct(YeFr _ _ Bl Sh0)as(Be & Blim).
destruct H9 as(E9 & maxw & Eq9 & Max);injection Eq9 as <-;subst w'3.
destruct H6 as(E6 & j & Eq6 & J & _ & Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YdcJ in Max by lia.
destruct H4 as(Sm & _ & G & Ordinary);rewrite <-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_ & Frame & _);rewrite <-Be in Frame.
apply YbHc in H2;destruct H2 as(P2 & L2 & B2 & W2).
apply YbHc in H11;destruct H11 as(P11 & L11 & B11 & W11).
apply YbHc in H13;destruct H13 as(P13 & L13 & B13 & W13).
apply YbHc in H15;destruct H15 as(P15 & L15 & B15 & W15).
apply YbHc in H17;destruct H17 as(P17 & L17 & B17 & W17).
apply YbHc in H19;destruct H19 as(P19 & L19 & B19 & W19).
apply YbHc in H21;destruct H21 as(P21 & L21 & B21 & W21).
apply YbHc in H23;destruct H23 as(P23 & L23 & B23 & W23).
rewrite !Ykam in L2,L11,L19,L21 by lia.
rewrite YccL in L13,L15,L23 by lia.
rewrite YccL,YdcJ in L17 by(rewrite ?YdcJ by lia;lia).
match type of L2 with ?P -> _ =>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P -> _ =>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=YiT w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig /\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(Yh1J _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:YgV w'11 addr=dig).
{ unfold YgV;rewrite Frame by(exact(YhHs _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+ exact(YgPY _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+ exact(YgPZ _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+ split;intros;[apply X;unfold after,Ya4d,quick_long,quick_round in *;lia|].

assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QaJO.Ykl addr 2952790016 w8(8*w2n w3))by exact(YkoV _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold Ya4d,quick_long,quick_round in H2.
lwalk;try(pay X R).
* constructor;[apply Qnj.top_all|constructor;[apply Qnj.inside_of;cbn[fst snd];lia|constructor]].
* change(w2n(w3*n2w 8)%w<=4096);rewrite YccL by lia;lia.
* exact Ml.
* exact Ml.
* exists addr;unfold YbKJ;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YccL by lia;lia|].
change(QaJO.Ykl addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YccL by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).

destruct H9 as(Bits & Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Ymv w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite <-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:YgV w'12 addr=dig)by(unfold YgV;rewrite H15,H4;exact Top).
rewrite <-(n2w_w2n w13).
refine(YhKw w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YkhR _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++ exact(YgPY _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YdcJ by lia;lia)T12).
++ exact(YgPZ _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YdcJ by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++ intros;pay X R.
++ intros;unfold YcIZ;lwalk;try(pay X R);exact Ml.
Qed.
End QdTw.

Module Qa3E.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Import Qb6 Qdn QaVP Qnj QazU Qtx Qb0r Qbve.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLs YaZ length_state.

Import Qbkx QbQV.
Import QdTw.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YgEL:row:=(strlit "modexp",(sizes,(YdMJ,top))).
Lemma Ykcm F:row_fine F YgEL.
Proof.
refine(YbOV F(strlit "modexp")sizes YdMJ top _).
intros ps p sh D s w vs kx kr M W L Sh(A & X & R).
refine(Ykcn F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold YmF in B;cbn[fst snd]in D;rewrite B in D;injection D as <- <- <-.
unfold sizes in A.

change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QbQV.next_word _ _ Sh)as(bp & vs1 & -> & Sh1).
destruct(QbQV.next_word _ _ Sh1)as(blen & vs2 & -> & Sh2).
destruct(QbQV.next_word _ _ Sh2)as(ep & vs3 & -> & Sh3).
destruct(QbQV.next_word _ _ Sh3)as(elen & vs4 & -> & Sh4).
destruct(QbQV.next_word _ _ Sh4)as(mp & vs5 & -> & Sh5).
destruct(QbQV.next_word _ _ Sh5)as(mlen & vs6 & -> & Sh6).
destruct(QbQV.next_word _ _ Sh6)as(out & vs7 & -> & Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.

destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply YaOM in B1,E1,M1;cbn[YgEK];lia.
Qed.
Definition Yavz:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YLs,[YgEL]).
Lemma YcmP F:good F Yavz.
Proof.
unfold Yavz;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@QaVP.Yar6 F)|constructor;[apply Ykcm|constructor]].
Qed.
End Qa3E.

Module QaWw.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg.
Import QiJ Qh4 QRM QJ Qaa QcA Qcu QbO Qax QbP Qah QaS.
Import alist.
Import Qts.

Import QIB QWR Qyk.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition widths:list rng:=[(0,8);(9,16);(17,32);(33,64);(65,128);(129,256);(257,512);(513,18446744073709551615)].
Lemma YlMy {F}(en:state 64 F)x l:knows en l ->exists a,List.In a widths /\knows en((x,a)::l).
Proof.
intro K;destruct(YanE en x widths eq_refl)as(a & I & R);exists a;split;[exact I|].
intros y b u;cbn[rassoc];destruct(Yic y x)eqn:E.
- intros B U;apply(R y b u);[cbn[rassoc];rewrite E;exact B|exact U].
- exact(K y b u).
Qed.
Section Walk.
Variable C:N.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:renv ->exp 64 ->prog 64 ->option N.
Local Abbreviation flat_at:=(YPa T X).
Definition call_part f args(l:renv):option N:=option_map fst(T f(List.map(range l)args)).
 
Definition behind(p:prog 64) (l:renv):renv:=match p with If e a panLang.Skip=>if gone(refine e true l)a then refine e false l else stay p l|_=>stay p l end.
Fixpoint tier fuel(l:renv) (p:prog 64):option N:=match fuel with O=>None|S fuel=>match p with
| Dec x _ e q=>plus(Some(YI p)) (tier fuel(setr x(range l e)l)q)
| Seq a b=>plus(Some 1) (plus(flat_at l a) (tier fuel(behind a l)b))
| DecCall x sh f args q=>if floor_ok(DecCall x sh f args panLang.Skip)then plus(Some(YI p)) (plus(call_part f args l)
(if Yic x(strlit "mlen")then most_of(fun i=>grow C T X fuel((x,i)::rdrop x l)q)widths else match args with[e]=>if andb(Yic f alloc_name) (1<=?fst(flat(range l e)))then option_map(fun n=>n-C*fst(flat(range l e))) (flat_at(rdrop x l)q)else tier fuel(rdrop x l)q
|_=>tier fuel(rdrop x l)q end))else None
| _=>flat_at l p end end.
Section Sound.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Ts:forall f args out,T f args=Some out ->YHg root start f args out.
Hypothesis Xs:YPt root start X.
Lemma knows_behind p l(s t:state 64 F):knows s l ->evaluate(p,s)=(None,t) ->knows t(behind p l).
Proof.
intros K E;pose proof(YbtB p l s t K E)as St;unfold behind.
destruct p as[| | | | | | | |e a b| | | | | | | | | | | |];try exact St.
destruct b;try exact St;destruct(gone _ a)eqn:G;[|exact St].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(refine_sound s l e w K V)as R.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,R.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact R.
- destruct(Ya4F a _ s t G R E).
Qed.
Lemma other_locals l x(s en:state 64 F):knows s l ->(forall y,y<>x ->FLOOKUP(locals en)y=FLOOKUP(locals s)y) ->knows en(rdrop x l).
Proof.
intros K Oth z c u A V;rewrite rassoc_drop in A;destruct(YfA x z)as[->|Dz];[discriminate A|].
rewrite(Oth z ltac:(congruence))in V;exact(K z c u A V).
Qed.
Theorem YaLx fuel:forall p l n(s:state 64 F),tier fuel l p=Some n ->reached root start p s ->mapped s ->has_heap s ->knows s l ->Yga C s p n.
Proof.
induction fuel as[|fuel IH];intros p l n s Q Re M H K;[discriminate Q|].
assert(Fl:forall q m,flat_at l q=Some m ->reached root start q s ->Yga C s q m).
{ intros q m Qm Rq;destruct(Yaak T X root start Ts Xs l q m s Qm Rq M K)as[B Ok];exact(YMS C s q m Ok M H B). }
destruct p;cbn[tier]in Q;try exact(Fl _ _ Q Re).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply at_dec;[exact M|exact H|intros v V Shp].
refine(IH _ _ _ _ Q(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Shp))M H _);exact(knows_set s l _ _ v K(range_sound s l K _ v V)).
- apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
apply at_seq;[exact(Fl _ _ Qa(reached_child _ _ _ _ _ _ Re(seq_left_run _ _ s)))|intros u E Hu].
exact(IH _ _ _ _ Qb(reached_child _ _ _ _ _ _ Re(seq_right_run _ _ s u E)) (YP _ _ _ _ E M)Hu(knows_behind _ l s u K E)).
- match type of Q with context[floor_ok ?p0]=>destruct(floor_ok p0)eqn:Fo;[|discriminate Q]end.
apply Ykq in Q as(x0 & y0 & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
match type of Fo with floor_ok(DecCall ?y ?sh ?f ?args _)=_=>match goal with |-Yga C s(DecCall y sh f args ?q)_=>
assert(Cal:forall body ls rt,QJ.entry_call s f args body ls rt ->Qdx.YbV(set_locals ls(dec_clock s))body a);
[intros body ls rt En r t k E Nt W;unfold call_part in Qa;destruct(T f _)as[[a1 ret]|]eqn:Tq;[|discriminate Qa];cbn[option_map fst]in Qa;injection Qa as <-;
pose proof En as(vs & V & L & _);rewrite(proj1 M)in L;
exact(proj1(Yabj root start T Ts _ _ a1 ret _ vs body ls rt s l r t k Tq(reached_child _ _ _ _ _ _ Re(bound_run _ _ _ _ _ s body ls rt En))M K eq_refl V L E Nt W))|];
assert(Pl:tier fuel(rdrop y l)q=Some b ->Yga C s(DecCall y sh f args q) (YI(DecCall y sh f args q)+(a+b)));
[intro Qp;apply YcHU;[exact M|exact H|exact Cal|exact Fo|];intros en Step Me He Oth;exact(IH _ _ _ _ Qp(reached_child _ _ _ _ _ _ Re Step)Me He(other_locals l y s en K Oth))|]end end.
match type of Qb with(if Yic ?y _ then _ else _)=_=>destruct(Yic y(strlit "mlen"))eqn:Sp end.
{ apply YcHU;[exact M|exact H|exact Cal|exact Fo|].
intros en Step Me He Oth.
match type of Oth with forall z,z<>?y ->_=>destruct(YlMy en y _(other_locals l y s en K Oth))as(i & I & R)end.
destruct(YQJ _ _ _ _ Qb I)as(c & Qc & Le).
intros r t k E Nt W.
destruct(grow_ok C T X root start Ts Xs fuel _ _ _ en Qc(reached_child _ _ _ _ _ _ Re Step)Me He R r t k E Nt W)as[B A].
split;[lia|exact A]. }
match type of Qb with match ?ar with _=>_ end=_=>destruct ar as[|e[|? ?]];try exact(Pl Qb)end.
match type of Qb with(if ?c then _ else _)=_=>destruct c eqn:G;[|exact(Pl Qb)]end;clear Pl.
apply andb_true_iff in G as[Nm G];apply N.leb_le in G.
match type of Nm with Yic ?f _=_=>destruct(YfA f alloc_name)as[->|];[|discriminate Nm]end.
destruct(flat_at(rdrop _ l)_)as[c|]eqn:Qc;[|discriminate Qb];cbn[option_map]in Qb;injection Qb as <-.
apply(at_grow C(fst(flat(range l e))));[exact M|exact H|exact Cal|exact Fo| |].
+ intros body ls rt v z En E;pose proof En as(vs & V & L & _);rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP]in V;destruct(eval s e)as[x|]eqn:Ex;[|discriminate V];injection V as <-.
assert(Wd:exists w,x=ValWord w).
{ unfold lookup_code in L;rewrite alloc_decl in L;destruct(andb _ _)eqn:Cc in L;[|discriminate L].
apply andb_true_iff in Cc as[_ Sh];apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];subst.
destruct x as[[w]|?|? ?];[exists w;reflexivity|cbn in Hs;discriminate Hs|cbn in Hs;discriminate Hs]. }
destruct Wd as(w & ->);pose proof(flat_inside _ _(range_sound s l K _ _ Ex))as I1.
refine(alloc_less(fst(flat(range l e)))s e w body ls rt v z M H Ex _ En E);lia.
+ intros en Step Me He Oth;destruct(Yaak T X root start Ts Xs _ _ c en Qc(reached_child _ _ _ _ _ _ Re Step)Me(other_locals l _ s en K Oth))as[B Ok].
exact(YMS C en _ c Ok Me He B).
Qed.
End Sound.
End Walk.
End QaWw.

Module Qbbq.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YHg root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_ <=? _)|..];injection Q as <-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YPt root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yeg Yi8)sharp_rows.
Definition curves:rows_fun:=known YOR YRJ.
Definition digits:rows_fun:=least base_rows(known(fst Yavz) (snd Yavz)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yh guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->
forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(YaLx lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yi f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yga lean_rate s p n) ->Yfc lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yi f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->Yfc lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list YeT:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:Yg1(grown base_rows(Yh guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:Yg1(grown base_rows(Yh guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:Yg1(grown base_rows(Yh guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:Yg1(grown base_rows(Yh guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:Yg1(grown curves(Yh guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:Yg1(grown curves(Yh guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:Yg1(grown curves(Yh guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:Yg1(grown digits(Yh guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.


Lemma new_computed:Yg1(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.


Lemma pair_decl:FLOOKUP Yi(strlit "pre_alt_bn128_pairing_check")=Some([],(Yh guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yh guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yi(strlit "pre_ecrecover")=Some([],(Yh guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yi(strlit "pre_sha256")=Some([],(Yh guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yi(strlit "pre_ripemd160")=Some([],(Yh guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yi(strlit "pre_p256verify")=Some([],(Yh guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yi(strlit "pre_bls_g1_msm")=Some([],(Yh guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yi(strlit "pre_bls_g2_msm")=Some([],(Yh guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yi(strlit "pre_bls_pairing")=Some([],(Yh guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yi(strlit "pre_modexp")=Some([],(Yh guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Lemma base_hold:holds root start base_rows.
Proof. exact(YmZ root start Yi8 Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YOR YRJ Y7l Y95)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F Yavz).
{ exact(YcmP F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(Yfc lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(YhP _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(YhP _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(YhP _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(YhP _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(YhP _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(YhP _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(YhP _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(YhP _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(Yfc lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Ych lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.


 
Definition pairs_funded:Prop:=forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Ych lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (YhP _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qbbq.

Module Qbs0.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QiJ QSc QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.
Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.
Import Qdu.
Import words.
Import QWR.
Import QIB QaYj Qtx QazU QamD Qawg.
Import Qa3E QaWw.
Import Qbbq Qam6 QaZs.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
 
Definition few_row:YeT:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:Yg1(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ycg root start)Yi8.
Definition pairs_funded:Prop:=forall s,reached root start Yqe s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->Ych lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (YhP _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YMS lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End Qbs0.

Module QaMy.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
 
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Yqe=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Yqe e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(YkV name,s)=(None,t) ->False.
Proof.
unfold YkV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(YkV name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(YkV name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold YkV in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(YXA _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- unfold Ycv6 in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(YXA _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yg5 _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ Ya7k=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match Yqe with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached Yqe s Yqe e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct Yqe eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNp s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ Ya7k route_free _ _ _ _ L Here)as ->.
assert(b=Yqe)as -> by(rewrite(Qcr.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QaMy.

Module Qa7P.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QaMy QlK QkG QaV Qaq6 Qbv Qbe Qag.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YbGc:forallb(YaE run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct YbGc as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YNp)as -> by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YkG entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YkG entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YkG entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcr.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qa7P.

Module Qbvq.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QaMy QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qa7P QOR QakG Qax5 QtL QZ4 QXv QeD.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YkG entry ->late_run lower YkG entry ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YxK entry child cr msg ->
reached YkG entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YkG,entry)))).
{ destruct(evaluate(YkG,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YYs input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YD en child)by(change(YD(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgE en child(cr+n2w 103)%w).
{ apply(YtZ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->YgE x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtZ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYA input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YbEY input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfJ z YkG entry /\reached YkG entry prologue p /\Yl p=Yl entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w /\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfJ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfJ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YkG)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:YpE op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YFz op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybo op m 120)Open)as Length.
destruct(Ycnq op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybo op m 120)Length(Ybo op m 40)(Ybo op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybo op m 40);unfold Yj;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YD;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(YtZ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YfJ z ->late_run lower YfJ z ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfJ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch & Te & J).
assert(Pass:Yb1 z p bs tx msg fence first).
{ exact(YeA z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yds cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeb p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgF p entry);[intros Ow;apply YgR;exact(eq_sym Ep)|exact(YgF z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YD;rewrite <-Eg;exact Act)Fc ltac:(unfold Yj;rewrite <-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End Qbvq.

Module QczJ.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX QaMy Qa7P Qbvq.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qsy.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybm s c x ->YJ c(strlit "start_child")a ->
exists v,reached Ybm s message_site v /\lreach message_site v c x /\YAr call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yl1 _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 y0 y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yl1 _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YTe(snd Yw8))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N1)|].
destruct(YblD _ _ Guard)as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yw8)u)in Dr;rewrite S1 in L4,Dr.
destruct(Yl1 _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YDS=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybl key YDS Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YG ev ->
lreach message_site v c x ->YJ c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m /\Yj x m 40=panSem.Word g0 /\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qsy.child_msg_site,Ybm in L;rewrite YapU in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(YOX en t fp sp val(proj1 M)Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YcQT v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YdXE v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(Ycja en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmY en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfJ(YjA e) ->pairs_ok YfJ(YjA e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxl _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Ya9K e K))in Run;injection Run as <-.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybm g YfJ z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfJ z) ->
pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rv(YbQ _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjA e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjA e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjA e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply YLw;rewrite <-(proj2 Mx);exact Dm0. }
unfold YbK;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YaxE g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold Yay3;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm g ->late_run lower Ybm g ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Yds cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbN _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgF g z _ _ _ _ _ sender Pass Sender)(YgF g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QczJ.

Module QbVw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QaC Qln.
Import Qr1 QzH QjN QkI Qqi Qkb Qau QBF QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qaj0 QaaD Qamf Ql0 Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QaK Qa1 Qca Qcc Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp Qi8 Qd9 Qxi QEC QMK Q3R.
Import QN3 QZ QbA Qh1 Qj6 Qam QhF QdX QlK Qaq6 Qbv Qbe Qag QEi Qcf Qp1 Qer QbnC Qxl QeL Qbu Qga QcK QeT QmJ Qob QaQZ Qy8 QTA QaHB QjK Qa8z Qci QLx Qxu Qazp QciS QciR QbON QahO QaM QbQ Qaw Qbh QgS Qkg QDc QPH QczA Qb6U.
Open Scope N_scope.
Import ListNotations.
Import Qazp QyJ QrZ QcK1 QaX8 QkZ QPh QbdG Qa7l QaZb QbgS QaHB Qa9O Q8b QddX QddY.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas /\Ya g(strlit "in_size")size /\w2n size<=2^32 /\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->Ylv s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YGW s s h ev rec(f_equal(@Yx _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybh,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
Yl h=Yl s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->
spendable s ev<=30000002 ->YarQ h(Yaz op)ev rec ->
(forall o node a0,YJ node(strlit "get_account")a0 ->Y4O(Yey op)h o ev rec node(strlit "get_account")a0) ->
lreach(Yh(Yaz op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YdXG op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YdXA op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(YdLn pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & Fv & _ & Gas & Len).
assert(Path':caller_path YbU tgt v(Yh(Yaz op))h).
{ replace YbU with(Ya9I op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Ycrf s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_ & a0 & b0 & c0 & d0 & gas' & _ & Fv' & Paid).
rewrite Fv in Fv';injection Fv' as <-.
exists(Yhb i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yh(Yaz op))h ->
mapped s ->Yl h=Yl s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->Yab s ev ->Y7 s ->Ydp s ev ->
spendable s ev<=30000002 ->Yawy h(Yaz op)ev rec ->
lreach(Yh(Yaz op))h c x ->YJ c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->
bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(YdXG op h c x args Op4 L Here)as(pay & v & tgt & Path & Lv & Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(YdXA op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i & j & m & n & Size & Fit).
destruct(YdLn pay v c x args b ls rt i j m n Shape(YN _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas & _ & Fx & Gas & Len).
assert(Start:caller_path Yhe(Y2l(Yh(Yaz op)))x(Yh(Yaz op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d & ->).
destruct(YaJE d)as(Cut & N1 & Free & _).
destruct(cut_state(YpU[strlit "generic_call"])Yhe ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yh(Yaz(quiet_op d)))_ h c x Cut Free
(Yxl[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w & pre & In & Cp & _).
destruct(Yhi _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & l0 & r0 & val & t & _ & _ & _ & _ & Tail)].
- destruct d;exact Cp.
- exfalso;exact(Yg5 _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path YsJ(request_site(YME(Yh(Yaz op))))y(Yh(Yaz op))h ->Ylv s ev rec y /\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YbJk s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V & P);split;[exact V|lia]. }
pose proof(YgJA start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(Yhb i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QbVw.

Module Qdek.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qbv Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QTA QaC Qln.
Import Qci Qr1 QzH QjN Qkg QkI Qqi Qkb Qau QBF QaM QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qxl Qaj0 QaaD Qamf Ql0 Qbu Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp QjK Qi8 Qd9 Qbe Qxi QDc QEC QMK Q3R.
Open Scope N_scope.
Import ListNotations.
Import Q9Z Qa92 QaZb Qazp QyJ Qga QgS QPH QaMy QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh(Yaz op))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let builder:=BuilderKeyBuffer buf in
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEo s tx ->
Ydp s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YZ1 cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Ya1d input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YagZ o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbU(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yei s h1 ev rec MG1 Ex)Before After
(Yej s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yaid s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(Ya69 input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(YaX5 cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(Ybjs input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.

assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbN _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(Yei pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdek.

Module QbMc.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z QaMy QczJ Qdek.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached Yz s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(YaSn s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnT s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaJ _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QbMc.

Module QbEY.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbEV QczJ QbIv QbjV Qbw4 Qbyt QN3 QLX QaMy Qa7P Qbvq.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiL en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YasI en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yc3q en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->YiL z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag & Flag & Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YaHl p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YlW g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QbEY.

Module QdTx.
Import byte.
Import QjY QTC QS3 Qiw QQS QHw QQi Qis Qqw Qd1.
Import Qbr Qbe QJn QJu QTX QNR Qht Qzu Qb4.
Import Qa6 Qc8 Qd7 QB0 Qs2 QS4 Qaq Qby Qnt QSL.
Import QMg QU2 QSG QQV QcW QiP QgB QoL QiX.
Import Qj4 QxG QyW QVc Qbo QSu QS8 QSv QVv QMx.
Import Quw QbF QC6 QTf QIs QWM Qof QWN QWO.
Import QWC QWP QaT Qwy QQU QSn Qbs QXq QV3.
Import QyV QNS Qmh Qa2 Qmn Qao QaJ QaF Qsh Qw4 QE0.
Import QIQ QX8 Q8a Qqi Qkw QRm Q8G Qsy QcQ MessageFields.
Import Qat Qa8 QeK Qa7 Qpu Qgb Qa0 QPY QzY QVd QEr.
Import QWL QSX QRK QFO QeH Qke QU1 QMa QKT QUV QXR QAZ.
Import Qvz Qnl Qj9 QFb QIz QbN QYg Qvj QYp QYU QYq QYr QXh.
Import Qn9 Ql4 QaP QkI QtN Qi8 QsY Qqs Qri QKj QxT.
Import QBe Qgg Qks Qov QRE QQG QoB Qaap QbP Qiq QTI.
Import QdK Qf9 QNg QTa QaM Qbu QbV QfI Qbw Qgk QaX.
Import QuE QbA QeT QPh QJw Qhw QO9 QnL Qv1 QhC QyJ QST.
Import QR1 Qkg Qbg Qgx Qte QVW Qxi QKD QUe QmP.
Import Qj3 Qbl Qjh.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE Qr2 Quj Qfq QoU Qkv Qsl Qy1 Qsv QAa Qzt.
Import Qzs QyK Qzw QIf Qmz QqV Qk4 QEk Qzj.
Import QgD QeR QdY QJC Qy4 QmO Qul Qgp QoQ.
Import Qum Qxz QuQ Qw2 QuI QfR QaA Qcj Qh8.
Import QdI Qqr Qag Qv0 QwT QtU Qp8 QnF QsC QjU.
Import QiS Quk Qs3 Qw5 Qxr Qvw QkL Qlr Qlv Qih.
Import QvV Qur QtQ QtY Qxc Quh QaG.
Import Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qlc Qae Qap Qjz Qf7 Qxm QoJ QlI.
Import Qky Qa3 Qhn Qfm QaY Qex Qcz Qep QaC Qlo QbG QaZ.
Import Qld QbH QmL Qjy QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec QyB QyD QuU QDO QDA Qsa.
Import Qnb Qsm QAd QC2 QFZ QyC Qnh QyL QnE QvD.
Import Qmk QwV QwJ QwE QwG QBg QaN Qaz Qto.
Import Qvp Quy Qve QaD Qvo Qvt QuW Qug Qvi QqP Qvh.
Import Qvs QU Qbp Qbj QoI QcL Qc6 QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qad Qnq Qtv.
Import Qbf Qqd Qrs Qan QtP Qj2 QjJ Qho Qbh Qsr Qgf.
Import Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg Qpz QcX.
Import Qcn QcF Qbk Qba QaB Qnz QcM Qdo QaU.
Import QlJ Qgt Qvb Qk6 QhR Qux QY QT Qah Qb1 Qdd Qcr.
Import Qeh Qeq Qel Qj7 QZ QmT Qko QaE Qph Qtu.
Import QjD Qqp QtT QbK QaV QbZ QaQ Qo6.
Import QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG.
Import QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU.
Import Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK.
Import Qam Qav QkO Qgj Qmp Qkm QvT QdA Qau QuX Qwo Qk8.
Import Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC.
Import QuD Qgd QvQ Qq5 QpU.
Import Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7.
Import QyQ QyR QAl QEo Qy6 Qzk QyM Qps Qmm Qqb.
Import QvW QoW QpE QiF QCN QcB Qot QzK QjQ QmW.
Import Qpg Qax Qc5 Qs7 Qgi Qgl QhM QkJ QjV QdC Qij.
Import Qdu QrO Qcy QGb QE1 QI0 QGk QII QC8.
Import Qlk QnK QFc QdM QiD QvZ Qf3 QeD Qb9 Qas.
Import QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai.
Import QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX.
Import QnA QaR QN QG Qet QpW Qv7 Qaw QoC Qar QB7 Qeu.
Import Qng QmD QwI Qeg QdN Ql0 QaW QEC QXH QTA QkZ.
Import QjR Qce QG2 QkW Qb8 QDc QjK QGx QE2.

Import QN3 QLX.
Open Scope N_scope.
Import ListNotations.
Import Q8b QaMy QbEY QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yei x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeK h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YaJE b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qcr.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YvP input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(YaYg(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(YdN(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:YlW g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(Yam9(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeD input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdTx.

Module QbMd.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z QaMy QczJ Qdek.
Import QaK Qa91 Q8b QbVw QdTx.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->eval s Yan=Some(ValWord(n2w(quiet_op b))) ->
reached Yz s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yei x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(Ya7I input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QbMd.

Module QdTy.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX QaMy Qa7P Qbvq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaN Qiq Qau Qf9 Qjv Qbu Qax QcL QXH QE3 Qke QAZ QEr QWL QDc QavG QczJ QczB.
Import Qam6.
 
Local Abbreviation creation_calls:=(YpU[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcN=Some Y22 /\
excludes_site(YpU[strlit "start_child"])(fun _=>true)(before_mark message_mark YcN)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaE message_mark YlE)(functions guestAst)=true /\
forallb(YaE message_mark Yjl)(functions guestAst)=true /\excludes_site message_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->
exists m,reached Yby g YcN m /\lreach YcN m c x.
Proof.
intros L Here.
pose proof(Yxl[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxl[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygs gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YaAt extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yby g0 ->lower<=clock x ->
lreach Yby g0 c x ->YJ c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m /\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(YpU[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcN _ g c x Cut Free
(Yxl[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y22 in Lv.
destruct(Yhi _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:Y7 v).
{ refine(YkX message_mark start v Y22 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmQ en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YTa in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdTy.

Module QdTz.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import QaMy QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qa7P QU Qak QDc Qlk Qb6U QaM Qbu Q9X Qri QaP Qat.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yug YjT.
Definition ca_body:=match YjT with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YpU[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)after_msg) /\
YjT=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some YjT /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(YaE dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(Yg5 _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yl1 _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(Ydy en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(Yxl[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg YjT s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(Yc1o _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v YjT(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Yl1 _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(Ybc v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(Yg5 _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yg5 _ _ _ _ _ _ In Here No).
Qed.
End QdTz.

Module QdTA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaX.
Import QaHA Qks Qb8 QbPF QKj QxT Qag Qbs.
Import QbeY.

Import QIQ QSu QS8 QSv QVv QMx QeD Qb9 Quw QT Qah Qdd Qcr Qj7 Qan QbF Qbg QaE QbK QbZ QC6 Qaf QWM Qof QWN QWO QWC QWP Qiv Qw4 QdY Qad Qbl QaT.

Import QdM Qv1.
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX QIz Qaa QN QkW QG QQG Qaz Qaw QoC Ql0 Qar Qbn1.
Import Qa9I QbeF Qa3 Qi8 QjK Qax Qao QdW QsK QDc QavG QXh QcnW Qb6J QX8 Qb6K Qb6L Qb6M Qb6N Qcec Q1c Q5k Qlk QnK Qwy QNS Qc5 QE0 Qsh QV3.
Open Scope N_scope.
Import ListNotations.
Import QakG QawA QaMy Qa7P Qbvq QdTz.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->QJ.entry_call w(strlit "start_child")Yabv p ls rt ->
(exists m,Ya w(strlit "cm")m /\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Entry(mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yhr w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(YaEr w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=YjA en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:YarK s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ync w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb2 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxl _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(Yg5 _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YfX s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y5d en0 z).
{ apply YbpZ;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YfX,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YfX Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:YiE z(strlit "csnap"::Yfw)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ycpq input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ycj7 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ycwa bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(Ycj6 cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:Yds cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya4 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdTA.

Module QdTB.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qv1.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import Ql0 Qar.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM QoC Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi QDc Qaye QawA Qs7 Q1c Q5k Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Import QbZ QEC QaMy QdTy QdTA Qau.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->Yjr a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Ye1 d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical[strlit "generic_create"](Ye1 d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qcr.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(Ycj5 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(Ycx6 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(YcjT cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdM a pre en bs tx Eq Spre))].
refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=Yabv)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdTB.

Module QbMe.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Open Scope N_scope.
Import QaMy QdTB.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(Ye1 d)h ->Yl h=Yl s ->pairs_ok(Ye1 d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yjr s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(Yxf s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnT s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QbMe.

Module Qa0G.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
 
Definition blue_pair:=Yh guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(YkV name,s)=(None,t) ->False.
Proof.
unfold YkV;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_ <=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(YkV name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(YkV name)s c x ->YJ c check_name a ->x=s.
Proof.
intros L Here;unfold YkV in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |].
- destruct(YXA _ _ _ _ In)as[(_ & ->)|(b & v & Down & _)];[reflexivity|inversion Down].
- exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YJ c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(Yg5 _ _ _ _ _ _ L Here Free).
- unfold Ycv6 in L;destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(u & Run & Tail)]];[contradiction Here| |].
+ destruct(YXA _ _ _ _ In)as[(-> & _)|(b & v & Down & Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(Yg5 _ _ _ _ _ _ Later Here eq_refl).
+ rewrite <-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ Ya7k=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite <-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof.
intros C V;refine(pairs_lexical[check_name]YNp s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ Ya7k route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as -> by(rewrite(Qcr.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yi)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End Qa0G.

Module Qcel.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qa0G QlK QkG QaV Qaq6 Qbv Qbe Qag.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example YbGc:forallb(YaE run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct YbGc as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YNp)as -> by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YkG entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YkG entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YkG entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcr.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qcel.

Module QczK.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qa0G QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcel QOR QakG Qax5 QtL QZ4 QXv QeD.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YkG entry ->late_run lower YkG entry ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YxK entry child cr msg ->
reached YkG entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YkG,entry)))).
{ destruct(evaluate(YkG,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YYs input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YD en child)by(change(YD(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgE en child(cr+n2w 103)%w).
{ apply(YtZ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->YgE x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtZ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYA input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YbEY input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfJ z YkG entry /\reached YkG entry prologue p /\Yl p=Yl entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w /\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfJ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfJ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YkG)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:YpE op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YFz op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybo op m 120)Open)as Length.
destruct(Ycnq op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybo op m 120)Length(Ybo op m 40)(Ybo op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybo op m 40);unfold Yj;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YD;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(YtZ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YfJ z ->late_run lower YfJ z ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfJ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch & Te & J).
assert(Pass:Yb1 z p bs tx msg fence first).
{ exact(YeA z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yds cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeb p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgF p entry);[intros Ow;apply YgR;exact(eq_sym Ep)|exact(YgF z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YD;rewrite <-Eg;exact Act)Fc ltac:(unfold Yj;rewrite <-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End QczK.

Module QczL.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX Qa0G Qcel QczK.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qsy.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybm s c x ->YJ c(strlit "start_child")a ->
exists v,reached Ybm s message_site v /\lreach message_site v c x /\YAr call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yl1 _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 y0 y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yl1 _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YTe(snd Yw8))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N1)|].
destruct(YblD _ _ Guard)as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yw8)u)in Dr;rewrite S1 in L4,Dr.
destruct(Yl1 _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YDS=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybl key YDS Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YG ev ->
lreach message_site v c x ->YJ c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m /\Yj x m 40=panSem.Word g0 /\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qsy.child_msg_site,Ybm in L;rewrite YapU in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(YOX en t fp sp val(proj1 M)Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YcQT v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YdXE v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(Ycja en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmY en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfJ(YjA e) ->pairs_ok YfJ(YjA e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxl _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Ya9K e K))in Run;injection Run as <-.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybm g YfJ z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfJ z) ->
pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rv(YbQ _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjA e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjA e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjA e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply YLw;rewrite <-(proj2 Mx);exact Dm0. }
unfold YbK;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YaxE g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold Yay3;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm g ->late_run lower Ybm g ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Yds cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbN _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgF g z _ _ _ _ _ sender Pass Sender)(YgF g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QczL.

Module Qdel.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import QyJ QST Qcj QVW QUe QmP Qbl Qjh.
Import QavW.
Import Qazx.

Import Qma QDj Q6R QWK Qa7.

Import QPb.
Import Qv1.
Import Q5W QR9 Qxq Qia QbV Qbg Qgx QjR QcO Qbv Qay8 QKD Qw4 Qjp Qj3 Qad Qae.
Import QdP QG2 Q3M QTA QaC Qln.
Import Qci Qr1 QzH QjN Qkg QkI Qqi Qkb Qau QBF QaM QfO QauT QRJ QnL.
Import Qatf QTD QaA.
Import QUL Qao2 QajZ QaiJ QacO Qm7 Qhk Qas2 QatQ Qaut QauN QSZ QkW.

Import QatE.
Import QbL QZi QzY QeH QKT Qas0 QsK QbZ QeV QatR QarU QaqW Qis Qar Qauu.
Import Qayd QaxJ QaxF QaxG QaxE QaxD QaxI QaxH Qxl Qaj0 QaaD Qamf Ql0 Qbu Qavh Qasl Qas1 Qap5 Qald QakI QFO Qazb QayY.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.

Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi Qaye Qs7 Q1c Q5k Qlk QnK.
Import QbF QavG QawA Qazc Qazd QdY QaaE QoC Q8v QR1 QLv QFp QjK Qi8 Qd9 Qbe Qxi QDc QEC QMK Q3R.
Open Scope N_scope.
Import ListNotations.
Import Q9Z Qa92 QaZb Qazp QyJ Qga QgS QPH Qa0G QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->reached Yz s(Yh(Yaz op))h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yz,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yab s ev ->Y7 s ->
let builder:=BuilderKeyBuffer buf in
Yf8 s bs pl rows n bo arr tx log builder msg fence first ->Ybf s ev msg ->
YbW s msg 152 ->YbW s msg 160 ->
Ycx bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEo s tx ->
Ydp s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,
reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g) ->
pairs_ok(Yh(Yaz op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YZ1 cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yaz op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yh f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap
(Ya1d input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YagZ o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)
L Here Enter)as(size & gas & Gas & Size & Fit & Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark YbU(Yh f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\Ybu pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaL;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yei s h1 ev rec MG1 Ex)Before After
(Yej s h1 ev MG1 Buf)Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr(Yaid s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(Ya69 input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(YaX5 cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YA3 _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(Ybjs input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.

assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYh h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbN _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb2 pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yiz pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(Yei pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _
(Yeb pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaL;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(YzH cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdel.

Module Qdem.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z Qa0G QczL Qdel.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->(op=241 \/op=242) ->
reached Yz s(Yh(Yaz op))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(YnT s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(YaSn s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(YnT s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaJ _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdem.

Module QdTC.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbEV QczL QbIv QbjV Qbw4 Qbyt QN3 QLX Qa0G Qcel QczK.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiL en msg ->
Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(YasI en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yc3q en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->YiL z m ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag & Flag & Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp & Act & Fc & Link & Upper & _) (entry & cr & _ & _ & _ & _ & _ & _ & _ & _ & G64).
assert(D:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(YaHl p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->YlW g ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdTC.

Module QdTD.
Import byte.
Import QjY QTC QS3 Qiw QQS QHw QQi Qis Qqw Qd1.
Import Qbr Qbe QJn QJu QTX QNR Qht Qzu Qb4.
Import Qa6 Qc8 Qd7 QB0 Qs2 QS4 Qaq Qby Qnt QSL.
Import QMg QU2 QSG QQV QcW QiP QgB QoL QiX.
Import Qj4 QxG QyW QVc Qbo QSu QS8 QSv QVv QMx.
Import Quw QbF QC6 QTf QIs QWM Qof QWN QWO.
Import QWC QWP QaT Qwy QQU QSn Qbs QXq QV3.
Import QyV QNS Qmh Qa2 Qmn Qao QaJ QaF Qsh Qw4 QE0.
Import QIQ QX8 Q8a Qqi Qkw QRm Q8G Qsy QcQ MessageFields.
Import Qat Qa8 QeK Qa7 Qpu Qgb Qa0 QPY QzY QVd QEr.
Import QWL QSX QRK QFO QeH Qke QU1 QMa QKT QUV QXR QAZ.
Import Qvz Qnl Qj9 QFb QIz QbN QYg Qvj QYp QYU QYq QYr QXh.
Import Qn9 Ql4 QaP QkI QtN Qi8 QsY Qqs Qri QKj QxT.
Import QBe Qgg Qks Qov QRE QQG QoB Qaap QbP Qiq QTI.
Import QdK Qf9 QNg QTa QaM Qbu QbV QfI Qbw Qgk QaX.
Import QuE QbA QeT QPh QJw Qhw QO9 QnL Qv1 QhC QyJ QST.
Import QR1 Qkg Qbg Qgx Qte QVW Qxi QKD QUe QmP.
Import Qj3 Qbl Qjh.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE Qr2 Quj Qfq QoU Qkv Qsl Qy1 Qsv QAa Qzt.
Import Qzs QyK Qzw QIf Qmz QqV Qk4 QEk Qzj.
Import QgD QeR QdY QJC Qy4 QmO Qul Qgp QoQ.
Import Qum Qxz QuQ Qw2 QuI QfR QaA Qcj Qh8.
Import QdI Qqr Qag Qv0 QwT QtU Qp8 QnF QsC QjU.
Import QiS Quk Qs3 Qw5 Qxr Qvw QkL Qlr Qlv Qih.
Import QvV Qur QtQ QtY Qxc Quh QaG.
Import Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qlc Qae Qap Qjz Qf7 Qxm QoJ QlI.
Import Qky Qa3 Qhn Qfm QaY Qex Qcz Qep QaC Qlo QbG QaZ.
Import Qld QbH QmL Qjy QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec QyB QyD QuU QDO QDA Qsa.
Import Qnb Qsm QAd QC2 QFZ QyC Qnh QyL QnE QvD.
Import Qmk QwV QwJ QwE QwG QBg QaN Qaz Qto.
Import Qvp Quy Qve QaD Qvo Qvt QuW Qug Qvi QqP Qvh.
Import Qvs QU Qbp Qbj QoI QcL Qc6 QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO Qon Qru Qad Qnq Qtv.
Import Qbf Qqd Qrs Qan QtP Qj2 QjJ Qho Qbh Qsr Qgf.
Import Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg Qpz QcX.
Import Qcn QcF Qbk Qba QaB Qnz QcM Qdo QaU.
Import QlJ Qgt Qvb Qk6 QhR Qux QY QT Qah Qb1 Qdd Qcr.
Import Qeh Qeq Qel Qj7 QZ QmT Qko QaE Qph Qtu.
Import QjD Qqp QtT QbK QaV QbZ QaQ Qo6.
Import QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG.
Import QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU.
Import Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK.
Import Qam Qav QkO Qgj Qmp Qkm QvT QdA Qau QuX Qwo Qk8.
Import Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz QtC.
Import QuD Qgd QvQ Qq5 QpU.
Import Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7.
Import QyQ QyR QAl QEo Qy6 Qzk QyM Qps Qmm Qqb.
Import QvW QoW QpE QiF QCN QcB Qot QzK QjQ QmW.
Import Qpg Qax Qc5 Qs7 Qgi Qgl QhM QkJ QjV QdC Qij.
Import Qdu QrO Qcy QGb QE1 QI0 QGk QII QC8.
Import Qlk QnK QFc QdM QiD QvZ Qf3 QeD Qb9 Qas.
Import QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai.
Import QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX.
Import QnA QaR QN QG Qet QpW Qv7 Qaw QoC Qar QB7 Qeu.
Import Qng QmD QwI Qeg QdN Ql0 QaW QEC QXH QTA QkZ.
Import QjR Qce QG2 QkW Qb8 QDc QjK QGx QE2.

Import QN3 QLX.
Open Scope N_scope.
Import ListNotations.
Import Q8b Qa0G QdTC QbVw.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yh(Yaz(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YJ c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->
pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yx h=Yx x)by exact(f_equal(@Yx _)Eh).
pose proof(Yei x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeK h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(YaJE b)as(_ & _ & _ & Ok & Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0 & gas0 & Gas0 & Size0 & Fit0 & Few0).
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybm)as ->.
{ rewrite(Qcr.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybm g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybm,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(YvP input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:Yaz(quiet_op b)=guestFn_op_staticcall \/Yaz(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(YaYg(Yaz(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(Yao _ _(proj2 active_writer_table)(YdN(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:YlW g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(Yam9(quiet_op b)y vs Ybm ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(YeD input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdTD.

Module Qden.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Import Qgx QvZ Qcj Qjh QbF QdY QMK QPH QLX.
Open Scope N_scope.
Import Qga QgS Q6Z Qa0G QczL Qdel.
Import QaK Qa91 Q8b QbVw QdTD.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->fst(evaluate(Yz,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002) ->eval s Yan=Some(ValWord(n2w(quiet_op b))) ->
reached Yz s(Yh(Yaz(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yh(Yaz(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
destruct(evaluate(Yz,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al & Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(YC2 s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yei x s ev rec(f_equal(@Yx _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap
(Ya7I input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End Qden.

Module QdTE.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX Qa0G Qcel QczK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaN Qiq Qau Qf9 Qjv Qbu Qax QcL QXH QE3 Qke QAZ QEr QWL QDc QavG QczL QczB.
Import Qam6.
 
Local Abbreviation creation_calls:=(YpU[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcN=Some Y22 /\
excludes_site(YpU[strlit "start_child"])(fun _=>true)(before_mark message_mark YcN)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaE message_mark YlE)(functions guestAst)=true /\
forallb(YaE message_mark Yjl)(functions guestAst)=true /\excludes_site message_mark Yjl Yf2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach Yby g c x ->YJ c(strlit "start_child")args ->
exists m,reached Yby g YcN m /\lreach YcN m c x.
Proof.
intros L Here.
pose proof(Yxl[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxl[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1 & Rej & F2 & Fc & _ & _ & _ & _ & End1 & End2 & _).
destruct gc_cut1 as(C1 & S1);destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Yby gc_t1 g c x C1 F1 Want L)as(v & pre & In & _ & Rv & _).
rewrite S1 in In,Rv.
destruct(Yew _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Ygs gc_t2 v c x C2 F2 Want Tail)as(w & pre2 & In2 & _ & Rw & _).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(Yew _ _ _ _ _ In2)as[(-> & _)|[Bad|(z & Test2 & Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXA _ _ _ _ Bad)as[(-> & _)|(b & y & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)YaAt=Some vs ->
lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->
Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[YaAt extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yby g0 ->lower<=clock x ->
lreach Yby g0 c x ->YJ c(strlit "start_child")args ->
exists m,Ya x(strlit "cm")m /\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g & Rg & L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut & Free).
destruct(cut_state(YpU[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcN _ g c x Cut Free
(Yxl[strlit "start_child"]_ _ _ Here eq_refl)L)as(v & pre & Lv & Path & Rv & _).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y22 in Lv.
destruct(Yhi _ _ _ _ _ _ _ _ Lv)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 Mv)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in *.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaH _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1 & T2 & T3).
assert(Ar:Y7 v).
{ refine(YkX message_mark start v Y22 lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Ord & _)).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmQ en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m & -> & C104 & _).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YTa in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_ & E);first[exact E|exact(eq_sym E)].
- exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdTE.

Module QdTF.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qa0G QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcel QU Qak QDc Qlk Qb6U QaM Qbu Q9X Qri QaP Qat.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq Yug YjT.
Definition ca_body:=match YjT with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(YpU[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya7(strlit "ev")112)after_msg) /\
YjT=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body /\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest /\hasc(strlit "run_precompile")ca_rest=false /\
prefix_target dispatch_site[strlit "msg"]after_msg=Some YjT /\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true /\
forallb(YaE dispatch_site below)(functions guestAst)=true /\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_ & _ & _ & _ & _ & _ & Closed & Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.

Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as <-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1 & S2 & S3 & No & Cut & Free & _ & _).
rewrite S1 in L.
destruct(Yew _ _ _ _ _ L)as[(-> & _)|[In|(y & Skip & L1)]].
{ contradiction Here. }
{ exact(Yg5 _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Yl1 _ _ _ _ _ _ _ L1)as[(-> & _)|(v0 & Got & Sh & L2)];[contradiction Here|].
pose proof(Ydy en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
pose proof(Yxl[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg YjT s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v & pre & Lv & Path & Rv & _).
destruct(Yc1o _ _ _ _ _ _ Path _ Cut)as(_ & Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v YjT(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a <-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(Yl1 _ _ _ _ _ _ _ Lv)as[(-> & _)|(ca & Lca & _ & L3)];[contradiction Here|].
pose proof(Ybc v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(YFo _ _ _ _ _ _ In)as[(-> & _)|(w & Guard & In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as <-.
exact(Yg5 _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(Yg5 _ _ _ _ _ _ In Here No).
Qed.
End QdTF.

Module QdTG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qak QaX.
Import QaHA Qks Qb8 QbPF QKj QxT Qag Qbs.
Import QbeY.

Import QIQ QSu QS8 QSv QVv QMx QeD Qb9 Quw QT Qah Qdd Qcr Qj7 Qan QbF Qbg QaE QbK QbZ QC6 Qaf QWM Qof QWN QWO QWC QWP Qiv Qw4 QdY Qad Qbl QaT.

Import QdM Qv1.
Import QhC QzY QaDC QK8 QeH Qas QY Qgg QU Qap4 QMa QaL0 QAZ QaK QZ Qap Qaj QaD Qsb QvG QQ QaVw Qab Qai QBe QJ Qcn Qac QTf QauM QaSJ QIs Q8V Qa5U QaTX QIz Qaa QN QkW QG QQG Qaz Qaw QoC Ql0 Qar Qbn1.
Import Qa9I QbeF Qa3 Qi8 QjK Qax Qao QdW QsK QDc QavG QXh QcnW Qb6J QX8 Qb6K Qb6L Qb6M Qb6N Qcec Q1c Q5k Qlk QnK Qwy QNS Qc5 QE0 Qsh QV3.
Open Scope N_scope.
Import ListNotations.
Import QakG QawA Qa0G Qcel QczK QdTF.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yhr w ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yu0 w msg ->QJ.entry_call w(strlit "start_child")Yabv p ls rt ->
(exists m,Ya w(strlit "cm")m /\Yj w m 104=panSem.Word(n2w 0)) ->
pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous)Launch Entry(mz & Cmz0 & Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached Yhr w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(YaEr w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)QaHA.create_args=Some vs)in A.
cbn[QaHA.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=YjA en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:YarK s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(Ync w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yb2 w s _ _ _ _ _ _(Ya1 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YaDw w s msg Frame Seed Launch)as Start.
destruct(YTq s bs pl rows n bo arr tx log builder msg fence first Start
(Yfh w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yh guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxl _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- exfalso;exact(Yg5 _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached Yz a YfX s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y5d en0 z).
{ apply YbpZ;[exact Kie|].
pose proof Pre as Step1;change(evaluate(YfX,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[YfX Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:YiE z(strlit "csnap"::Yfw)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key Yfw ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yasx s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Ycpq input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgC e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Ycj7 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Ycwa bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(YeK s ev rec(proj1(proj1(YgC e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(Ycj6 cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
pose proof(YVL input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yh guestFn_frame_start)as ->.
{ rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ync z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yb2 s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender
(YeA z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:Yds cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjA,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
pose proof(eq_trans(eq_sym Cs)Cm)as Q2;injection Q2 as Q2;exact Q2. }
subst mz.
assert(Zero:Yj entry m 104=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia).
refine(eq_trans(Cells 104 ltac:(lia))_);unfold Yj;rewrite(f_equal(@memory 64 _)Frame:memory s=memory w);exact Zero0. }
refine(start_pairs entry(proj1 Mx)_).
intros en1 Pro Eq1.
assert(Cells1:forall q i,Yj en1 q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
pose proof(Yn _ _ _ _ _ _ Visit AtB)as Ventry.
assert(LateE:late_run lower(Yh guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya4 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdTG.

Module QdTH.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qv1.
Import Q0F QhC QEr QKJ QPW QY QU Qamg QWA QCD QaV QhE QQu Qbr Qsb QvG Qte Qcf Qcn Qao4 Qap6 QasO Q8V Qat1 Qof QadX.
Import Ql0 Qar.
Import QxE.
Import Qgj Qr2 Quj Qho QlJ Qfq Qb8 Qan QoU Qbj Qap QaE QaD QbE Qa5 QaQ Qab Qkv Qsl Qag Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf QjU QiS Qgd Qmz Qaa.
Import QqV Qk4 QkL Qlr Qot.
Import QT.
Import QaG.
Import QEk.
Import Qzj.
Import QcC.
Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QJC.
Import QFc.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import Qeu Qaf Qao QK8 QIs QdM QoC Qng QaT QmD QwI QpV QavC Qj9 Qke QAZ QIz Q7d Qaz Qwy Qax Qa3 Qc5 Qaxg Qaxh Qaxi QDc Qaye QawA Qs7 Q1c Q5k Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Import QbZ QEC Qa0G QdTE QdTG Qau.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:Ygv).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->
w2n YF<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->
reached Yz a(Ye1 d)e ->Yl e=Yl a ->
evaluate(Yz,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y7 a ->Yab a ev ->
Yf8 a bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first a ev ->
Ycn a bs tx msg fence first((ev,rec)::tail) ->
Yj a ev 168=Yj a msg 152 ->Yjr a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbT a tx ->
(forall spec,List.In spec tx_rows ->YfH a tx spec) ->
Yds cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pairs_ok(Ye1 d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
refine(pairs_lexical[strlit "generic_create"](Ye1 d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=Yby)as ->.
{ rewrite(Qcr.entry_body caller _ _ _ _ _(YN _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(YVX d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(Ycj5 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(Ycx6 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(YcjT cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:YqE cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdM a pre en bs tx Eq Spre))].
refine(conj(YgC e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfh pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YhT a pre en _ _ _ _ _ _ Pass(YnN pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]Yby en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya4 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qau.Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=Yabv)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdTH.

Module Qdeo.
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
Import SourceSemantics.
Import ffi.
Import Base.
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


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QxE QdM.
Import Qr2 Quj QeD Qb9 QlJ Qfq Qb8 QeJ QoU Qap Qcc QbQ QbS Qkv QlB Qsl QgK Qy1 Qsv QAa Qzt Qzs QyK Qzw QIf Qmz Qiv QpW.
Import QqV Qk4 Qot.


Import QEk.
Import Qzj.

Import QgD.
Import QeR.
Import QdY.
Import Qeg.
Import QnK Qlk Qs7 QJC.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qhn Qfm.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.



Import Qbp.

Import Qbj.
Import QoI QcL Qc6.
Import QnJ Qqx Ql3 Qk5.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qdi Qa5 Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qaa Qay QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 QuX Qwo Qk8 Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC.
Import Qij.
Import Qdu QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Import QII QC8 Qlk QnK.
Import QFc QdM.
Import QiD QvZ Qf3 QeD Qb9 Qas QeJ QcK QaK Qa1 Qca Qcc QbQ Qaj QQ QbS QlB Qai QJ Qac QgK QGJ QzO Qje Qi0 Qiv QuO QA1 QeX QnA QaR QN QG Qet QpW Qv7 Qaw.
Import QoC Qar.
Import QB7 Qeu Qng QmD QwI Qeg QdN Ql0 QaW QE2 QEC.
Open Scope N_scope.
Import Qa0G QdTH.
Import Qam6.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yt3 start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaK x ev rec tail ->Yl5 bs tx msg fence first x ev) ->
reached QG.entry_call start Yz s ->Yl s=Yl x ->
late_run lower Yz s ->
reached Yz s(Ye1 d)h ->Yl h=Yl s ->pairs_ok(Ye1 d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YD in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaK x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(Yhz x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yab s ev)by(change(Yab(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YiB bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(YfS bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yir start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(Yk0 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YsM s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yqc s)by exact(YtM x s Begin Core0).
assert(Links:Yau s)by exact(Yb8 x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(YlL input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yiw s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaK s ev rec tail).
{ unfold YaK;rewrite Eg;exact(conj Ev(conj Cur(Yim x s ev rec _ Em Spill))). }
assert(Reads:YbS s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg2 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yix x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yj5 input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(YnJ input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,YZ s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YKY s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(Yz,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity).
pose proof(Yy5 start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(Ybo s ev 168)as C1;pose proof(Ybo s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:Yjr s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(Yxf s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(YnT s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Qdeo.

Module Qb63.
Import Qy4.
Import QmO Qul Qgp QoQ Qi0 Qum.
Import BBCopy QaN.
Import Qaa Qac Qgj.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qfm Qho QjJ QdA Qas Qcj Qh8 Qep QU QdI QiR Qan QaK Qa1 Qbj QaE Qqr Qa5 QQ QaQ Qcy Qai QcO Qe6 Qfg Qeo QJ Qag Qv0 QwT QtU Qp8 QnF QsC QjU QiS Quk Qnh Qs3 Qw5 Qxr Qvw QkL Qlr Qlv QcU Qcx QcY QaR QN Qih QG Qbh Qaz QcC.
Import QvV Qgd Qur.
Import Qhq QtQ.
Import Qec Qje QtY.
Import QnE Qxc Quh Qae Qaj Qk6 QhR QiF QbE Qab.
Import QT QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK QaD.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk.




Import ffi.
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
Import Qae Qap.
Import Qjz Qf7 Qxm QoJ.
Import QlI Qky.


Import Qa3.
Import Qdu Qhn Qfm QbS Qcc.
Import QaY Qex Qcz Qep QaC Qlo QbG.
Import QaZ Qld QbH QmL Qjy.
Import QoX QmV QiR QcC Qoc QqQ Qo9.
Import QcU QkK Qsd Qxa Qec.
Import QyB QyD QuU QDO QDA Qsa Qnb.
Import Qsm QAd QC2 QFZ QyC Qnh QyL.
Import QnE QvD Qmk QwV QwJ.
Import QwE QwG QBg.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI Qaw QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qk5 QaK.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb.
Import Qk6 QhR.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qce Qj7 QZ QmT Qko QaE QbQ Qph Qtu QjD Qqp QtT QbK QaV QbZ QaQ Qo6 QdH QlO Qab QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QdA Qau Qb8 Qaj QuX QQ Qai Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 QyQ QyR.
Import QAl QEo Qy6 Qzk QyM Qps Qmm Qqb QvW QoW QpE QiF.
Import panSem.
Import QCN.
Import QcB.
Import Qot.
Import QzK.
Import QjQ.
Import QmW.
Import Qpg.
Import Qax.
Import Qc5.
Import Qs7 Qgi Qgl QhM QkJ QjV QdC Qaj QQ.
Import Qij.
Import QaK Qdu Qa1 Qca QrO Qcy.
Import QGb QE1 QI0 QGx QGk.
Open Scope N_scope.
Import QII QnK.
Import QhR Qga QgS Qbh Qgx QGk QE1 QGx QrO Qa3 QN3 Qlk Q8b QE2 QC8 Qv7.
Import QamD QaZs Qbbq Qbs0 Qa0G Qbfm Qbvm Qdem Qden Qdeo.
Import Qam6.
Local Opaque evaluate Yi guestAst evaluate_decls.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YlS 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):Yln x ->Yl s=Yl x ->
forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydp s ev /\spendable s ev<=30000002.
Proof.
intros(base & credit & (Pot & ev0 & rec & Act & _ & Al & _) & Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YD in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(YdYp x ev credit Act Pot)as Low.
split;[apply(Yrs x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybh,Yj in *;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yh(Yaz op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yh(Yaz(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ YuI YbuF))).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets & Meters)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Ye1 d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds YuI)).
intros input ctxt s0 r((D & _ & _ & U & P & _) & Targets)E head x s h(Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(creation_round_pairs d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem launch_pairs:List.Forall(fun c=>opcode_pairs(fst c)(snd c))launch_codes.
Proof.
unfold launch_codes;repeat apply List.Forall_cons;try apply List.Forall_nil;cbn[fst snd].
- apply(creation_pairs_covered false);vm_compute;reflexivity.
- apply(paid_pairs_covered 241);[left;reflexivity|vm_compute;reflexivity].
- apply(paid_pairs_covered 242);[right;reflexivity|vm_compute;reflexivity].
- apply(quiet_pairs_covered true);vm_compute;reflexivity.
- apply(creation_pairs_covered true);vm_compute;reflexivity.
- apply(quiet_pairs_covered false);vm_compute;reflexivity.
Qed.
 
Definition open_users:list funname:=Eval vm_compute in Nat.iter 24(fun l=>List.filter(fun f=>negb(named(List.map fst launch_codes)f))(more_users l))[strlit "pre_bls_pairing"].
Definition round_apart f:=negb(in_list open_users f).
Example round_closed:forallb(Yxh(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true /\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:
covered_starts(fun _ _ s0 k=>YlS 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>YlS 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(Yz,s))=None ->pairs_ok(bodyof(fst c))h)
_ launch_pairs)as All.
refine(Yb9 _ _ _(YaI _ _ covered_ground_holds(YaI _ _ stopped_rounds All))).
intros input ctxt s0 r((D & C0 & _) & Stopped & Codes)E h t At Done0.
set(start:=set_clock r s0)in *.
destruct(YFV start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=Yi)by exact(Yny start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(Yw1(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)
as(f & c & y & args & b & ls & rt & N & Ac & Here & En & Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yi)by exact(Yny h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g & I & Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g & k) & <- & I);exists k;exact I. }
destruct Which as(k & I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(YcLW f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc & Site & Whole & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->
evaluate(YU,s)=(None,t) ->forall e,reached YU s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YaAr 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YWp 3 _ _ _ _ At)(YYp 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YWp 3 _ _ _ _ He))as V.
exact V.
Qed.
End Qb63.

Module Qbd1.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN.
Import QzC QaP QJ Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Qdz Qb3 QQ QDG Qqg.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Import QaLB.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.

Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with
| Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p && (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with
| Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YI(While e p)+(YI(While e p)+b)*hi)|_,_=>None end else None
| _=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Ycm F YI p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)->
(forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=YI(While e p)+(YI(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-Yuf w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st /\FLOOKUP(locals st)n=FLOOKUP(locals s)n /\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YI(While e p)+(YI(While e p)+b)*rank s);[|unfold rank;nia].
refine(YnI YI e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map & Sn & Iw & ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w & upper & Wd & U & Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(Ya9F w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(YajL _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(YvB w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YP _ _ _ _ Run Map)|split]].
- rewrite <-Sn;exact(Ybl _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as <-;lia|].
unfold rank;rewrite(YvB w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Ycm F YI q k) ->count_quote price l e p=Some c ->
forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as <-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
-
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.

 
Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (Ya7P L m T n)n b[]))l e q) (Ya7P L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Ydk F(YaZ m) ->List.Forall(row_fine F)T ->YbpJ(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YgMF F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (Ya7P L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as <-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(Ya7P L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as <-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with
| Sink n f=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a
| Some o=>match YaZ(fst a) (strlit f)with Some old=>if rc o<?old then(fst a |+ (strlit f,rc o),snd a)else a|None=>(fst a |+ (strlit f,rc o),snd a)end end end
| Row n f args=>match FLOOKUP Yi(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a
| Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yi(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);
destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydk F(YaZ(fst a |+ (strlit f,rc o)))).
{ refine(YmI(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaZ(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as <- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b & -> & Ra);exact Ra].
Qed.


End Sound.
End Qbd1.

Module QcQv.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import QzC QaP QJ Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Import QaST QazW.
Import QaI4 QazA.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Import Qb1r Qb71 Qcfx Qcfy Qb3 Qb1s Qb7U Qaiy Qd3 Qib QDG Qqg.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QcnF.
Import QcPO.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition Yai2(n:N) (x:word 64):Prop:=w2n x<=n \/ W<=w2n x+n.
Lemma Ya2Z(x:word 64):Yai2 W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YbWg n m x y:Yai2 n x ->Yai2 m y ->Yai2(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold Yai2;unfold word_add;rewrite !w2n_n2w;
change(dimword 64)with W in *.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma Yh4O n m x y:Yai2 n x ->Yai2 m y ->Yai2(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);
change(dimword 64)with W in *;pose proof(Yd0v x y);unfold Yai2;lia.
Qed.
Lemma Yh4M(x:word 64):Yai2 B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma Yh4P(x:word 64):Yai2 B(word_asr x 32).
Proof. unfold Yai2;rewrite Ye77;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma Yh4N(x:word 64):Yai2 B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma Yh4L(x:word 64):Yai2(32*B)x ->
w2n(word_asr x 32)<33 \/ W-33<=w2n(word_asr x 32).
Proof.
unfold Yai2;rewrite Ye77;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in *;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QcQv.

Module QcQw.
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
Import ast.
Import QcQv.
Open Scope N_scope.
Local Abbreviation B := (4294967296%N).
Local Abbreviation W := (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->Yai2(L x)w.
Definition YgA6(b:binop) (y:exp 64)n m:N:=match b with
|Add|Sub=>n+m
|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end
|_=>W end.
Definition Yg6E(b:shift) (y:exp 64):N:=match b,y with
| Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W
|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with
|Const w=>w2n w
|Var Local x=>L x
|Op b[x;y]=>YgA6 b y(radius L x) (radius L y)
|Op Add[a;b;c]=>radius L a+(radius L b+radius L c)
|Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e)))
|panLang.Shift b _ y=>Yg6E b y
|_=>W end.
Lemma YfGo(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros <-;symmetry;apply n2w_w2n. Qed.
Lemma YkoX {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->Yai2(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply Ya2Z].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply Ya2Z].
- destruct l as[|x[|y[|z zs]]].
1,2: destruct b;intros;apply Ya2Z.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply Ya2Z].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
exact(YbWg _ _ _ _(IH x a X)(YbWg _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;
destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;
destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;
destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-.
exact(YbWg _ _ _ _(IH x a X)(YbWg _ _ _ _(IH y b Y)(YbWg _ _ _ _(IH z c Z)(YbWg _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;
destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[YgA6];try solve[intros;apply Ya2Z].
+ intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as <-;exact(YbWg _ _ _ _(IH x a X)(IH y d Y)).
+ intros[= <-];exact(Yh4O _ _ _ _(IH x a X)(IH y d Y)).
+ destruct y;try solve[intros;apply Ya2Z].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply Ya2Z].
apply YfGo in D;subst d;intros[= <-];exact(Yh4N a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[Yg6E];try solve[intros;apply Ya2Z].
all: cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply Ya2Z];
destruct(w2n w0=?32)eqn:D;try solve[intros;apply Ya2Z];
apply YfGo in D;subst w0;intros[= <-];first[exact(Yh4M a)|exact(Yh4P a)].
Qed.
End QcQw.

Module Qdep.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import QzC QaP QJ Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Import QaST QazW.
Import QaI4 QazA.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Import Qb1r Qb71 Qcfx Qcfy Qb3 Qb1s Qb7U Qaiy Qd3 Qib QDG Qqg.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QcnF.
Import QcQv QcQw Qrp QAi.
Local Abbreviation W64 := (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma Yhl5 {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YkoX s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with
| O=>Some L
| S d=>match p with
| Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q
|_=>None end end.
Definition col:=strlit "col".
Definition YdCJ d:=match sweep(Nat.pred(prefix_length(Yh d)))unknown(Yh d)with
|Some L=>L col|None=>W64 end.
Example cols_ok:(YdCJ guestFn_p256_fp_mul<=?32*4294967296)&&(YdCJ guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykd4 {F} c : @Ydk F c -> forall depth p n L R,
prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m,
(forall s:state 64 F,mapped s->sized s R->Qdx.YbV s(suffix_at depth p)m)->
forall s:state 64 F,mapped s->sized s L->Qdx.YbV s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as <-;injection U as <-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as <-.
intros r t k E ok W.
eapply N.le_trans;[apply(Yqr m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(Yhl5 st L m0 e v S0 V)o u h).
- destruct(YdL c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as <-.
intros r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite <-?Ybn in W;
destruct(YaQ YI p1 st)as[j Y];rewrite Y in W.
+ injection E as <- <-;pose proof(Ye7 c env _ _ A st _ _ _ M D good Y);injection W as <-;change(1+j<=1+(a+b)+m);lia.
+ destruct(YaQ YI p2 u)as[h H];rewrite H in W.
pose proof(Ye7 c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YP _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_ |Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as <-.
pose proof(IH p2 b _ _ J U m tail _ Mu(Yhl5 st L _ _ _ S0 V)_ _ _ E good H).
injection W as <-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End Qdep.

Module QczM.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import QzC QaP QJ Q5U Qb6.
Import Qi2 QoY Qnj QFk Qdn QqD.
Import Qiz Q7O Q5r Qtx.
Import Q7P.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Import QaST QazW.
Import QaI4 QazA.
Import lemmas.
Import Qaiy QaDe QaK2 QaI4 QaOs QhI QeT QU.
Import SourceSemantics.
Import QN.
Import Qb1r Qb71 Qcfx Qcfy Qb3 Qb1s Qb7U Qaiy Qd3 Qib QDG Qqg.

Open Scope N_scope.
Local Opaque evaluate Yi source_work.

Import QcnF.
Import QcQv QcQw Qrp QAi.
Local Abbreviation W64 := (18446744073709551616%N).
Import Qdep.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Ycm F YI(YFc true)p1 ->@Ycm F YI(YFc false)p2 ->@Ycm F YI rest p3 ->
mapped s ->YhX s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->
let L1:=While(YVI true) (YFc true)in let L2:=While(YVI false) (YFc false)in let q:=Seq L1(Seq L2 rest)in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->
k<=2+(YI L1+(YI L1+p1)*carry_rounds)+(YI L2+(YI L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YI L1 s=Some j ->j<=YI L1+(YI L1+p1)*carry_rounds /\
(r1=None ->mapped u /\exists a' b' c' d' w',YhX u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(YdxW s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y2Z true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y2Z true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y2Z,carry_rounds,YaS6;destruct(_ <? _);lia).
split;[pose proof(Ydzc true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(Yf60 true _ s u H E1)as(m & Le & (Mu & a' & b' & c' & d' & w' & R' & C' & Eq) & Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(YdxW u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y2Z,debt in Le;change radix with(2^64)in Le;unfold YaS6 in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_ <? _)in Le;destruct(_ <? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite Ybn in W1;cbn[work_layer]in W1;unfold Yal in W1;rewrite G in W1.
injection E1' as <- <-;cbn in W1;injection W1 as <-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite Ybn in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite <-?Ybn in W;destruct(YaQ YI L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as <-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu & a' & b' & c' & d' & w' & R' & C' & Lw);clear Next.
destruct(YaQ YI(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite Ybn in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YI L2+(YI L2+p2)*carry_rounds)+p3).
{ rewrite <-N.add_assoc;refine(QAi.YGN L2 rest(YI L2+(YI L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y2Z false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y2Z false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y2Z,carry_rounds,Ya0B;destruct(_ <? _);lia).
pose proof(Ydzc false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as <-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YI(While(YVI true) (YFc true))+(YI(While(YVI true) (YFc true))+p1)*carry_rounds)
+(YI(While(YVI false) (YFc false))+(YI(While(YVI false) (YFc false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Ycm F YI(YFc true)p1 ->@Ycm F YI(YFc false)p2 ->@Ycm F YI rest p3 ->
forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->Yai2(32*4294967296)w)->Qdx.YbV s(Ybcl es rest) (YbRA es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold Ybcl in E,W;set(q:=Seq(While(YVI true) (YFc true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key YgM(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YI A s=Some x /\x=YI A)by(destruct(YaQ YI A s)as[x X];exists x;split;[exact X|];rewrite Ybn in X;cbn in X;injection X as <-;reflexivity).
destruct Ka as(x & X & ->);pose proof X as X';rewrite Ybn in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as <- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in *.
assert(Mu:mapped u)by exact M.
destruct(YaQ YI D u)as[d Hd];assert(Kj:k=1+(YI A+d)).
{ pose proof Hd as Hd';rewrite Ybn in Hd';rewrite X' in W;assert(Ww:Ylp(YI(Seq A D)) (Yto(Some(YI A)) (work_layer YI(source_work YI)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as <-;reflexivity. }
assert(Ld:d<=YI D+loops_cost p1 p2 p3);[|change(YbRA es rest)with(1+YI A+YI D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ybn in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as <- <-;apply Qnj.paid_eq in Hd;change(YI(Dec r_key YgM(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
destruct(bool_decide(YgM=shape_of v))eqn:Sv;[|injection E as <- <-;apply Qnj.paid_eq in Hd;change(YI(Dec r_key YgM(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(Qhw.YH2 v(eq_sym Sv))as(a & b & c & d0 & ->).
change(set_locals(locals u |+ (r_key,QeT.quad a b c d0))u)with(set_var r_key(QeT.quad a b c d0)u)in E,Hd;
destruct(evaluate(q,set_var r_key(QeT.quad a b c d0)u))as[o z]eqn:Eq;injection E as <- _.
destruct(YaQ YI q(set_var r_key(QeT.quad a b c d0)u))as[h Hh].
assert(Kh:d=YI D+h)by(pose proof Hh as Hh';rewrite Ybn in Hh';rewrite Hh' in Hd;apply Qnj.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(Yh4L w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold YhX;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as <- <-;injection E as <- <-;rewrite X' in W;change(Ylp(YI(Seq A D)) (Some(YI A))=Some k)in W;change(YbRA es rest)with(1+YI A+YI D);assert(Kk:k=1+YI A)by(injection W as <-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(prefix_length(Yh d))) (Yh d),YdL c(YFc true),YdL c(YFc false),YdL c(Ybal d)with
| Some a,Some p1,Some p2,Some p3=>Some(a+(YbRA(YccD d) (Ybal d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Ydk F c ->Ybz3 d=Ybcl(YccD d) (Ybal d) ->YdCJ d<=32*4294967296->carry_quote c d=Some n ->@Ycm F YI(Yh d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(YdL c(YFc true))as[p1|]eqn:Q1;[|discriminate];
destruct(YdL c(YFc false))as[p2|]eqn:Q2;[|discriminate];destruct(YdL c(Ybal d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YdCJ in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(Ykd4 c Env _ _ _ _ _ A U _ _ s M(fun x w H=>Ya2Z w)r t k).
change(suffix_at(Nat.pred(prefix_length(Yh d))) (Yh d))with(Ybz3 d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@Ye7 F c Env _ _ Q1) (@Ye7 F c Env _ _ Q2) (@Ye7 F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold Yai2 in *;lia.
Qed.
End QczM.

Module Qbye.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd.
Open Scope N_scope.

Import Qb1s QcnF QwZ QcQw Qdep QczM.
Definition YfHx d:=match QczM.carry_quote(YaZ YbjA)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YfHx guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YfHx guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::Ybk2.
Lemma YkIh F:List.Forall(@YMz F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yh guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(QczM.carry_quote_sound F _ _ cmul Ydl1 YgqM M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(YdW7 F)].
refine(named "p256_fp_sqr" (Yh guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(QczM.carry_quote_sound F _ _ csqr Ydl1 Yg9n S ltac:(vm_compute;reflexivity)).
Qed.
Definition Ybv3:state2:=List.fold_left(Ybam trial_text)
[Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")]
(YbBb repriced,sharp_rows).
Lemma YcvO F:good F Ybv3.
Proof.
unfold Ybv3;apply(YbK1 F _ _ _(trial_text_ok F));split;[exact(Yd5o _(YkIh F))|exact(Y0n F)].
Qed.
Eval vm_compute in(YaZ(fst Ybv3) (strlit "p256_verify")).
End Qbye.

Module QczN.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Definition fee_rate:N:=90000000000000.
Definition pair_plan:=Qbd1.take_cost trial_text(YOR,YRJ) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(Qbd1.cost_good F trial_text(trial_text_ok F)).
split;[exact Y7l|exact Y95].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YOR YRJ 400(before_mark charge_cut blue_pair) [].
Import QaZs Qam6.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@Qb3.Ycm F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YOR YRJ 400(before_mark charge_cut blue_pair) []2329 s Y7l Y95 front_ok M(knows_none F s)r t k).
Qed.
Import Qts QaT9.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yga fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption || first[exact Y7l|exact Y95]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u & U)|No].
- specialize(K u U);exact(YaLx fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yga fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qts.at_seq _ _ _ _ _ _ _ _).
+ exact(YaLx fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok
(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+ intros u U;exfalso;apply No;eauto.
Qed.
End QczN.

Module QczO.
Import Base.
Import words.
Import lemmas.
Import QaBR.
Open Scope N_scope.

Import Q8R.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a(N.succ j)q r ->
let v:=YagM a j r in
if v <? d then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi & -> & Prefix & Small)v.
pose proof(YeSu a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,YagM;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,YagM in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros(hi & Q & A & R);change(2^0)with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QczO.

Module QdTI.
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
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Local Opaque evaluate.
Import QczO.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,
Ya s(strlit "a")a /\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw /\Ya s(strlit "q")q /\Ya s(strlit "r")r /\
w2n iw=i /\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals]in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r :Ya s(strlit "a")a ->Ya s(strlit "i")i ->
Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->
eval s Ya9z=Some(ValWord(n2w(YagM(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(YeWr _ _ _ A I Small)as Bit.
unfold Ya9z;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=
Some(ValWord(n2w(2*w2n r+b)))).
rewrite YcZP;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j :
j<64 -> division_state s a(N.succ j) ->evaluate(YaND,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw & q & r & A & B & I & Q & R & Index & Inv)Run.
destruct(Ya3 _ _ _ _ Run)as(u & Dec & Tail).
destruct(YcU _ _ _ _ Dec)as(iv & V & ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as <-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in *.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z & Shift & Branch).
destruct(YcU _ _ _ _ Shift)as(rv & V & ->).
assert(Low:w2n r<d)by(destruct Inv as(? & _ & _ & L);exact L).
change(eval u Ya9z=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as <-;set(v:=YagM(w2n a)j(w2n r))in *.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in *.
assert(Fit:v<dimword 64)by(unfold v,YagM;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Ybxl,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Ybxl evaluate_body eval QAq.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya3 _ _ _ _ Branch)as(y & Sub & Write).
destruct(YcU _ _ _ _ Sub)as(rv & V & ->).
cbn[eval QAq.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as <-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in *.
destruct(YcU _ _ _ _ Write)as(val & V & ->).
change(eval y YbiU=Some val)in V.
rewrite(YdWA y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Ya6N;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End QdTI.

Module Qb64.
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
Import Qjl Q8R QT QU Qwi QarD QbN QN QaBR QAq.
Open Scope N_scope.

Import QbBY QaY QaC.
Import Qcps Qhj QaX.
Local Opaque evaluate.
Import Qaaq QczO QdTI.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:
i<=64 ->division_state d s a i ->evaluate(YacE,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn[YacE evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[YaUg eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(YaND,dec_clock s))as[res u]eqn:Body.
destruct(YcHT YaND eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(YarA,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0 & t3 & Init & B3 & _);injection Init as <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq YacE YbwE,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(YacE,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YK8(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)YacE eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D)as(Qu & Re).
rewrite evaluate_eqn in B3;cbn[YbwE evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:
Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->
evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn YaRL s)in E.
change YaRL with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with
|(None,u)=>evaluate(YarA,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End Qb64.

Module Qb0L.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ QaZB QamD Qa3M Qak QN QU QQ QaAJ.
Open Scope N_scope.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import extra.
Import Qb64 QbBY Qa0G Qam6 Qnj Qi2 Qcv.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qag Qcv.
Lemma division_preserves_frame {F} (s t:state 64 F)r:
code s=Yi ->Ya s(strlit "b")(n2w 384) ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf6 no_reads YgZ(Seq YaRL YarA)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:
code s=Yi ->Ya s(strlit "n")n ->
entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->
v=Qb64.quotient_result 384 n /\Yx mid=Yx s.
Proof.
intros C N(vs & Args & Look & Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.


Lemma YbQd {F} mark target(u s:state 64 F)e f a q:
mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->
caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;
destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
[destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as <-;assumption]end.
Qed.
End Qb0L.

Module QdTJ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbN QYg Qvj QYp QYU QYq QYr.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import QaDf Qa7T Qa7 Qvj QaBR QarD Qas5 QaF.
Import QaES QbqC QAb Qbhs QO4 Qa3L Qbfw Qav QZ Qdr.
Import alignment.
Import QyN QnG Qbc.
Import QxP QaET Qb6 QLl Qd3 Qdz QtJ Qa0L QaUY Qalo.

Import QaM QJ QaZB QamD Qa3M Qak QN QaAJ.

Import Qaaq Q8R QnX QU QT QQ Qbp Qaa.
Import Qag Qcv.
Import Classical.
Import Qab.
Import Base Classical.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QJ.
Import QnX QamD Qa3M QaFO Qbu QVs QboD QaET QaAJ QaM Qdn Qml.
Import QxP QaVP QUz QG3 Qa3L Qalo.
Import Qbyu Qbp QaUY QU QbvI.
Import Qlu.
Import QcZ Qap QiG QAz QY Qak MessageFields.
Import QbRu.
Import panSem.
Import QN QT QU Qak QY Qag QQ Qav QaM Qdr QgZ QaX QJ Qrd.
Import Qlu QcZ Qab.
Import QaZB QamD QnX QaIC Qawg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QczN Qa0G Qb0L Qam6 Qnj Qi2 Qb64.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->
Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & ret & mid & Args & Look & Call & _).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as <-.
rewrite C,Yagr in Look;injection Look as <- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v & u & Loaded & _).
lazymatch type of Loaded with eval ?entry _=Some _ =>
pose proof(Y5U entry(Yfl(strlit "ev")64)_ v(Ydy entry _ ev 64 V)Loaded)as DM;
pose proof(YeC entry ev 64 gas V DM G)as Gas;
destruct(Y45 entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after & _ & Paid)
end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->
globals caller=globals s /\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev & msg & n & gas & Ev & Msg & Len & Gas & Fit & Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yh body]in P.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl P)as(v & Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(Y5U s(Yfl(strlit "ev")112)_ v(Ydy s _ ev _ Ev)Read).
pose proof(YeC s ev 112 msg Ev DM Msg)as M.
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(YaGv _ _ _ _ _ _ _ _ eq_refl NPath)as(v' & ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(Y5U st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybc st(strlit "msg")msg(n2w 96)eq_refl)ReadN).

assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybc st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Yab0 _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl D)as(pc & ls & rt & val & mid & En & Run & Next).
destruct(Qb0L.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> & Keep).
pose proof(YbQd _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Yab0 _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yx in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yi).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YZY _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yx in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite <-Gl in Ev.
unfold Yj in Gas;rewrite <-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(YfA x(strlit "k"))as[->|];[|discriminate A];injection A as <-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as <-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdTJ.

Module Qdeq.
Import Qab.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

Import QQj QiJ QSc QJ9 QLz QQ1 QI6 QDk QJ Qaa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QQI QRx QOT QSH.
Import QSz QRR QhM Qml QLz.
Import QRX QSq QnC.
Import QS1.
Import QQJ QuR Qt9 Qyk Qnj Qa1 Qb6 Qdt.
Import QTl.

Import Qts QwZ QB9.
Import Qi2 QVZ Qqg Qh4.


Import Qdu.

Import words.

Import QWR.
Import QIB QbkF Qtx QazU QamD Qawg.
Import Qa3E QaWw.
 
Import Qbbq Qa0G Qbd1 QCR QDC QaYj Qbye.
Import Qlu QVs QaM QaFO Qbu Qbfv.
Import QdTJ QczN Qam6 QdG QaH.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->
forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs & Args & Look & Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) && bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.

Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yga fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(YbFe _ _ _ _ cut_ok s)as[[BE BW]|(u & Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YMS fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last & Run & Gl).
destruct(YaQ YI charge_tail u)as(j & J).
destruct(Ybwd _ _ _ _ _ Path _ _ W J)as(z & i & PE & PW & Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YZY _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,QiJ.room in *;rewrite Gl,Same in Paid;lia|].
unfold has_heap in *;rewrite <-Gl;exact G.
Qed.
End Qdeq.

Module Qbyf.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition blue_pair:=YNp.
Definition pair_mark(p:prog 64):bool:=match p with
| Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "pre_ecrecover")
| _=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaE pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->
excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Ys8 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Example wrapper_inside:match blue_pair with Seq a b=>excludes_site pair_mark apart a && excludes_site pair_mark apart b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yi ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya5 _ _ _ _ R)as[(_ & E)|(q & u & Edge & Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Ye5 _ _ _ _ C Edge)as Cu.
assert(Inside:excludes_site pair_mark apart q=true).
{ revert Edge In;generalize blue_pair;intros p Edge In;destruct p;try discriminate In.
apply andb_true_iff in In as[A B];inversion Edge;subst;assumption. }
pose proof(YaT pair_mark apart apart_closed _ _ _ _ Cu Inside Tail)as Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yi ->frame_values s ->pairs_ok YNp s.
Proof. intros C V e At;rewrite(wrapper_once _ _ C At);exact V. Qed.
End Qbyf.

Module Qcem.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qbyf QlK QkG QaV Qaq6 Qbv Qbe Qag.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->
reached prologue en site caller ->YJ site f args ->QJ.entry_call caller f args b ls rt ->
evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f ||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f ||bool_decide(f=strlit "run_precompile").
Example YbGc:forallb(YaE run_site below)(functions guestAst)=true /\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yi ->(forall a,K a ->transfer_keeps en a) ->
reached prologue en site x ->YJ site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct YbGc as(Closed & Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en
(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite <-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite <-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydf _(@YbP F 3)p Pure u t r(YN _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite <-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+ destruct Enter as(vs & Args & Look & Tick);pose proof(YN _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbP 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+ apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yi ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->
Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YN _ _ C _ _ At)as Cx.
assert(b=YNp)as -> by(rewrite(Qcr.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in *;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yi ->
(forall p,reached YkG entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok YkG entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]YkG entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qcr.entry_body x _ _ _ _ _(YN _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End Qcem.

Module QczP.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qbq Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq.
Import Qaz Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qov Qbo Qv1 QdM.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QSu QS8 QSv QVv QMx Quw Qas Qdd Qj7.
Import QbF QaD QbK QC6 Qcn QTf QIs QWM Qof.
Import QWN QWO QWC QWP Qiv QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD QeH.
Import QY QT QU Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import QZ Qap Qbg QaE Qaj Qvz Qnl Qj9 QQ Qab QFb Qai.
Import QJ Qac QIz Qaa QmP QN QkW QdY QG Qad Qbl Qae Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV Qb9.
Import QNS Qaf Qgg QBe Qmh QQG Qa2 Qmn Qao Qi8 QjK Qak.
Import QaJ QaF Qa3 Qsh Qw4 QE0 QIQ Qaw QkT QbZ.

Import QDc QXh QX8 Qlk QnK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation YkG:=(Yh guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdc QdW Qag Qaf Qao QJ QN Qam.

Import QN3 QamD Qawg Qalo Qa6s QgZ Qaq6 Qbv Qbi Qbz.
Local Opaque evaluate Yi guestAst.
Import Qbyf QlK QkG QaV Qaq6 Qbv Qbe Qag.
Local Opaque evaluate Yi guestAst.
Import Qcem QOR QakG Qax5 QtL QZ4 QXv QeD.
Import Qam6.
Local Opaque evaluate Yi guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YkG entry ->late_run lower YkG entry ->
YD entry child ->YG child ->Yj entry child 112=panSem.Word msg ->
scratchStart<=w2n cr ->w2n cr+104<=w2n child ->YxK entry child cr msg ->
reached YkG entry prologue en ->Yl en=Yl entry ->
forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(YkG,entry)))).
{ destruct(evaluate(YkG,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(YYs input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YD en child)by(change(YD(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgE en child(cr+n2w 103)%w).
{ apply(YtZ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YJ site(strlit "emit_transfer_log")args ->YgE x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtZ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YYA input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YbEY input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfJ z YkG entry /\reached YkG entry prologue p /\Yl p=Yl entry /\
scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\YdS(w2n cr)(globals entry) /\YgE entry child(cr+n2w 103)%w /\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfJ z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfJ z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfJ z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & Lo & Gap & Cut & Link & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=YkG)by(rewrite(Qcr.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0 & fp & sp & (_ & Fp & Sp) & Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & _ & Low0 & _).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:YpE op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YFz op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybo op m 120)Open)as Length.
destruct(Ycnq op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room
(Ybo op m 120)Length(Ybo op m 40)(Ybo op m 48)Open)as(c1 & _ & Same & _ & _ & _ & G64 & _).
injection Same as <-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybo op m 40);unfold Yj;now rewrite Me.
- intros(i & I & Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YD;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+ apply(YtZ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+ unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YfJ z ->late_run lower YfJ z ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiE z(strlit "csnap"::Yfw) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
Y7 z ->Ybd z ->YG ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->
Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->
Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok YfJ z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G) (entry & cr & Re & Rp & Ep & Lo & Gap & Cut & Order & Fresh & G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbN _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybu op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeb z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch & Te & J).
assert(Pass:Yb1 z p bs tx msg fence first).
{ exact(YeA z op p _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Yds cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKn cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5e key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yeb p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yx _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite <-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite <-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgF p entry);[intros Ow;apply YgR;exact(eq_sym Ep)|exact(YgF z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)
ltac:(unfold YD;rewrite <-Eg;exact Act)Fc ltac:(unfold Yj;rewrite <-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in *;lia);lia.
Qed.
End Pins.
End QczP.

Module QczQ.
Import byte.
Import QjY QTC QS3 Qiw Qag Qsv QQS QHw QxE Qy1 QQi.
Import Qis QaW Qqw Qd1 Qax Qbr Qbe QJn Qfm QJu.
Import QTX QNR Qht Qau QaU Qba Qzu Qb4 Qbk QaV.
Import Qa6 Qc8 Qd7 QdW QB0 Qs2 QS4 QaR Qaq Qaz.
Import Qby QoC Ql0 Qar Qnt QSL QMg QU2 QSG.
Import QQV QcK QcW QiP QgB QoL QiX Qj4 QxG Qko QyW.
Import QVc Qbo Qv1 QdM QSu QS8 QSv QVv QMx Quw.
Import Qas Qdd Qj7 QbF QaD QbK QC6 Qcn QTf QIs.
Import QWM Qof QWN QWO QWC QWP Qiv QaT Qwy.
Import QQU QSn Qbs QXq QV3 Qah Qcr Qc5 QyV QNS.
Import Qaf Qmh Qa2 Qmn Qao QaJ QaF Qa3 Qsh Qw4 QE0 QIQ.
Import Qaw QDc QX8 Qlk QnK Q8a Qqi Qkw QRm Q8G.
Import Qsy QaM QcQ MessageFields Qat Qbq Qa8 QeK Qa7 Qay QaH Qpu Qgb.
Import Qak Qa0.
Import asm.
Import Classical.
Import HostMemory.
Import QPY QhC QzY QVd QEr QWL QSX QRK QFO QeD Qb9.
Import QeH QY Qke QU1 QMa QKT QUV QXR QAZ Qb8 Qan QaK.
Import Qbg QaE Qaj Qvz Qnl Qj9 QbZ Qab QFb Qai QJ Qac.
Import QIz Qaa QmP QkW QdY QG Qad Qbl Qae.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QXh Qn9 Ql4 Qj3 QaP QkI QtN QnL.
Import QjK Qi8 QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks.
Import Qov QRE QQG QoB QkT QN3.

Import QsY Qqs QO9 Qri QKj QxT QBe Qgg Qks Qov QRE QQG QoB QkT.
Import Qaap.
Import QbIv QbjV Qbw4 Qbyt QN3 QLX Qbyf Qcem QczP.
Import Qam6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Qsy.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach Ybm s c x ->YJ c(strlit "start_child")a ->
exists v,reached Ybm s message_site v /\lreach message_site v c x /\YAr call_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root Ybm s)as Root;rewrite begin_generic_shape in L;change(reached Ybm s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YDS(Dec(strlit "msg")One(Ya7(strlit "ev")112)YaAN)))s)in Root.
destruct(Yl1 _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in *.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Yew _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaM2 y0 y ev empty Code Local Ev Empty Clear)as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yl1 _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qid.YPI _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in *.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya7(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YTe(snd Yw8))u c x)in L3.
destruct(Yew _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(Yg5 _ _ _ _ _ _ Bad Here N1)|].
destruct(YblD _ _ Guard)as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybm s(snd Yw8)u)in Dr;rewrite S1 in L4,Dr.
destruct(Yl1 _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=Yi)by exact(YN _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=Yi)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YDS=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybl key YDS Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->YG ev ->
lreach message_site v c x ->YJ c(strlit "start_child")a ->
forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->
exists m,Ya x(strlit "cm")m /\Yj x m 40=panSem.Word g0 /\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qsy.child_msg_site,Ybm in L;rewrite YapU in L.
destruct(Yhi _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(YIp(dec_clock v)vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(YOX en t fp sp val(proj1 M)Sp Fp Ord Body)as(m & -> & Low & High & Globals).
unfold launch_tail in Tail.
destruct(Yew _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(Yg5(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YcQT v vs ls rt g0 G0 Args Fn)as G1.
pose proof(YdXE v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as <-.
destruct(Ycja en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1 & [= <-] & C40 & _).
pose proof Typed as(_ & _ & _ & _ & tr & st & ds & Tr & _).
destruct(YdmY en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2 & [= <-] & C96 & _).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfJ(YjA e) ->pairs_ok YfJ(YjA e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxl _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Ya9K e K))in Run;injection Run as <-.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybm g YfJ z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfJ z) ->
pairs_ok Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2 & Rv2 & Lv2 & Slots2 & Gv2 & _).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' & Cm' & C40 & C96).
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as <-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Rv(YbQ _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjA e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjA e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjA e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjA;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply YLw;rewrite <-(proj2 Mx);exact Dm0. }
unfold YbK;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YaxE g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold Yay3;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybm g ->late_run lower Ybm g ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
Ybd g ->Y7 g ->YG ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Yds cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ybu g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->
Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->
Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->
pairs_ok Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbN _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr
(YgF g z _ _ _ _ _ sender Pass Sender)(YgF g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QczQ.
