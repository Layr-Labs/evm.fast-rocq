From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0017 ProofBatch0155 ProofBatch0011 ProofBatch0060 ProofBatch0042 ProofBatch0158 ProofBatch0174 ProofBatch0139 ProofBatch0003 ProofBatch0013 ProofBatch0021 ProofBatch0005 ProofBatch0029 ProofBatch0047 ProofBatch0002 ProofBatch0012 ProofBatch0032 ProofBatch0039 ProofBatch0031 ProofBatch0001 ProofBatch0040 ProofBatch0035 ProofBatch0049 ProofBatch0028 ProofBatch0044 ProofBatch0037 ProofBatch0023 ProofBatch0034 ProofBatch0036 ProofBatch0043 ProofBatch0076 ProofBatch0080 ProofBatch0114 ProofBatch0104 ProofBatch0079 ProofBatch0054 ProofBatch0051 ProofBatch0085 ProofBatch0067 ProofBatch0007 ProofBatch0112 ProofBatch0105 ProofBatch0093 ProofBatch0078 ProofBatch0062 ProofBatch0137 ProofBatch0072 ProofBatch0134 ProofBatch0115 ProofBatch0126 ProofBatch0130 ProofBatch0111 ProofBatch0068 ProofBatch0057 ProofBatch0069 ProofBatch0074 ProofBatch0138 ProofBatch0150 ProofBatch0103 ProofBatch0020 ProofBatch0073 ProofBatch0077 ProofBatch0063 ProofBatch0055 ProofBatch0065 ProofBatch0120 ProofBatch0131 ProofBatch0129 ProofBatch0125 ProofBatch0070 ProofBatch0075 ProofBatch0113 ProofBatch0052 ProofBatch0024 ProofBatch0046 ProofBatch0095 ProofBatch0090 ProofBatch0056 ProofBatch0053 ProofBatch0071 ProofBatch0038 ProofBatch0018 ProofBatch0025 ProofBatch0050 ProofBatch0022 ProofBatch0026 ProofBatch0061 ProofBatch0045 ProofBatch0091 ProofBatch0132 ProofBatch0089 ProofBatch0041 ProofBatch0140 ProofBatch0118 ProofBatch0059 ProofBatch0119 ProofBatch0082 ProofBatch0081 ProofBatch0096 ProofBatch0102 ProofBatch0088 ProofBatch0098 ProofBatch0092 ProofBatch0127 ProofBatch0124 ProofBatch0097 ProofBatch0116 ProofBatch0133 ProofBatch0106 ProofBatch0087 ProofBatch0135 ProofBatch0142 ProofBatch0094 ProofBatch0141 ProofBatch0152 ProofBatch0009 ProofBatch0153 ProofBatch0083 ProofBatch0066 ProofBatch0058 ProofBatch0030 ProofBatch0148 ProofBatch0064 ProofBatch0156 ProofBatch0019 ProofBatch0173 ProofBatch0171 ProofBatch0008 ProofBatch0151 ProofBatch0165 ProofBatch0157 ProofBatch0015 ProofBatch0172 ProofBatch0161 ProofBatch0162 ProofBatch0160 ProofBatch0163 ProofBatch0033 ProofBatch0159 ProofBatch0170 ProofBatch0144 ProofBatch0146 ProofBatch0117 ProofBatch0169 ProofBatch0084 ProofBatch0099 ProofBatch0086 ProofBatch0101 ProofBatch0128 ProofBatch0100 ProofBatch0122 ProofBatch0121 ProofBatch0147 ProofBatch0109 ProofBatch0136 ProofBatch0164.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Stdlib Require Lia Classical_Prop Relations ZArith List.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From InitE Require Parameters.
Module Qdvn.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 QdIr QzD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work Y4K.
Import QdJ6 QX6 Qlk QagB QdKR QDv QdKS QdKV QdPB Qdvm Qcq8 Qcpx Qay Qcpw Qcq1.
Theorem one_block_row {F}(s:state 64 F)hp out st pad front data i:YRT s hp out st pad front ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ysl front out(YvE s data i+n2w 8)%w ->QcT.YbM s bloom_log_row 21410000000000.
Proof.
intros Setup P I Safe;pose proof(proj1 Setup)as M;rewrite whole_row.
set(k:=declaration_work Yki1(1+(21400000000000+4))).
assert(B:QcT.YbM s(Dec(strlit "log")One Ykhy(Seq Ykhz Yki1))
(declaration_work bloom_log_row(1+(1000000+k)))).
{ rewrite whole_row;apply YWn;intros v V.
apply Yzq;[intros r t j;apply(Yki2 F);exact M|].
intros u Run;pose proof(YQ _ _ _ _ Run M)as Mu.
unfold k;apply YWn;intros n N z[= <-].
pose proof(Yj9t s data i v P I V)as ->.
set(row:=YvE s data i)in*;set(b:=set_var(strlit "log")(ValWord row)s)in*.
assert(Sb:YRT b hp out st pad front).
{ destruct Setup as(Ms&O&Rest);split;[exact Ms|split;[|exact Rest]].
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O. }
pose proof(proj1(Yl08 b u hp out st pad front Sb Run))as Su.
assert(L:Ya u(strlit "log")row).
{ destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&t&Args&Look&Exec&_& ->).
unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply Yzq.
- apply(block_topic_walk _ hp out st pad front row);[| | |exact Safe].
+destruct Su as(M1&O&Rest);split;[exact M1|split;[|exact Rest]].
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
+unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact L.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(B r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdvn.
Module Qdvo.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdPA Qdvn.
Definition block_row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=YRT s hp out st pad front/\ Yl05 s logs(Ysl front out) /\
Ynl s logs=n/\ Ya s(strlit "p")(YoI s logs) /\
Ya s(strlit "n")(n2w n) /\ exists i,i<=n/\Ya s(strlit "i")(n2w i) /\fuel=n-i.
Lemma block_rows_work {F}(s:state 64 F)hp out st pad front logs n:block_row_inv s hp out st pad front logs n n ->QcT.YbM s rows(YI rows+(YI rows+21410000000000)*n).
Proof.
intros Init r t k E Good W.
eapply(Ynt YI(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n")))row(fun s fuel=>block_row_inv s hp out st pad front logs n fuel)21410000000000);
[|exact Init|exact E|exact Good|exact W].
intros x fuel flag res u(Setup&Layout&Len&P&Nn&i&Le&I& ->)G NZ Live B Ok.
pose proof Layout as(D&C&Bounds&Cells);rewrite Len in Bounds,Cells;pose proof Bounds as Lim.
pose proof(Yeko x(Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n)I Nn)as Guard.
rewrite Yekm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as<-;contradiction].
split.
- intros h Work;exact(one_block_row(dec_clock x)hp out st pad front(YoI x logs)i Setup P I(proj2(Cells i L))res u h B Ok Work).
- destruct res as[v|];[pose proof(YfT row eq_refl _ _ _ B)as Fl;destruct v;try lia;contradiction|].
destruct(YkiD(dec_clock x)u hp out st pad front Setup B)as(Su&Keep).
pose proof(Yl06 x u logs _ Layout Keep)as LayoutU.
assert(Cn:Ynl u logs=Ynl x logs)by(unfold Ynl,Qby.Yaa;rewrite Keep by exact C;reflexivity).
assert(Cp:YoI u logs=YoI x logs)by(unfold YoI,Qby.Yaa;rewrite Keep by exact D;reflexivity).
exists(n-(i+1));split;[lia|].
unfold block_row_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold Ya;rewrite(Ybi(strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybi(strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|reflexivity]].
pose proof(YhO(strlit "i")row 1 eq_refl(dec_clock x)(n2w i)I)as Next.
rewrite B in Next;rewrite<-word_add_n2w;exact Next.
Qed.
End Qdvo.
Module Qdvp.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import QdKV Qec QdKW QbR Qjn QaO QdP Qds Qat QaE.
Local Abbreviation row:=QagB.bloom_log_row.
Local Abbreviation rows:=QagB.bloom_rows.
Import QdKX QDv QcT QlK Qw9 QI6 QdIr QdJ6 Qgt QdPA Qdvo QdKY.
Theorem priced_short_bloom {F}(s:state 64 F)hp out st pad front logs:YRT s hp out st pad front ->Ya s(strlit "logs")logs ->Yl05 s logs(Ysl front out) ->Ynl s logs<=8388608 ->QcT.YbM s(Yi guestFn_logs_bloom)180000000000000000000.
Proof.
intros Setup Logs Data Count;pose proof Setup as(M&O&H&S&Hi&Cap&Fit).
set(cost:=180000000000000000000-2000000).
assert(Q:QcT.YbM s(Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply Yzq;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&Keep).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Lu:Ya u(strlit "logs")logs)by(unfold Ya;rewrite L;exact Logs).
assert(Layout:Yl05 u logs(Ysl front out)).
{ refine(Yl06 s u _ _ Data _);intros a(_& [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
assert(Small:Ynl u logs<=8388608).
{ assert(Q:memory u(logs+n2w 8)%w=memory s(logs+n2w 8)%w).
{ destruct Data as(_& (_& [Lo|Lo]) &_);apply Keep;[left;exact Lo|right;lia]. }
unfold Ynl,Qby.Yaa in Count|-*;rewrite Q;exact Count. }
apply YWn;intros n Nv p Pv i[= <-].
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe u _ _(n2w 8)Lu)(Qby.loaded_word _ _)Nv)as NE.
set(d:=set_var(strlit "n")n u)in*.
assert(Ld:Ya d(strlit "logs")logs)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(Qb8t.loaded_word _ _ _ _ _(Ybe d _ _(n2w 0)Ld)(Qby.loaded_word _ _)Pv)as PE.
change(p=ValWord(YoI u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(YoI u logs))d)).
assert(Init:block_row_inv head hp out st pad front logs(Ynl u logs)(Ynl u logs)).
{ assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact H).
assert(Su:Yb5 u st pad front)by(unfold Yb5;rewrite G;exact S).
unfold block_row_inv;split.
- split;[exact Mu|split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ynl;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia]]. }
apply(Yzq rows(panLang.Return(Const(n2w 0)))head cost 2).
- intros r t j E Good W;pose proof(block_rows_work _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
change(YI rows)with 4 in B;pose proof(proj1(proj2(proj2 Layout)))as Lim;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(YQ _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _(Q r t j E Good W)_);vm_compute;discriminate.
Qed.
End Qdvp.
Module Qdvq.
Import Qb8x Q4n QHn Q1x Qac QCs.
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
Import QbA QcI QHn QbP QeE Qar QA8 QT Qag QcQ QbF QboE QQ Qc8i Qaf QJ QBn QjH QG Qc4p Qaz Qvx Qu4 QsT QsS QaD0 Qea Q3c Q6v Qc8R Qpp Qpr QrI Qae Q2t Qa3 Q4n QchG QchH QaA Qad Qyc Qc3w QwU QSb Q3i Q2G Q29 Qvm Qls Qmm QU8 QUt QX2 Q99 QK0 Qvv QMJ Qbd QMV Qa9 QAx QWM QN QSh QboF QaQ Qcj Qb9 Qc8j QYk QEI QzK QyD Qyz Q97 Qd8 QeJ QaR Qas Qdh QE4 Qtz QcoZ Qcof QcoS Qcog Qcor Qcon Qtt Qcop QRp Qcot Q1C QdAw QdAx QdAy QdB8 QdAq QOr QMo Qsj QfO Qkm QAM QDu Qdo QBa QDd Qxf QY QZ Qaq.
Import HostMemory.
Import QQt QQl QYx QPo Qpr Qxq QpA QOG QC8 QrI QBN QXh QVU QBn QE4 Qyc QOS Qby QWr QYm QYn QzK QEI QMo QXV Qpf QMP Qxf QsD Qd6 Qfm QDu Qr4 QzL QuM QzW QBH QyD QsS.
Import QN5 QVJ QW7 QjH QtL QeJ.
Import QHB QWZ QXL QWi QWB QYZ QVK QSQ QS2 QWz QUp QVT QaA QTT QHn QXU QA8 QbF QIM Qx2 QCs Qyz Qa6 QmA QGx QYc QHg Qvx Qu4 QsT QwU QdX QSi QLZ QNc QVW QZn Qfo QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o Q1m Q6v.
Import QAM Q8p.
Import QMV Qdo.
Import Q9y Q9x QSh.
Import QAx Qu6 QIk QaR Q9z Q5l Q3E Qij Q9G Q2t Qcge Qcgg QWP QMH Q99 QK0 Qkm QcnX Qb8x Qcni Qcnd QchI QchH QTH QYo QPm Qc8y Qcan QfG Q4n.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh Q1l Q1Q Q2p Q25 QG8 QOT QOl Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN.
Import Qbc Qaz.
Import Qbv QaZ QaT Qaj Qav QaB.
Import Qb7 QgG.
Import Qcz.
Import QKB QeH QHq.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF QaP Qud QT Qag QU Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay QDP Qas Qaq Qdc QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA Qcm Qbs Qjg Qad Qne QvP QpD QaS Qco QCJ QuR Q1N Q12 QlU Qbi Q0P Qez QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy QfO Qls QnM QdW Qfd Qig Qea Q15 Qgr QQu QRj Q1B QYz Q4m QtJ Q4C Qjs QwC QcI QnF Qk4 Qep Qa3 Qib.
Import QOp QS0 Qc2n Qc2b Qon Qf0 QagG Qc2c Qd8 Qbq Qca QoY Qn7 QXg Qm0.
Import Qcnf QcoV QcoT QcoU.
Import QcoY Qcoa Qcoc Qcod Qcob QcoX QUC QPp QFR QVV Qcoe Q3c QchM Qcnj QchK QUt QU8 Qvv QchT QBG Qpp QaI QMJ Q3e QYk Qcog Qcoi Qcoh Qcok Qcom Q3Q Q3r QcTq QeT QQH Qr7 QgT Qb8w Qcon QcoS Qcof QcoZ Qtz Qcmv QS3 QBE Qq2 Qsj QSb Q3i QrD Q97 QO2 Q1x Qb1 QNT Q2G Qce1 QX2 Qvm Qc8j Q29 Qqw Q80 QfM Qb9 Qcj Qnp.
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
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import QCJ QcZ0 QYl QbA Qab QdW QbP.
Local Opaque evaluate guestAst.
Import QCJ QeT QeE QA6 QQ Qad Qtz Q2Y QcoR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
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
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev.
Local Opaque evaluate Yh guestAst.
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
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QU QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QdD Qcz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QaN QcmM QcmK QcF Qn7 QfM QeI QdC QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH Qea QgH Qad QnS QiI Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI.
Import Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Qcpt QcqT Q8B Qa0 QPt Qcd QaV QcmS QaN Qkg.
Import Q8B QcqU QcqZ QbA8 Qsq QaH QLv Qf7 Qdx Qac QcuL QcuM QcuN Qav QcuO QgF Qn0 QlS Qv1 Qzs QzA Qu3 QUD QcN QaA QmA Qby Qa9 QN Qfo Qcm QcuQ Qbs QeE QbF QsD Qd6 Q6D QKD QuM Qc4w QLH QZO QcuU QJM QcuV QcuW QcuX Qcux QwU QsT Qb32 QiG Qys QaR Qm0 Qae Qbh QkB Q75 QaI Qas Qb33 QbP QeJ QtL Qhz QiL QBG QjH Qpr QrI QK9 QRS Qcrb QcpR Q82 Qcqu Qea QaW QaQ Qu4 Qcd Qan Qcqq Qcqt Qkj Qbf Qa4 Q1w Qcmb QR6 Qca Qib QaM Qcmt QchD QK0 Qcmc Qcms Q1x Qls Qcmu QnM Qmm Qbg Qam Qab QFZ QTH Qu6 QIk QZ QfJ QTm Qcmv QfM Qah QQ QRJ QRt QQb QaV QpT QgK Qvm QcnU QcnV QQm Qtz Qdo Qsj QYo QcnS QOr QMo QfO Qkm QAM QDu QBa QDd Qxf QY Qaq.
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
Import QaA QcI Qpp QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QsS Qck QbN QEI Qae Qea QdX QE4 QOt QIW QJz QaT Qax QBT QaX Qb5k.
Import extra.
Import QYx Qxq Qnp QwL Qj7 QdW QpA QOG QC8 QBN QXh QVU QBn QOS Qby QSi QWr QYm QYn Qa3 Qcj QMJ QVW QXV Qij QWz QB8 Qdh Qb9 QkB QN5 QrD QVJ QW7 Qd8 QtL QeJ Qep QcF Qm0 QEE QbA QwC Qfd Qhz QkS QFR QHB QWZ QXL QWi QWB QUC QYZ QVK QSQ Qfo QS2 QUp QVT QTT QHn QXU QYc QNc Qbd Qbq QaQ QaI QYe QYf QWQ QYK QXy QZf QXN QZx QZM QXO Q0o QZn Qbh Q1m Q7K QdD QXz QR5 Qu2 Qj6 QfM Qr4 Qyb QayA QnD Qag Qbj QbE Qaf Qaa QaR QNU QSb Q6D QchA QiI Qkm QFZ Qsj Qtz Q3c QdC QgT QeI QcpL Qac QJM.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QNU QKD Qcrb QcpR QXz QFZ Qae Qcu7 Q82 QED Qan Qcd Qcqq Qcqt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y.
Open Scope N_scope.
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz QCN Qcrj QGm QZO Qv1 Qcrl.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM QcuK Qcuy Qcux QcuW QcuX QcuI Q7G QcuT QcuH Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt QbN Qkm.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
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
Import QCN Qu3 QzA Qv1 Qzs Qcv2 QcuP QeT QcI Qdo QO2 Qb7 QLL QoY.
Open Scope N_scope.
Import Qur Qfx QeS Qev Qcv3 QcvH QW9 Qj6 Qtt QRp Q1C Qcn QND Qcb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcvI QCN Qu3 QZN Qcv3 QcpJ QUN Qj6 QQn QUW QNx QceE Qdp Qlg QTZ QoO QN6 QeE Qcb QMy QcHL Qc5Z Qur Qu2 Qtt Qdw Qex QaT Qca Qab QQ.
Import QbN Qck Qjw QE3 QgV Q1e QUK Qew Q0S QB8 QyY QMm Qvj Q0i Q1g QTx Q1h QOE Qhz QXK Q1k QdR QA7 Qf6 QcK QwT QoX QRX Qb3 QiS Qeb QJR QsV QnK QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn QX8 QZq QY9 Qxz QLz Q0T QvJ Qah QT7 QE2 Q0D QXQ QkB QDK QU3 QWo Qgs QfD Qha Qg3 QaN Qeu QcG Qe6 Qfk Qc1 Qdq Qbr QdJ Qdx Qc4 ProtectedGlobal Qf3 QbC QbE QfC Qak Qbz Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qao QbL QcU QeB Qd4 Qdn Qc6 QeK QcC Qem Qaw Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn Qau QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM Qhp Qgz QhY Qb2 QhR Qhh QhV Qhc QhX QhZ QhP Qfx QhL QfA Qff QeS Qev Qf0 Qdy QfV Qh3 Qkn QfX Qcs QdA Qj5 Qk2 Qbb QgJ QkS Qoh QPp Q1l Q1Q Q2p Q25 QG8 Qpp QOT QOl Qnp Qmm QLD QEE Qzn QtD Qj7 QbP Qf7 Q2X QaC QcD QaO QbI QaG Qg1 Qfs Qdd QaL Qbf Qlj QgO QgM QfZ QlG QmD QmE Qjf QfU QcQ Qdi QdO QlI Qiw Qjm Qgj QiU QhS QfF QmC Qip Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF QBD Qlh QzZ QsX QwL Q22 QiN QQH.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 QPC QY3 Q0Q QeQ QjS Qbh Qdu QYy Qvv Qcj QfO Qm0 Qls QnM QdW Qfd Qig Qd8 Qb9 Qea Q15 Qgr QQu QRj Q1B QVV QgT QPp QQH QFR QYz Q3r Q3Q Q4m QBE QtJ Q4C QrD Qjs QwC QeT QcI QnF Qk4 Qep Qa3 Qq2 Qib QS3 Qcp0 Qcp1 QaD Qcq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax QwI QiB Qcow Qcox QGG.
Import QRp QdD Qca QOc Qmw QjR Qc2 QD3 QvV Qud QGR Qq9 Qvi Qtt Q2Y Qcot.
Open Scope N_scope.
Local Opaque Yh guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdh QbP Qjs QdW Qd8 QmQ Qq2 Qib Qcq QOc QEU Qmw QJ Qae QZ Qav QaM Qai Qac Qem QaL Qan QQ QG QN QT Qaf Qab Qcw Qad Qau Qdu Qag Qbv Qd7 QaS Qru Qk2 QNh Qaz Qj7 QbL Qco QfE Qfl QrD Qu3 Qcn Qc6 QfJ Qc0 Qw1 QeH QeE QiG Qb2 Qfx Q44 QMu QMt Qqt.
Open Scope N_scope.
Import Qaq Qak QY Qca QOp QS0 Q0U QcV QL6 QiB QwI Qkj QA0 Q2i Qru Qk2 Qon Q2h QbA Qa3 Qas Qk4 QnF Qbs QIZ QaQ Qa9 Qbd Qep QbP Q2r Qbq Qcj Qb9 Qd8 Qzj QF5 QGH Q3k QgF Qlo Qf7.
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
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj.
Import QJy QbC Qcl QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc QYW QWj QQS QtX Qf7 QRb QsU QVg QX1 QTd Qzm QYu QYP QPN QaH Qde QZr QaC Qqo QxG Qa0 QbJ QPt Qds QcX Qax Qbw Q0d Q2n QGH QLv QaP QYJ QYt QWk Q2R Qkg.
Import QNI QX9 Q0y QD6 Q0b Qkj Qbp ProtectedGlobal Qa2 Qbr Q17 Q2C Qbg Qca.
Import QYb QOg.
Import HostMemory.
Import QZH Qag Q2S Q1A Q3F Qaq Qas QeT QcF Qzj QEv Q3j Qoh Qq7 QoY QD6 Q1X QkS.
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
Import Qcuy QcuU Qu3 QzA QeE Qf7 QlA QcuK QcuH QcvL QCN QJM Qj6 Qu2 QUN QKD Qdt.
Import QcvQ QcuW QcvN QcvM QcvK QcvJ QcvI Q7G QcuT Qcv1 Qcv3 Qv1 Qzs Qcv2 Qcop QcuG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QdBA QdB6 QdEu QdF2 QcvR QdEt.
Import Qcuw Qcv1 Qzs Qjs QrD QSE Q0A QO2 QzA Qcr7 QcvJ QdAy QdB7 QdBB QdBC QdBD Qrh Qc2Z Qahb Qne QpV Qp3 Qii Qcot.
Import QN QT QJ Qaf QaN Qeu Qag Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay QQ Qaa Qbz Qda Qf2 Qdg QeG Qbw Qa4 Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QU Qaw Qak QZ Qdl Qc9 QcE QfB QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qgi QaX Q7Z Qgz QeC Qdw Qex Qac Qdp QaYG Qru QPH Qc2 QaM Qai QaV QaYM QaNT QaYd Qmr.
Import QaYf Qq9 Qau Qc2S.
Import Qc2m.
Import Qc2o QaZJ Qc2k Qc2g QaZL Qhh QaXz Qae Qbc Qd7 Qc2l Qc2j.
Import Qaah QcJ QaC Q0C Qc2W Qon QGG Qc2T Qc2Y Qc2X Qc2c Qc2q Qan QY QfR Qi3 QcG Qvi Qc2p Qcq.
Import Qlg Qds Qfc Qasc QaB QOp Q9w Qob QaD QND QwI Qc2x Qc2n Qc2b Qj6 QcuG Q1C Qcov QRp Qcou Qdt QBL QdEm QdEl QW9 Qfy Qgo Qbi QaT QdEn QdEo QdGL Qcon QBE Qq2 Qb2 QqW Qjg QuA Qcoo.
Import Qdh Qgf QfM QbT QeE QCi Qc2w Qc2a Qc2r QaYY Qc2s Qca QcHE QayA QOh QdD QaZ Qcz Qcoq QYz QvP QeT QcTJ Qmm Qls QcSf QjR Qcj Qcu QS3 Qtt Qtz Q2Y Qc2v QcTl Qdo Qsj QcU1 QcU2 QcTv Qcos.
Import QdB9 Qcor QcoS QdP0 QdP1 QdP2 QdP3 QdP4 QdP5 QdP6.
Local Opaque evaluate Yh guestAst.
Import QaZA Qaw QaiD.
Import QdEt QdEu SiteTracker Qafq QbW Qq9.
Import Qag0 QQx QaO6 QafJ QI3 Qbi QaT Qjv Qvp QrW Qet QdFB Qch QaS.
Import QdP7 QdP8 QQX QanR QjO QbU QOt Qax Qc1 Qeu Qc4 Qdx QcG.
Import QarI QOf.
Import Qaf Qcg QbE Qbz QkA QDn QgC Qxc Qa1 QaF Qcv Qiq Qap Qbx Qcc QaX QoN Qlp QcIG Qct.
Import QZp QXI Qr5 Qael Qaeu Qao QU Qac Qaep Qaex Qaey QBS Qaf0 Qaf2.
Import Qaet QafK QafO.
Import QahU Qrr QGO Qi0 QnJ QAP QaJU.
Import QaMv QaMx Qav Qc8 Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc.
Import QVP Qakj Qh4 Qjc Qyu Qai QaK QbG QgS QbV Qeh Qa8 QQ QG QT QN QJ Qaj Qjd Qjj Qia Qch QqB QXs Q7H Q8v QAJ Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet Qb2.
Import Qw7 Qrk QAF QMR Qju Qagy QahP QahO Qagn QafJ Qmx Qaeh Qaei Qaf1.
Import Qv5 Qek Qel QHj Qe4 Qim Qke IRBackCapBuilderShift QaM QuC Qaa SiteTracker QahS QagC QagD QdP9 QdvA.
Import Qcq8 Qcpx Qcpw Qcd QdKV QdPA QdPH QdPM QdPN QaE Qat.
Local Opaque evaluate Yh guestAst source_work.
 
Import Qdvp.
Definition bloom_price:N:=180000000000000000000.
Lemma bloom_lookup:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)).
Proof. vm_compute;reflexivity. Qed.
Example no_bloom_table:forallb(fun d:funname*(list(varname*shape)*(prog 64*shape))=>negb(YDP(fst(snd(snd d)))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh.
Lemma no_bloom_body f ps p sh:FLOOKUP Yh f=Some(ps,(p,sh)) ->YDP p=false.
Proof.
intro D;unfold Yh in D;pose proof no_bloom_table as T.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E);cbn[fst snd]in T.
now apply Bool.negb_true_iff in T.
Qed.
Local Opaque Yh.
 
Definition at_call(s:S)(p:prog 64)(u:S):=(p=Yy4/\u=s) \/exists ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt/\u=set_locals ls(dec_clock s).
Definition bloom_only(f:mlstring):option N:=if bool_decide(f=strlit "logs_bloom")then Some bloom_price else None.
Definition bloom_call_price:N:=YI Yy4+bloom_price.
Lemma call_quote:QbM.normal_quote_using(fun _ _=>None)bloom_only Yy4=Some bloom_call_price.
Proof. vm_compute;reflexivity. Qed.
Lemma bloom_call_work(s:S):
(forall p ls rt,QJ.entry_call s(strlit "logs_bloom")[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"]p ls rt ->QcT.YbM(set_locals ls(dec_clock s))p bloom_price) ->mapped s ->QcT.YbM s Yy4 bloom_call_price.
Proof.
intros Body M r t k E Ok W.
refine(QJ.YaN4(at_call s)YDP _(fun _ _=>None)bloom_only _ Yy4 bloom_call_price _ call_quote s r t k(or_introl(conj eq_refl eq_refl))M E Ok W).
- intros p u q v Safe _[(-> & ->)|(ls&rt&En& ->)]Step.
+right;unfold Yy4,discard in Step;inversion Step;subst;do 2 eexists;split;[eassumption|reflexivity].
+exfalso;destruct En as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof bloom_lookup as Fn.
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
clear -Safe;vm_compute in Safe;discriminate Safe.
- intros f ps p sh n D Q u r1 t1 k1 V Mu E1 Ok1 W1;unfold bloom_only in Q;destruct(bool_decide(f=strlit "logs_bloom"));[injection Q as<-|discriminate Q].
destruct V as[(-> & ->)|(ls&rt&En& ->)].
+exfalso.
pose proof(no_bloom_body f ps Yy4 sh D)as X;clear -X;vm_compute in X;discriminate X.
+exact(Body p ls rt En r1 t1 k1 E1 Ok1 W1).
- split;[vm_compute;reflexivity|exact I].
Qed.
Lemma loaded_value(s:S)addr p w v:eval s addr=Some(ValWord p) ->memory s p=panSem.Word w ->eval s(panLang.Load One addr)=Some v ->v=ValWord w.
Proof.
intros A R E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
rewrite R in E;injection E as<-;reflexivity.
Qed.
Example call_not_later:forallb(fun p=>negb(YDP p))(Qci.subs withdrawal_root_allocation)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma layout_order(t:S)raw safe:Ykzl t raw safe ->Yl05 t raw safe.
Proof.
intros(A&B&C&R);split;[exact A|split;[exact B|split;[exact C|]]].
intros i I;cbv zeta;rewrite(N.mul_comm i 8);exact(R i I).
Qed.
 
Theorem bloom_call_entry(start e s:S)he bo raw data m cap:mapped start ->base_addr start=n2w 2701131776 ->reached QG.entry_call start YBd e ->reached QG.entry_call start Yy4 s ->Yo e he ->w2n he<=w2n Yz ->FLOOKUP(globals e)(strlit "bo")=Some(ValWord bo) ->m<=8388608 ->Ykzj e bo raw data m cap ->lreach YBd e Yy4 s ->QcT.YbM s Yy4 bloom_call_price.
Proof.
intros M Base Ae As He Le Bo Small Rows R.
pose proof(path_mapped _ _ _ _ M Ae)as Me;pose proof(path_mapped _ _ _ _ M As)as Ms.
pose proof(YdUk start s Yy4 M Base ltac:(vm_compute;reflexivity)As)as Scratch.
rewrite(proj2(proj2 final_execution_builder_shapes))in R.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ R)as[(Bad&_)|(pc&ls&sh&val&z& (vs&Args&Look&_) &Call&_&Rest)];[discriminate Bad|].
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Me),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 256)val(proj1 Me)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo e p)in Hp;unfold Yo in He,Hp;rewrite He in Hp;injection Hp as<-;specialize(Room Le).
change(w2n(n2w 256:word 64))with 256 in Room.
lazymatch type of Rest with lreach _ ?x _ _=>set(b:=x)in*end.
assert(Sb:s=b).
{ destruct(Qeq.lreach_seq _ _ _ _ _ Rest)as[(Bad&_)|[Left|(w&_&Right)]];[discriminate Bad| |].
- destruct(Qeq.lreach_first _ _ _ _ Left)as[(_&E)|(q&u&E&_)];[exact E|inversion E].
- exfalso;pose proof(Qci.lreach_sub _ _ _ _ Right)as X;pose proof call_not_later as Y;rewrite forallb_forall in Y;specialize(Y _ X);vm_compute in Y;discriminate Y. }
rewrite Sb in*;clear Sb s.
assert(Lb:Ya b(strlit "bloom")he)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Gb:globals b=globals e|+(strlit "heap_ptr",ValWord(Yab he(n2w 256))))by(unfold b;cbn[set_var set_locals globals];exact Gl).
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
match goal with|- QcT.YbM ?x _ _=>set(entry:=x)end.
assert(O:Ya entry(strlit "out")he)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")raw)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hb:Yo entry(Yab he(n2w 256))).
{ change(FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord(Yab he(n2w 256))));rewrite Gb,FLOOKUP_UPDATE;reflexivity. }
assert(Setup:YRT entry(Yab he(n2w 256))he Yc9 Yc8 YG).
{ unfold YRT;split;[exact Ms|split;[exact O|split;[exact Hb|split;[exact Scratch|split;[exact Limit|split;[|exact Room]]]]]].
refine(N.le_trans _ _ _ Le _);apply N.leb_le;vm_compute;reflexivity. }
destruct(Ykzm e entry bo raw data m cap he He Rows(fun a _ _=>eq_trans(eq_refl:memory entry a=memory b a) (f_equal(fun mem=>mem a)Mb)))as(Count&_&Cells).
refine(priced_short_bloom entry _ he _ _ _ raw Setup L(layout_order _ _ _ Cells)_).
rewrite Count.
destruct Rows as(h&_&_&Front& (_&_&Fits&Low&High&Top) &_).
change(w2n Yz)with 2952790016 in Top.
change(w2n YG)with 2701132496 in Front;lia.
Qed.
Definition covered_exit_facts_late d:=covered_starts(fun _ _ s0 k=>Yjg d s0 k ->Ylvd(set_clock k s0)(1+1)).
Theorem covered_bloom_call_late d:2<=d ->covered_exit_facts_late d ->Yjx Yy4 bloom_call_price.
Proof.
intros Two Exits;refine(YkhS d _ _ _).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YkOE(Yav _ _ Yfy Exits)))).
intros input ctxt s0 k(D& (Funds&Output&Next&Steps&Writers&Arrays&Withdrawals&Layout) & (Meter&_) &Exit)Late s r t j As Ms E Ok W.
unfold start_setup in D;cbv zeta in Meter.
set(start:=set_clock k s0)in*.
assert(Roots:Yda1 start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n&Pot&_);exists n;exact Pot).
pose proof(Ye0p input ctxt s0 k D Roots Next)as Records.
destruct(Yhtd input ctxt s0 k D Output Layout Records)as(Sites&Zero).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:YdSZ start).
{ apply(YdY9 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdZy input ctxt s0 k D Sites Entries)as Inputs.
destruct(YgD start M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp QG.entry_call start 0 U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_);destruct(Inside(N.le_0_l _))as((Seeds&_) &_).
destruct(Yl04 start s M As)as(b&last&e&Rb&Tail&Way&Rest).
assert(Ce:1+1<=clock e).
{ pose proof(YkhT d s0 k _ s r t Late As E)as X.
pose proof(evaluate_clock _ _ _ _ E)as Y;pose proof(YaE _ _ _ _(Yac _ _ _ _ Rest))as Z;lia. }
destruct(Ylve input ctxt s0 k 1 b last e D U1 P1 Seeds(Yl0L input ctxt s0 k 1 D U1 P1)Sites Writers Inputs(fun u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp=>Yl0O start u z x y ls v bo arr pl rows n bs c raw stable rcs vs p ls1 rt rv hp M B)
(Exit Late)Rb Tail Way Ce)as(bo&raw&data&m&cap&he&Ae&He&Le&Bo&Small&Rows).
exact(bloom_call_entry start e s he bo raw data m cap M B Ae As He Le Bo Small Rows Rest r t j E Ok W).
Qed.
End Qdvq.
Module Qdvr.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru Qdnr QdtS QdvQ Qdvc.
Definition final_sites:=List.map strlit["build_block_access_list_rlp";"validate_block_access_list_gas_limit";"compute_state_root";"build_mpt_indexed"].
Definition YlwR:N:=Eval vm_compute in match marked_open YlwQ(fun _ _=>None)known_symbol YGh with Some(n,_)=>n|None=>0 end.
Print YlwR.
Lemma Ylwf:marked_open YlwQ(fun _ _=>None)known_symbol YGh=Some(YlwR,final_sites).
Proof. vm_compute;reflexivity. Qed.
Theorem YlwS cost:region_quote YlwQ silent(known_env cost)YGh=Some(open_value cost(YlwR,final_sites)).
Proof.
refine(marked_correct _ _ _ _ _ _ _ _ _ _ Ylwf).
- intros g b t H;discriminate H.
- intro f;unfold known_symbol,known_env;destruct(existsb _ _);[apply named_quote|apply YamC].
Qed.
End Qdvr.
Module Qdvs.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yh guestAst.
Import QdKL Qdv1 QEU Qdv2.
Definition row_bytes:=28368.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start YdB st ->evaluate(YdB,st)=(None,u) ->sourceBase<=YQW st/\YQW st+row_bytes<=YQW u<=w2n Yz.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ykgf start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yo st h)in Ph.
destruct(YaL YI YdB st)as(k&W).
destruct(Yahd st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yy snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
assert(Pd:YaK decode h fp sp)by(unfold YaK;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Ycrl decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YkZ2 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ykgi _ _ Ph),(Ykgi _ _ Hu);split;[exact Low|change(w2n h1+27968<=w2n h3<=w2n Yz)in Grow3;unfold row_bytes;lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yz-N.max sourceBase(YQW s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YQW s ->YQW s+row_bytes<=YQW u<=w2n Yz ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yz)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YQW u)1 28368)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qdvs.
Module Qdvt.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
 
Definition resumes(r:option(panSem.result 64)):bool:=match r with Some Error|Some TimeOut|Some(FinalFFI _)=>false|_=>true end.
Definition has_heap {F} (s:state 64 F):=exists low,YaJ low(globals s).
Definition floor_ok(p:prog 64):bool:=YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p.
Import QeO.
Section VariableRounds.
Context {F:Type}.
Variable C:N.
Theorem Ylwg root(start:state 64 F)g body(inv:state 64 F ->N ->Prop):
(forall s n v r u,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists price,Yff C(dec_clock s)body price/\
match r with None|Some panSem.Continue=>exists m,m<n/\ inv u m/\ YI(While g body)+price+m<=n|_=>price<=n end) ->forall n s,reached root start(While g body)s ->mapped s ->has_heap s ->inv s n ->Yff C s(While g body) (YI(While g body)+n).
Proof.
intros step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s Re M H I r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(step _ _ _ _ _ Re M H I G Nz ltac:(lia)B nt)as(price&Pay&next).
destruct(YaL YI body(dec_clock s))as[j J].
destruct(Pay _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct next as(m&smaller&next&cost);destruct(YaL YI(While g body)u)as[h Hw];destruct(IH _ smaller u(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)next _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End VariableRounds.
End Qdvt.
Module Qdvu.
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
Import QN QT QU QaC Qaw QQ QaO QaP Qad QaG QZ Qae Qv2 QJ Qaf Qaa QG QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV QcU Qaj Qav Qi3 Qcs QfX QfR Qcn QbW Qam QnD Qab QaL Qcw QfE Qau QaV Qch Qc8 Qfs QdJV QaF5 Qg1 QbR Qbf QaE Qat Qac Qhi Qai QbE Qjb Qah.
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
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4 Qa1 QcS QdKL QdKM Qfg QeO QaS QqO Qau.
Open Scope N_scope.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QkE Qad.
Import Qb2 QaB QdvD QaS QdKL Qdv2 Qdvs Qdvt Qdbo Qdbi.
Definition env:=state 64 HostMemory.HostMemory.
Import QDX Qbf Qa1 Qdf.
Local Opaque evaluate.
Lemma Ylwh(start s t:env)ds js:mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->block_transactions s t ds js ->reached QG.entry_call start Yek s ->N.of_nat(List.length ds)+heap_rank t<=heap_rank s.
Proof.
intros M B U P Trace;induction Trace;intro At.
- cbn[List.length N.of_nat];lia.
- unfold Yam in H.
destruct(eval s tx_guard)as[[[w]| | ]|]eqn:G;try discriminate H.
apply Bool.andb_true_iff in H as[Nz Tick].
apply Bool.negb_true_iff in Nz,Tick;apply N.eqb_neq in Tick.
assert(Ne:w<>n2w 0)by(intro Eq;subst w;discriminate Nz).
assert(Row:reached QG.entry_call start YdB(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption||lia]).
assert(Next:reached QG.entry_call start Yek u).
{ eapply reached_child;[exact At|eapply while_next_run with(w:=w)(r:=None);[exact G|exact Ne|lia|exact H0|left;reflexivity]]. }
destruct(iteration_grows start(dec_clock s)u M B U P Row H0)as(Lo&Up).
pose proof(heap_rank_step s u Lo Up).
specialize(IHTrace Next);cbn[List.length];rewrite Nat2N.inj_succ;lia.
Qed.
Theorem Ylwi input ctxt s0 k s t n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w 2701131776 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yek s ->evaluate(Yek,s)=(None,t) ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "ntx")n ->Yfa n - Yfa(n2w 0)<=8279.
Proof.
intros D start M Base U P At Run I Ntx.
destruct(YaL YI Yek s)as[j Work].
destruct(proj2(Yahf s t None j(proj1(path_mapped _ _ _ _ M At))Run Work)eq_refl)as(ds&js&Trace&_).
rewrite<-(Ycqh _ _ _ _ _ _ Trace I Ntx).
pose proof(Ylwh _ _ _ _ _ M Base U P Trace At)as Bound.
destruct(Ylvh input ctxt s0 k s D M U P At)as(hp&Ph&Low&High).
assert(Cap:heap_rank s<=8279).
{ unfold heap_rank,row_bytes;rewrite(Ykgi s hp Ph);change(w2n Yz)with 2952790016.
transitivity((2952790016-2717909712)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End Qdvu.
Module Qdvv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagJ QUl QQx QmO Qao QJ Qaf SiteTracker QG Qaj QQ Qch Qc8 Qai QU Qav Qak Qae QT QN Qay QY Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import Qdvu QaXG QoO QbW Qdf QaO Qaa.
Theorem Ylwj input ctxt s0 k init last w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start(Seq Yek Yfu)init ->evaluate(Yek,init)=(None,last) ->Ya last(strlit "ntx")w ->w2n w<=8279.
Proof.
intros D start Sites At Run End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Pr Sv].
destruct(Ycqu start init M At)as(u&Pub&_&Eq).
assert(Ntx:Ya init(strlit "ntx")w).
{ unfold Ya in End;rewrite(Ybi(strlit "ntx")Yek eq_refl init last None Run I)in End;exact End. }
assert(N:Ya u(strlit "ntx")w)by(unfold Ya;rewrite<-Eq;exact Ntx).
pose proof(Ycqm start init M At)as First.
assert(Head:reached QG.entry_call start Yek init)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Ylwi input ctxt s0 k init last w D M(Yae _ _ _ D)Pr Sv Head Run First Ntx)as Small.
destruct(YdVC start u w M Pub N)as(s&si&AtS&Late&Si&Transfer).
destruct(YdVE input ctxt s0 k 0 D Pr Sv s si AtS(N.le_0_l _)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&n&Bound&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
clear -Small Bound. change(Yfa(n2w 0))with 9223372036854775808 in Small. unfold Yfa in Small.
change(INT_MIN 64)with 9223372036854775808 in Small.
change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*.
change(2^32)with 4294967296 in Bound.
rewrite(N.mod_small n)in Small by lia. rewrite N.mod_small in Small by lia.
rewrite N.mod_small by lia;lia.
Qed.
End Qdvv.
Module Qdvw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QagJ QUl QQx QmO Qao QJ Qaf SiteTracker QG Qaj QQ Qch Qc8 Qai QU Qav Qak Qae QT QN Qay QY Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import lemmas.
Import finite_map.
Import panLang.
Import Qdvu QaXG QoO QbW Qdf QaO Qaa.
Import Qdvv QdvV Qdnr QaX.
Definition Ylwk(p:prog 64):=match p with|Seq panLang.Skip(DecCall _ _ f _ _)=>bool_decide(f=strlit "build_block_access_list_rlp")
|_=>false end.
Definition rights:=List.repeat seq_second 5.
Lemma list_route:unique_route(seq_second::rights)Ylwk(Seq Yek Yfu)YGh.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition before(j:nat):=match rest_after j Yfu with Seq a _=>a|_=>panLang.Skip end.
Lemma Ylwl {F} p q ds(s u:state 64 F):framed(strlit "ntx")p=true ->follows_route(seq_second::ds) (Seq p q)s YGh u ->YlwA s ->exists t,follows_route ds q t YGh u/\YlwA t.
Proof.
intros Frame(body&t&Eq&Step&Rest)Small.
change(Some q=Some body)in Eq;injection Eq as<-.
exists t;split;[exact Rest|].
inversion Step;subst;try assumption.
intros w Ntx;apply Small;unfold Ya in*.
match goal with Run:evaluate(_,_)= (None,_) |- _=>rewrite<-(Ybi _ _ Frame _ _ None Run I);exact Ntx end.
Qed.
Theorem Ylwm input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YGh u ->YlwA u.
Proof.
intros D start Sites Site.
destruct(YeG _ _ _ _ start u list_route(evaluate_decls_functions _ guestAst s0 D)Site)as(init&At&body&last&Eq&Edge&Tail).
change(Some Yfu=Some body)in Eq;injection Eq as<-.
assert(Run:evaluate(Yek,init)=(None,last))by(inversion Edge;subst;assumption).
assert(Small:YlwA last)by(intros w W;exact(Ylwj input ctxt s0 k init last w D Sites At Run W)).
destruct(Ylwl(before 0%nat) (rest_after 1%nat Yfu) (List.repeat seq_second 4)_ _ eq_refl Tail Small)as(t1&R1&S1).
destruct(Ylwl(before 1%nat) (rest_after 2%nat Yfu) (List.repeat seq_second 3)_ _ eq_refl R1 S1)as(t2&R2&S2).
destruct(Ylwl(before 2%nat) (rest_after 3%nat Yfu) (List.repeat seq_second 2)_ _ eq_refl R2 S2)as(t3&R3&S3).
destruct(Ylwl(before 3%nat) (rest_after 4%nat Yfu) (List.repeat seq_second 1)_ _ eq_refl R3 S3)as(t4&R4&S4).
destruct(Ylwl(before 4%nat) (rest_after 5%nat Yfu) (List.repeat seq_second 0)_ _ eq_refl R4 S4)as(t5&R5&S5).
change(YGh=YGh/\ t5=u)in R5;destruct R5 as(_& ->);exact S5.
Qed.
End Qdvw.
Module Qdvx.
Import QaV Qgs Qai QfD QZ Qha Qg3.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC QaY9 Qdw Qb2 Qgz Qex Qdp Qac Q3e Qk2 QaNl Qsh Qb7 Qaz Qf0 QaZH Qd7 QaYc Qon QaZK QaD.
Definition journal_output_regions key log bo arr b n:=YKw key bo arr b n \/ (b=log/\n=YJ).
Import Qlg Qan.
Definition Ylwn {F}(start:state 64 F):=forall b bs,reached QG.entry_call start YaV b ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->w2n bs<=2732371776.
Theorem journal_floor input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall st,reached QG.entry_call start YaV st ->YaJ 2717909712(globals st) /\ (Ylwn start \/YaJ 2749148992(globals st)).
Proof.
intros D start Sys Cut U P st Seen;destruct(Ycz5 input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&Visit&Next&Layout&Gap&Out).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvS YkW YoZ b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YKJ first hdr bo)by(change(YKJ(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yof first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yof(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(YmG input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:YcA first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(YczC input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaE _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
pose proof(YfH start st b(proj1 M)Seen Visit)as ->.
assert(Limit:w2n log+16777216<=w2n bo)by exact Past.
assert(HighFloor:YaJ 2717909712(globals b)).
{ change(YaJ 2717909712(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[|exact High]].
change(2701132496<=w2n bs)in Sp;lia. }
split;[exact HighFloor|]. destruct(N.le_gt_cases(w2n bs)2732371776)as[Small|Large].
- left;intros x r X R. pose proof(YfH start x b(proj1 M)X Visit)as ->.
change(FLOOKUP(globals(Yl b))(strlit "bs")=Some(ValWord r))in R;rewrite<-Frame in R.
change(FLOOKUP(globals first)(strlit "bs")=Some(ValWord r))in R;rewrite B in R;injection R as<-;exact Small.
- right;change(YaJ 2749148992(globals(Yl b)));rewrite<-Frame.
exists hp;split;[exact H|split;[lia|exact High]].
Qed.
End Qdvx.
Module Qdvy.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdNF QjK QJ.
Import QdNG SiteTracker Qor Qeq Qbe Qci.
Import QdNH Q0Q QdKz QcT QbR Qat QQ.
Local Abbreviation body:=withdrawal_iteration.
Local Abbreviation loop:=(While withdrawal_guard body).
Definition wd_loop_cost price:=YI loop+(YI loop+price)*710000.
Lemma wd_loop_price {F} root(start s:state 64 F)price n:mapped start ->Yb2 root start body price ->reached root start loop s ->Ya s(strlit "nwd")(n2w n) ->Ya s(strlit "i")(n2w 0) ->n<=710000 ->YbM s loop(wd_loop_cost price).
Proof.
intros M Price At N0 I0 Cap.
set(I:=fun x d=>reached root start loop x/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n/\n-j<=d).
assert(Base:I s 710000)by(split;[exact At|split;[exact N0|exists 0;split;[exact I0|change(n<=710000)in Cap;lia]]]).
intros r t k Run Good W.
refine(Ynt YI withdrawal_guard body I price _ _ _ _ _ Base Run Good k W).
intros x mid res flag0 y Inv G Nz Tick Body Ok.
destruct Inv as(Site&Nw&j&Iw&Bound&Slack).
assert(Guard:n<=2^32)by(change(n<=4294967296);lia).
pose proof(Yc7s x "nwd" j n res Bound Guard Iw Nw G Nz)as Live.
assert(T:clock x<>0)by lia.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz T))as Here.
split;[intros h;exact(Price _ flag0 y h Here(path_mapped _ _ _ _ M Here)Body Ok)|].
destruct flag0 as[z|].
- pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;destruct z;try lia;contradiction.
- pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock x)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock x)(n2w n)Nw)as Count.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count.
exists(n-(j+1));split;[lia|unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz T Body(or_introl eq_refl)))|]].
split;[exact Count|exists(j+1);split;[exact Inc|lia]].
Qed.
End Qdvy.
Module Qdvz.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdMy QdNI QdNH SiteTracker Qor Qeq Qci QgT QbOI.
Import QdoM QdOt QdoI QdoL QcT QDv Qat.
Import Qdvy.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start wb s ->Ya s(strlit "pl")pl ->YbR s bo arr pl rows n bs cell ->Yb2 wb s(Yi guestFn_create_ether)wd_credit_price ->Yb2 wb s(Yi guestFn_incorporate_tx_into_block)wd_inc_price ->w2n n<=710000 ->YbM s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc Nlim.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter&EndWork&FreshWork).
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
rewrite wb_shape;unfold withdrawal_cost;apply Yzq.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg2C start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as<-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in*end.
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yzq _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End Qdvz.
Module Qdw0.
Import words.
Import finite_map.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdoG QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdoI QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import Qdvz.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Import QdoT QdOp QdoU QdOo QdoL Qdvz QdGO Qca QdEs Qa7 Qag Qc9 Qdvx Qdw Qb2 QGn QdFD QdMy.
Local Example keeps:keeps_key(strlit "bs")Ydm YaV=true.
Proof. vm_compute;reflexivity. Qed.
Theorem withdrawal_phase:covered_starts(fun _ _ s0 k=>Ylwn(set_clock k s0) ->Yb2 QG.entry_call(set_clock k s0)wb withdrawal_cost).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ YgS YcZ)(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))
(Yav _ _(Yav _ _(Ykyn YcZ Yfy)(Ykyo YcZ Yfy))
(Yav _ _(withdrawal_create_price YcZ Yfy)(withdrawal_merge_price YcZ Yfy))))).
intros input ctxt s0 k(((D&Un) &Facts&Meter&Runs&_) & (Counts&Accounts) &Price&Merge)Small sys r t j Root Ms.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(Seeds:YbY(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(YlO 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(Ykwk input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YfC in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Yb2 wb sys(Yi guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(YkZ8(set_clock k s0)x 0 M0 B U0 P0(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
assert(Limit:w2n n<=710000).
{ destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF8 _ _ _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&R0&X&Enter&Eq).
pose proof(Yac _ _ _ _ R0)as Seen.
pose proof(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M0)_ _ Rb)keeps Seen))as Same.
destruct(proj1 Prior)as(Bs&_&_&Low&High&_).
assert(BB:FLOOKUP(globals bb)(strlit "bs")=Some(ValWord bs))by(rewrite<-Same;rewrite Eq in Bs;exact Bs).
pose proof(Small bb bs Rb BB);change(2701131776<=w2n rows)in Low;lia. }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl(YyU(Yf0 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget Limit r t j).
Qed.
End Facts.
Eval vm_compute in Qdvz.withdrawal_cost.
End Qdw0.
Module Qdw1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import QbM QJ.
Local Opaque evaluate Yh source_work.
Lemma Ylwo {F} root(start:state 64 F)f args ps body ret tail:FLOOKUP Yh f=Some(ps,(body,ret)) ->
~(exists en,reached root start body en) ->Yb2 root start(Seq(panLang.Call(Some(None,None))f args)tail)
(1+YI(panLang.Call(Some(None,None))f args)).
Proof.
intros Fn Absent s r t k At M E Nt W.
set(c:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root start c s)by(eapply reached_child;[exact At|apply seq_left_run]).
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(c,s))as[[z|]u]eqn:L.
2:{ exfalso;apply Absent;unfold c in L,Site.
rewrite evaluate_eqn in L;cbn[evaluate_body]in L.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(andb _ _)eqn:OK;[|discriminate];destruct(clock s=?0)eqn:Clock;[discriminate|].
eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]]. }
rewrite<-?Ya7 in W.
destruct(YaL YI c s)as[j J];rewrite J in W;injection W as<-.
change(1+j<=1+YI c).
unfold c in J,Site;rewrite Ya7 in J;cbn[work_layer]in J;unfold YhX in J.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection J as<-;rewrite N.add_0_r;reflexivity].
unfold lookup_code in J;rewrite(proj1 M),Fn in J.
destruct(andb _ _)eqn:OK;[|injection J as<-;rewrite N.add_0_r;reflexivity];destruct(clock s=?0)eqn:Clock;[injection J as<-;rewrite N.add_0_r;reflexivity|].
exfalso;apply Absent;eexists;eapply reached_child;[exact Site|];eapply called_run with(rt:=ret).
exists vs;split;[exact Args|split;[unfold lookup_code;rewrite(proj1 M),Fn,OK;reflexivity|apply N.eqb_neq;exact Clock]].
Qed.
End Qdw1.
Module Qdw2.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QG Qdw Qb2 Qbi QJz Qa4y.
Definition hashes_mark(p:prog 64):bool:=match p with Dec v _ _(Dec t _ _(Dec n _ _(Dec h _ _ _)))=>bool_decide(v=strlit "pl")&&bool_decide(t=strlit "txs")&&bool_decide(n=strlit "ntx")&&bool_decide(h=strlit "vh")|_=>false end.
Definition Ylwp:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"is_valid_versioned_hashes"]).
Example hashes_unique_check:forallb(YaG hashes_mark Ylwp)(functions guestAst)=true/\
YeY(fun p=>negb(separated hashes_mark Ylwp p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ylwq {F}(start s t:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn_is_valid_versioned_hashes)s ->reached QG.entry_call start(Yi guestFn_is_valid_versioned_hashes)t ->s=t.
Proof.
intros C A B;destruct hashes_unique_check as[Closed Static].
exact(YdbB _ _ Closed QG.entry_call start(Yi guestFn_is_valid_versioned_hashes)s t C Static eq_refl A B).
Qed.
End Qdw2.
Module Qdw3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qgi QaB Qij QbNa Qcf QcX QbW QT Qag Qa2 QU QaV5 Qbz Qav Qht QgY Qan Qdk Qbp Qaj QaXX QaXW Qg9 QaM Qb1Y Qb1S QjC QaZ Qcd Qd9 QaX Qbw QQ Qc5 Qab Qai QJ QaZ4 QaXV Qah QaS Qhx QcD QN QG Qda Qfj Qam QgX Qb1U QdX QaXy Qay Q7Z Qau Qad Qhi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa4y Qdw2.
Lemma Ylwr {F} (start s:state 64 F):mapped start ->reached QG.entry_call start Yna s ->exists entry rv mid,reached QG.entry_call start YDi entry/\
evaluate(YDi,entry)=(Some(panSem.Return rv),mid) /\globals s=globals mid.
Proof.
intros M Root.
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yma[seq_second;seq_second;seq_second] (YkG "validate_header")_ _ _ _ _ Yna b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yi guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yaj b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkG "validate_header")Ycry Yna)by(exact(proj2 U)).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf7 no_reads Yhb _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists entry,rv,mid;split;[|exact(conj Run Gl)].
eapply reached_child;[exact V|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycry)b YDi entry).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
End Qdw3.
Module Qdw4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qgi QaB Qij QbNa Qcf QcX QbW QT Qag Qa2 QU QaV5 Qbz Qav Qht QgY Qan Qdk Qbp Qaj QaXX QaXW Qg9 QaM Qb1Y Qb1S QjC QaZ Qcd Qd9 QaX Qbw QQ Qc5 Qab Qai QJ QaZ4 QaXV Qah QaS Qhx QcD QN QG Qda Qfj Qam QgX Qb1U QdX QaXy Qay Q7Z Qau Qad Qhi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb2 Qfg QOt QaXI Qdg QaN QeO.
Definition Ylws:=spine_route(YkG "execute_block")Yna.
Definition Ylwt:=spine_route YIB YiU.
Lemma Ylwu:unique_route Ylws(YkG "execute_block")Yna Yzb/\
spine_check Ylws(YkG "execute_block")(YkG "execute_block")Yna=true/\
floor_ok(before_mark(YkG "execute_block")Yna)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylwv:unique_route Ylwt YIB YiU YaV/\
spine_check Ylwt YIB YIB YiU=true/\
floor_ok(before_mark YIB YiU)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma prefix_room {F} mark ds root p(s t:state 64 F):unique_route ds mark root p ->spine_check ds mark mark root=true ->floor_ok(before_mark mark root)=true ->mapped s ->has_heap s ->follows_route ds root s p t ->room t<=room s/\has_heap t.
Proof.
intros U Ch Fl M H Visit.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 M)Visit))as(last&Prefix&Mg).
pose proof(f_equal snd Mg)as Gl;change(globals last=globals t)in Gl.
unfold room,has_heap;rewrite<-Gl.
exact(YgT _ _ _ _ Fl M H Prefix eq_refl).
Qed.
End Qdw4.
Module Qdw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import Qgi QaB Qij QbNa Qcf QcX QbW QT Qag Qa2 QU QaV5 Qbz Qav Qht QgY Qan Qdk Qbp Qaj QaXX QaXW Qg9 QaM Qb1Y Qb1S QjC QaZ Qcd Qd9 QaX Qbw QQ Qc5 Qab Qai QJ QaZ4 QaXV Qah QaS Qhx QcD QN QG Qda Qfj Qam QgX Qb1U QdX QaXy Qay Q7Z Qau Qad Qhi.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb2 Qfg QOt QaXI Qdg QaN QeO Qdw3 Qdw4 Qdw2 Qa4y.
Theorem Ylww {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaV b ->exists entry rv mid,reached QG.entry_call start YDi entry/\
evaluate(YDi,entry)=(Some(panSem.Return rv),mid) /\
(has_heap mid ->room b<=room mid).
Proof.
intros M R;destruct Ylwv as(B&S&T).
destruct(YeG _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0075.Qb1Y.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeG _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylwu as(U&Ch&Fl).
destruct(YeG _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct(Ylwr start s M Visit)as(i&rv&mid&Reach&Eval&Gl).
exists i,rv,mid;split;[exact Reach|split;[exact Eval|]].
intros Heap.
assert(H:has_heap s)by(unfold has_heap;rewrite Gl;exact Heap).
destruct(prefix_room _ _ _ _ _ _ U Ch Fl(path_mapped _ _ _ _ M Visit)H V)as(L&Hc).
assert(He:has_heap en)by(unfold has_heap;rewrite G;exact Hc).
pose proof(proj1(prefix_room _ _ _ _ _ _ B S T(path_mapped _ _ _ _ M Entry)He Path))as K.
unfold room in*;rewrite G in K;rewrite Gl in L;exact(N.le_trans _ _ _ K L).
Qed.
End Qdw5.
Module Qdw6.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QU QaC Qaw QaO QaP QaG QZ Qae Qv2 Qaf QaS QcC Qdi QdO QY Qef QaH QgZ Qeo Qws Qbm QbQ QaQ QLR QaB Qak Qd4 QfS Quo QcK QkR QaW Qco Qqp Qow QqO Qao QbL Qld Qll Qax Qbj Qj1 QmV Qi3 Qcs QfX QfR Qcn QnD Qab QaL QfE QaV Qfs QdJV QaF5 Qg1 QbR Qac Qhi QbE Qjb Qah Qaa Qav Qc8 Qch Qai QaM Qcb QuC QyI Qtc QlZ QgV QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK QwE.
Import QFb QFT QFW FrameIterationWork QrV QvD QrO QfK QcU QF8 QcB.
Import QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qit Qpu QhT Qek Qel Qoa Qni Qe4 QdIv QAG QjZ QbM.
Import string.
Import QTO QCt QcL Qx8 QbH Qnx QP6 Qo4 Q4X Q5X QFV QxQ Qyn QdJB QdJ7 Qqx QlK QQ0 Qke QdKD.
Import QqL Qpb QaY Qad Qcw Qau Qfg QeO QdKL QkE QdK3 Qw9 QwV QdLG QdLH.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdQ2 QdMu QdJ4 Qa4y.
 
Import Qdpl Qb2 Qdw2 Qdw5.
Definition limited {F}(start:state 64 F)cap:=forall b,reached QG.entry_call start YaV b ->room b<=cap.
Definition before_price cap:=hashes_flat+hashes_rate*(251658241-cap).
Theorem spare_hashes cap:covered_starts(fun _ _ s0 k=>
~limited(set_clock k s0)cap ->Yb2 QG.entry_call(set_clock k s0)YDi(before_price cap)).
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts)Many.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
destruct(Qdpg.hashes_heap _ u M B U P At)as[Heap Cap].
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaV b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(Ylww _ _ M Visit)as(i&rv&mid&Reach&Eval&Floor).
pose proof(Ylwq _ _ _(proj1 M)Reach At)as ->.
rewrite E in Eval;injection Eval as -> <-.
destruct(hashes_ok _ _ u At Mu Heap _ _ _ E Nt W)as[X H].
specialize(Floor(H eq_refl)).
change(j+hashes_rate*room z<=hashes_flat+hashes_rate*room u)in X.
unfold before_price;clear -Plenty Cap Floor X;nia.
Qed.
End Qdw6.
Module Qdw7.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd QdIr QdJ5 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdKI QhT Qek Qel Qke Qoa Qni QdMt QdMu.
Import QdtK.
Import QdtL.
Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdrY.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaW enc_table f else if bool_decide(f=strlit "nodedb_build")then Some returning_price else Ykvb f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2r(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamR si ph eb f.
 
Definition fast_attempt_rest:N:=Eval vm_compute in match fine_open_quote fast_phase_open(Yi guestFn_run_attempt)with Some(k,_)=>k|None=>0 end.
Print fast_attempt_rest.
Example fast_attempt_structure:fine_open_quote fast_phase_open(Yi guestFn_run_attempt)=Some(fast_attempt_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YT8(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamC;intros t[= <-];unfold open_value,fast_pending,YamR;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem fast_phase_affine vh si ph eb:YdL(fast_phase_prices vh si ph eb) (Yi guestFn_run_attempt)=Some(fast_attempt_rest+vh+si+ph+eb).
Proof.
pose proof(YamH _ _ _(fast_phase_agree vh si ph eb)_ _ fast_attempt_structure)as Eq.
rewrite Eq;change(Some(fast_attempt_rest+(si+(ph+(vh+(eb+0)))))=Some(fast_attempt_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start:
@Yb2 F root start(Yi guestFn_nodedb_build)returning_price ->
@YiD F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Ye1;assert(L:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdrY.headers_work F)as H;rewrite QdrY.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Ye1;exact(Ylrw F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Ye1;exact(Ykvi F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static fast_attempt_rest.
Theorem fast_reached_attempt {F} root(start:state 64 F)vh si ph eb:Yb2 root start(Yi guestFn_nodedb_build)returning_price ->Yb2 root start YDi vh ->Yb2 root start(Yi guestFn_state_init)si ->Yb2 root start(Yi guestFn_payload_header)ph ->Yb2 root start(Yi guestFn_execute_block)eb ->Yb2 root start(Yi guestFn_run_attempt) (fast_attempt_rest+vh+si+ph+eb).
Proof.
intros Db Vh Si Ph Eb;refine(YN6 root start _(fast_phase_prices vh si ph eb)_ _ _(YTu _) (fast_phase_affine vh si ph eb)).
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End Qdw7.
Module Qdw8.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qbj Qbw Qdpe QaIm QaIp Qaa.
Definition stage(p:prog 64):=match p with Seq a _=>Ylly a|_=>false end.
Lemma Ylwx:forallb(YaG stage outside_hash)(functions guestAst)=true/\
YeY(fun p=>negb(separated stage outside_hash p))QG.entry_call=[] /\
forallb(cut_entry stage Ylly(fun _=>true))(functions guestAst)=true/\
Yfc stage Ylly(fun _=>true)QG.entry_call=true/\
YeY stage QG.entry_call=[Yc85] /\ no_hash Yc84=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylwy {F}(start head u:state 64 F):code start=Yh ->reached QG.entry_call start Yc85 head ->reached QG.entry_call start Y4E u ->reached Y4E head Y4E u.
Proof.
intros C Seed At;destruct Ylwx as(Closed&Static&Check&Init&Sites&Tail).
destruct(Yfo _ _ _ Check _ _ _ _ C Init(eq_refl:Yfc stage Ylly(fun _=>true)Y4E=false)At)as(q&b&Mark&Seek&Next).
pose proof(Yc4 stage _ _ _ _ C Seek Mark)as Z;rewrite Sites in Z;destruct Z as[<-|[]].
pose proof(YdbB _ _ Closed QG.entry_call start Yc85 head b C Static eq_refl Seed Seek)as ->.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(a&x&Child&Visit)];[discriminate Bad|].
change(child_run(Seq Y4E Yc84)b a x)in Child.
pose proof(Yfi _ _ _ _(YP _ _ C _ _ Seek)Child)as Ca.
inversion Child;subst;[exact Visit|].
pose proof(YaU _ _ hash_exclusions _ _ _ _ Ca Tail Visit)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
End Qdw8.
Module Qdw9.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qax QJ QN QT QQ Qau QbH Qaf Qbj Qa3K Qa4 QqL.
Import Parameters SourceSemantics.
Import Qav Qa9K Qa9L Qa02 Qqj QkK Qj1 QvU QG.
Local Opaque Yh evaluate Yi.
Import QcU QcT QaE Qfg QeO Qad.
Import panProps.
Import Qaa Qab Qec QdLQ QdLR QdLT.
Open Scope N_scope.
Import Qdw8 Qdpe Qdpd QaIm QaIp QU QdP Qdf QbR Qat Qa1.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s(Yc7m "ntx")=Some(ValWord w)->w<>n2w 0 ->evaluate(Yc7q Transactions,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc7s s _ j n w Le Cap Is Ns G V)|].
pose proof(YhO(strlit "i")(Yc7q Transactions)1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhO(strlit "ntx")(Yc7q Transactions)0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma YclC {F} (head s:state 64 F)n:mapped head ->n<=2^32 ->count n head ->reached Y4E head Y4E s ->count n s.
Proof.
intros M Cap Seed R.
set(g:=Yc7m "ntx"). set(b:=Yc7q Transactions).
change(reached(While g b)head Y4E s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\count n v) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &Ns&j&Le&Is)|Ex];[|right;exact(YDu _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);split;[exact H|exists(j+1);split;[lia|exact J]]end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition funded {F} (start:state 64 F):=exists head n,reached QG.entry_call start Yc85 head/\count n head/\ n<=7864320.
Definition fee:=YI Y4E+(YI Y4E+round_fee)*7864320.
Theorem Ylwz {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->funded start ->Yb2 QG.entry_call start Y4E fee.
Proof.
intros M Base(head&n&Site&Init&Bound)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(YclC head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylwy _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc7m "ntx"). set(b:=Yc7q Transactions).
unfold fee;eapply N.le_trans.
- refine(Ynt YI g b(fun x l=>reached QG.entry_call start Y4E x/\
Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(Yllw F(dec_clock x) (path_mapped _ _ _ _ M Here) (YlmJ start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y4E y/\
Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y4E with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc7s x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End Qdw9.
Module QdwA.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWD QdWJ.
Import QdWN QdUD QjJ QdJw QdLR.
Definition Ylx0 lo k:row:=(strlit "ceil_log2",([(lo,8)],(200,(k,3)))).
Lemma Ylx1 F lo d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->row_fine F(Ylx0 lo d).
Proof.
intros Low High D.
refine(Ykcn F(strlit "ceil_log2") [(lo,8)]200(d,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(lo,8)(w2n n))in B;apply Ykcs in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yi body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with|- match ?x with Some _=>_|None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yvx in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as<-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- assert(Gd:d<=i).
{ apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_ge in G.
assert(C:i=0 \/i=1 \/i=2 \/i=3)by lia.
destruct C as[->|[->|[->| ->]]];vm_compute in Shf;injection Shf as<-;
[change(w2n n<=1)in G|change(w2n n<=2)in G|change(w2n n<=4)in G|change(w2n n<=8)in G];lia. }
lwalk;spend X;apply R;[unfold after in*;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QdwA.
Module QdwB.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Definition rng:=(N*N)%type.
Definition top:rng:=(0,18446744073709551615).
 
Definition inside(a:rng) (n:N):Prop:=if fst a<=?snd a then fst a<=n/\n<=snd a else fst a<=n \/n<=snd a.
Definition ranged(a:rng) (v:panSem.v 64):Prop:=match v with panSem.Val(Word w)=>inside a(w2n w)|_=>True end.
Definition flat(a:rng):rng:=if fst a<=?snd a then a else top.
Definition renv:=list(mlstring*rng).
Fixpoint rassoc(x:mlstring) (l:renv):option rng:=match l with[]=>None|(y,a)::r=>if YgP x y then Some a else rassoc x r end.
Fixpoint rdrop(x:mlstring) (l:renv):renv:=match l with[]=>[]|(y,a)::r=>if YgP x y then rdrop x r else(y,a)::rdrop x r end.
Definition setr x a(l:renv):renv:=(x,a)::rdrop x l.
Definition half:N:=9223372036854775808.
Definition join_rng(a b:rng):rng:=let x:=(N.min(fst a) (fst b),N.max(snd a) (snd b))in
if andb(fst a<=?snd a) (fst b<=?snd b)then if andb(snd a<?half) (half<=?fst b)then(fst b,snd a)else if andb(snd b<?half) (half<=?fst a)then(fst a,snd b)else x
else if fst a<=?snd a then if snd a<?half then if N.max(snd a) (snd b)<?fst b then(fst b,N.max(snd a) (snd b))else top else if half<=?fst a then if snd b<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd b)else top else top
else if fst b<=?snd b then if snd b<?half then if N.max(snd a) (snd b)<?fst a then(fst a,N.max(snd a) (snd b))else top else if half<=?fst b then if snd a<?N.min(fst a) (fst b)then(N.min(fst a) (fst b),snd a)else top else top
else if N.max(snd a) (snd b)<?N.min(fst a) (fst b)then x else top.
Fixpoint hull(l m:renv):renv:=match l with[]=>[]|(x,a)::r=>match rassoc x m with Some b=>(x,join_rng a b)::hull r m|None=>hull r m end end.
Definition join(o p:option renv):option renv:=match o,p with None,x|x,None=>x|Some l,Some m=>Some(hull l m)end.
Definition join_ret(o p:option rng):option rng:=match o,p with None,x|x,None=>x|Some a,Some b=>Some(join_rng a b)end.
Definition lower_of(a b:rng):option bool:=if snd a<?fst b then Some true else if snd b<=?fst a then Some false else None.
Definition equal_of(a b:rng):option bool:=if andb(fst a=?snd a) (andb(fst b=?snd b) (fst a=?fst b))then Some true else if orb(snd a<?fst b) (snd b<?fst a)then Some false else None.
Definition decide_cmp(c:asm.cmp) (a b:rng):option bool:=match c with|asm.Equal=>equal_of a b|asm.NotEqual=>option_map negb(equal_of a b)
|asm.Lower=>lower_of a b|asm.NotLower=>option_map negb(lower_of a b)
|asm.Less=>if andb(snd a<?half) (snd b<?half)then lower_of a b else None|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then option_map negb(lower_of a b)else None|_=>None end.
Fixpoint range(l:renv) (e:exp 64):rng:=match e with|panLang.Const c=>(w2n c,w2n c)
|Var Local x=>match rassoc x l with Some a=>a|None=>top end|LoadByte _=>(0,255)
|Op asm.Add[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(fst x+fst y,snd x+snd y)else top|Op asm.Sub[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd y<=?fst x then(fst x-snd y,snd x-fst y)else if andb(snd x<?fst y) (snd y<?wrap)then(fst x+wrap-snd y,snd x+wrap-fst y)else top|Op asm.And[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in(0,N.min(snd x) (snd y))
|Op asm.Or[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x+snd y<?wrap then(0,2^N.max(N.size(snd x)) (N.size(snd y))-1)else top|Panop Mul[a;b]=>let x:=flat(range l a)in let y:=flat(range l b)in if snd x*snd y<?wrap then(fst x*fst y,snd x*snd y)else top|Cmp c a b=>match decide_cmp c(flat(range l a)) (flat(range l b))with Some true=>(1,1)|Some false=>(0,0)|None=>(0,1)end|panLang.Shift ast.Lsr a b=>let x:=flat(range l a)in let y:=flat(range l b)in if fst y=?snd y then(fst x/2^fst y,snd x/2^fst y)else(0,snd x)
|panLang.Shift ast.Lsl a b=>let x:=flat(range l a)in let y:=flat(range l b)in if andb(snd y<?64) (snd x*2^snd y<?wrap)then(fst x*2^fst y,snd x*2^snd y)else top|_=>top end.
 
Definition cut_lower(t:bool) (a b:rng):rng*rng:=if t then((fst a,N.min(snd a) (snd b-1)),(N.max(fst b) (fst a+1),snd b))else((N.max(fst a) (fst b),snd a),(fst b,N.min(snd b) (snd a))).
Definition cut_equal(t:bool) (a b:rng):rng*rng:=if t then let c:=(N.max(fst a) (fst b),N.min(snd a) (snd b))in(c,c)else if fst b=?snd b then((if fst a=?fst b then fst a+1 else fst a,if snd a=?fst b then snd a-1 else snd a),b)else(a,b).
Definition cut(c:asm.cmp) (t:bool) (a b:rng):rng*rng:=match c with|asm.Equal=>cut_equal t a b|asm.NotEqual=>cut_equal(negb t)a b|asm.Lower=>cut_lower t a b|asm.NotLower=>cut_lower(negb t)a b|asm.Less=>if andb(snd a<?half) (snd b<?half)then cut_lower t a b else(a,b)
|asm.NotLess=>if andb(snd a<?half) (snd b<?half)then cut_lower(negb t)a b else(a,b)
|_=>(a,b)end.
Definition learn(e:exp 64) (a:rng) (l:renv):renv:=match e with Var Local x=>setr x a l|panLang.Shift ast.Lsr(Var Local x) (panLang.Const k)=>let o:=flat(range l(Var Local x))in let b:=flat a in
setr x(N.max(fst o) (fst b*2^w2n k),N.min(snd o) (snd b*2^w2n k+2^w2n k-1))l|_=>l end.
 
Definition below_half(a:rng):rng:=if fst a<=?snd a then(fst a,N.min(snd a) (half-1))else if half<=?fst a then(0,N.min(snd a) (half-1))else(0,half-1).
Definition refine(e:exp 64) (t:bool) (l:renv):renv:=match e with|Cmp c a b=>let '(x,y):=cut c t(flat(range l a)) (flat(range l b))in
if andb(match c with asm.Less=>true|_=>false end) (andb(negb t) (match b with panLang.Const w=>w2n w=?0|_=>false end))then learn a(below_half(range l a))l
else learn a x(learn b y l) |_=>l end.
 
Lemma inside_of a n:fst a<=n<=snd a ->inside a n.
Proof. intro H;unfold inside;destruct(N.leb_spec(fst a) (snd a));lia. Qed.
Lemma top_all v:ranged top v.
Proof. destruct v as[[w]|?|? ?];cbn;try exact I;pose proof(Ymh w)as B;unfold wrap in B;unfold inside,top;cbn;split;[apply N.le_0_l|lia]. Qed.
Lemma flat_inside a(w:word 64):inside a(w2n w) ->fst(flat a)<=w2n w<=snd(flat a).
Proof.
pose proof(Ymh w)as B;unfold wrap in B;unfold inside,flat;destruct(N.leb_spec(fst a) (snd a));[exact(fun H=>H)|intros _;unfold top;cbn[fst snd];lia].
Qed.
Ltac cases_of:=repeat match goal with|- context[N.leb ?a ?b]=>destruct(N.leb_spec a b)|H:context[N.leb ?a ?b] |- _=>destruct(N.leb_spec a b)
| |- context[N.ltb ?a ?b]=>destruct(N.ltb_spec a b);cbn[andb fst snd]end.
Lemma join_left a b v:ranged a v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymh w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma join_right a b v:ranged b v ->ranged(join_rng a b)v.
Proof.
destruct v as[[w]|?|? ?];try exact(fun _=>I);pose proof(Ymh w)as B;unfold wrap in B;unfold ranged,inside,join_rng,top;destruct a as[a0 a1],b as[b0 b1];cbn[fst snd].
intro H;cases_of;cbn[andb fst snd]in*;try lia;cases_of;lia.
Qed.
Lemma rassoc_drop x l y:rassoc y(rdrop x l)=if YgP x y then None else rassoc y l.
Proof.
induction l as[|[z a]r IH];cbn[rassoc rdrop];[destruct(YgP x y);reflexivity|].
destruct(Yey x z)as[->|D];cbn[rassoc].
- rewrite IH;destruct(Yey z y)as[->|E];[reflexivity|destruct(Yey y z);congruence].
- rewrite IH;destruct(Yey y z)as[->|E];[destruct(Yey x z);congruence|reflexivity].
Qed.
Lemma lower_of_sound a b x y t:lower_of a b=Some t ->fst a<=x<=snd a ->fst b<=y<=snd b ->(x<?y)=t.
Proof.
unfold lower_of;intros H A B;destruct(N.ltb_spec(snd a) (fst b));[injection H as<-;apply N.ltb_lt;lia|].
destruct(N.leb_spec(snd b) (fst a));[injection H as<-;apply N.ltb_ge;lia|discriminate H].
Qed.
Lemma equal_of_sound a b(x y:word 64)t:equal_of a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->bool_decide(x=y)=t.
Proof.
unfold equal_of;intros H A B;destruct(andb _ _)eqn:E.
- injection H as<-;apply andb_true_iff in E as[E1 E];apply andb_true_iff in E as[E2 E3];apply N.eqb_eq in E1,E2,E3.
apply bool_decide_spec;rewrite<-(n2w_w2n x),<-(n2w_w2n y);f_equal;lia.
- destruct(orb _ _)eqn:O;[injection H as<-|discriminate H];destruct(bool_decide(x=y))eqn:Q;[|reflexivity].
apply bool_decide_spec in Q;subst y;apply orb_true_iff in O as[O|O];apply N.ltb_lt in O;lia.
Qed.
Lemma less_small(x y:word 64):w2n x<half ->w2n y<half ->word_lt x y=(w2n x<?w2n y).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with half.
destruct(N.leb_spec half(w2n x));[lia|];destruct(N.leb_spec half(w2n y));[lia|].
destruct(N.ltb_spec(w2n x) (w2n y));[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Lemma decide_sound c a b(x y:word 64)t:decide_cmp c a b=Some t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->word_cmp c x y=t.
Proof.
intros H A B;destruct c;cbn[decide_cmp]in H;cbn[word_cmp];try discriminate H.
- exact(equal_of_sound a b x y t H A B).
- rewrite Yq6;exact(lower_of_sound a b _ _ t H A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(lower_of_sound a b _ _ t H A B).
- destruct(equal_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;exact(equal_of_sound a b x y u Q A B).
- destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite Yq6;exact(lower_of_sound a b _ _ u Q A B).
- destruct(andb _ _)eqn:S0;[|discriminate H];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
destruct(lower_of a b)as[u|]eqn:Q;[|discriminate H];injection H as<-;f_equal;rewrite less_small by lia;exact(lower_of_sound a b _ _ u Q A B).
Qed.
Lemma cut_lower_sound t a b x y:(x<?y)=t ->fst a<=x<=snd a ->fst b<=y<=snd b ->let '(p,q):=cut_lower t a b in(fst p<=x<=snd p) /\(fst q<=y<=snd q).
Proof. intros H A B;destruct t;cbn;[apply N.ltb_lt in H|apply N.ltb_ge in H];split;split;lia. Qed.
Lemma cut_equal_sound t a b(x y:word 64):bool_decide(x=y)=t ->fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut_equal t a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros H A B;destruct t;cbn.
- apply bool_decide_spec in H;subst y;split;split;lia.
- assert(D:w2n x<>w2n y).
{ intro E;assert(x=y)as ->by(rewrite<-(n2w_w2n x),<-(n2w_w2n y),E;reflexivity).
rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. }
destruct(N.eqb_spec(fst b) (snd b))as[E|E];cbn;[|split;assumption].
destruct(N.eqb_spec(fst a) (fst b)),(N.eqb_spec(snd a) (fst b));split;split;lia.
Qed.
Lemma cut_sound c a b(x y:word 64):fst a<=w2n x<=snd a ->fst b<=w2n y<=snd b ->let '(p,q):=cut c(word_cmp c x y)a b in(fst p<=w2n x<=snd p) /\(fst q<=w2n y<=snd q).
Proof.
intros A B;destruct c;cbn[cut word_cmp];rewrite ?Bool.negb_involutive;try(split;assumption).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite Yq6;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- exact(cut_equal_sound _ a b x y eq_refl A B).
- rewrite Yq6;exact(cut_lower_sound _ a b _ _ eq_refl A B).
- destruct(andb _ _)eqn:S0;[|split;assumption];apply andb_true_iff in S0 as[S1 S2];apply N.ltb_lt in S1,S2.
rewrite less_small by lia;exact(cut_lower_sound _ a b _ _ eq_refl A B).
Qed.
Lemma and_below(x y:word 64):w2n(word_and x(word_and y(word_1comp(n2w 0))))<=N.min(w2n x) (w2n y).
Proof.
assert(L:forall a b:word 64,w2n(word_and a b)<=w2n a).
{ intros a b;rewrite YkXA;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
assert(R:forall a b:word 64,w2n(word_and a b)<=w2n b).
{ intros a b;rewrite YkXA;apply N.ldiff_le,N.bits_inj;intro n;rewrite N.ldiff_spec,N.land_spec,N.bits_0;destruct(N.testbit _ n),(N.testbit _ n);reflexivity. }
apply N.min_glb;[apply L|];eapply N.le_trans;[apply R|apply L].
Qed.
Section States.
Context {F:Type}.
Definition knows(s:state 64 F) (l:renv):=forall x a u,rassoc x l=Some a ->FLOOKUP(locals s)x=Some u ->ranged a u.
Lemma lor_below x y k:x<2^k ->y<2^k ->N.lor x y<2^k.
Proof.
intros X Y;assert(H:N.lor x y=N.lor x y mod 2^k).
{ apply N.bits_inj;intro n;destruct(N.ltb_spec n k)as[L|L];[rewrite N.mod_pow2_bits_low by exact L;reflexivity|rewrite N.mod_pow2_bits_high by exact L].
rewrite N.lor_spec,<-(N.mod_small x(2^k)X),<-(N.mod_small y(2^k)Y),!N.mod_pow2_bits_high by exact L;reflexivity. }
rewrite H;apply N.mod_lt,N.pow_nonzero;lia.
Qed.
Lemma lsl_value(x:word 64)k:k<64 ->w2n(word_lsl x k)=(w2n x*2^k)mod wrap.
Proof.
intros L;unfold word_lsl;destruct(N.ltb_spec(dimindex 64-1)k)as[G|_];[change(63<k)in G;lia|].
rewrite w2n_n2w;reflexivity.
Qed.
Lemma or_below(x y:word 64)a b:w2n x<=a ->w2n y<=b ->w2n(word_or x(word_or y(n2w 0)))<=2^N.max(N.size a) (N.size b)-1.
Proof.
intros A B;assert(Z:w2n(word_or y(n2w 0:word 64))=w2n y).
{ unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity. }
unfold word_or at 1;rewrite Z,w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
assert(H:N.lor(w2n x) (w2n y)<2^N.max(N.size a) (N.size b)).
{ apply lor_below;eapply N.le_lt_trans.
1:exact A. 2:exact B. all:eapply N.lt_le_trans;[apply N.size_gt|apply N.pow_le_mono_r;lia]. }
lia.
Qed.
Lemma range_sound(s:state 64 F)l:knows s l ->forall e v,eval s e=Some v ->ranged(range l e)v.
Proof.
intro K;fix IH 1;intros e v E;destruct e as[c|k x|es|i e|n fs|n e|sh e|e|e|op es|op es|c a b|c a b| | |];cbn[range];cbv zeta;try exact(top_all v).
- cbn[eval]in E;injection E as<-;unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct k;[|exact(top_all v)];cbn[eval]in E;destruct(rassoc x l)as[a|]eqn:A;[exact(K x a v A E)|exact(top_all v)].
- cbn[eval]in E;destruct(eval s e)as[[[c]|?|? ?]|];try discriminate E;destruct(mem_load_byte _ _ _ c)as[b|];[|discriminate E];injection E as<-.
pose proof(YkRS b);unfold ranged,ValWord;apply inside_of;cbn[fst snd];lia.
- destruct op;try exact(top_all v);destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E;
(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E;cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];rewrite(proj1 WORD_ADD_0);unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sum_value by lia;lia.
+destruct(N.leb_spec(snd q) (fst p));[unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite sub_value by lia;lia|].
destruct(N.ltb_spec(snd p) (fst q));cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite alignment.w2n_sub;change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
+unfold ranged,ValWord;apply inside_of;cbn[fst snd];pose proof(and_below x y);lia.
+destruct(N.ltb_spec(snd p+snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];split;[apply N.le_0_l|].
apply or_below;lia.
- destruct op;destruct es as[|a[|b[|? ?]]];try exact(top_all v);cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a x A)as IA;pose proof(IH b y B)as IB;destruct x as[[x]|?|? ?];try discriminate E;destruct y as[[y]|?|? ?];try discriminate E.
cbn in E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*.
destruct(N.ltb_spec(snd p*snd q)wrap);[|exact(top_all _)];unfold ranged,ValWord;apply inside_of;cbn[fst snd];unfold word_mul;rewrite w2n_n2w.
assert(w2n x*w2n y<=snd p*snd q)by(apply N.mul_le_mono;lia);assert(fst p*fst q<=w2n x*w2n y)by(apply N.mul_le_mono;lia).
change(dimword 64)with wrap;rewrite N.mod_small by lia;lia.
- cbn[eval]in E;destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB;apply flat_inside in IA,IB.
destruct(decide_cmp c _ _)as[t|]eqn:D;[rewrite(decide_sound c _ _ x y t D IA IB);destruct t|destruct(word_cmp c x y)];vm_compute;(split||left);intro;discriminate.
- destruct c;cbn[range];cbv zeta;try apply top_all;cbn[eval]in E;(destruct(eval s a)as[x|]eqn:A;[|discriminate E]);destruct x as[[x]|?|? ?];try discriminate E;(destruct(eval s b)as[y|]eqn:B;[|discriminate E]);pose proof(IH a _ A)as IA;pose proof(IH b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;unfold ranged in IA,IB;apply flat_inside in IA,IB;set(p:=flat(range l a))in*;set(q:=flat(range l b))in*;unfold wordLang.word_sh in E;(destruct(andb(negb _)_);[discriminate E|]);injection E as<-.
+destruct(N.ltb_spec(snd q)64);cbn[andb];[|exact(top_all _)];destruct(N.ltb_spec(snd p*2^snd q)wrap);[|exact(top_all _)].
unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite lsl_value by lia.
assert(2^fst q<=2^w2n y)by(apply N.pow_le_mono_r;lia).
assert(fst p*2^fst q<=w2n x*2^w2n y)by(apply N.mul_le_mono;lia).
assert(2^w2n y<=2^snd q)by(apply N.pow_le_mono_r;lia);pose proof(N.pow_nonzero 2(w2n y)ltac:(lia)).
assert(w2n x*2^w2n y<=snd p*2^snd q)by(apply N.mul_le_mono;lia);rewrite N.mod_small by lia;nia.
+destruct(N.eqb_spec(fst q) (snd q))as[Q|Q];unfold ranged,ValWord;apply inside_of;cbn[fst snd];rewrite w2n_lsr.
*replace(w2n y)with(fst q)by lia;split;apply N.Div0.div_le_mono;lia.
*split;[apply N.le_0_l|eapply N.le_trans;[apply N.Div0.div_le_upper_bound with(q:=w2n x)|exact(proj2 IA)];pose proof(N.pow_nonzero 2(w2n y)ltac:(lia));nia].
Qed.
Lemma knows_set(s:state 64 F)l x a v:knows s l ->ranged a v ->knows(set_var x v s) (setr x a l).
Proof.
intros K A y b u;unfold setr;cbn[rassoc set_var set_locals locals];rewrite FLOOKUP_UPDATE,rassoc_drop.
destruct(Yey y x)as[->|D].
- intros[= <-]E;destruct(decide(x=x));congruence.
- destruct(Yey x y)as[Q|_];[congruence|];intros B E;destruct(decide(x=y));[congruence|exact(K y b u B E)].
Qed.
Lemma knows_put(s:state 64 F)l x a w:knows s l ->FLOOKUP(locals s)x=Some(ValWord w) ->inside a(w2n w) ->knows s(setr x a l).
Proof.
intros K E A y b u;unfold setr;cbn[rassoc];rewrite rassoc_drop.
destruct(Yey y x)as[->|D];[intros[= <-]Q;rewrite E in Q;injection Q as<-;exact A|].
destruct(Yey x y);[congruence|exact(K y b u)].
Qed.
Lemma knows_learn(s:state 64 F)l e a w:knows s l ->eval s e=Some(ValWord w) ->inside a(w2n w) ->knows s(learn e a l).
Proof.
intros K E A;destruct e as[|[]x| | | | | | | | | | |c e k| | |];try exact K.
- exact(knows_put s l x a w K E A).
- destruct c;try exact K;destruct e as[|[]x| | | | | | | | | | | | | |];try exact K;destruct k as[k| | | | | | | | | | | | | | |];try exact K.
cbn[learn];cbv zeta;pose proof(range_sound s l K(Var Local x))as R;cbn[eval]in E,R.
destruct(FLOOKUP(locals s)x)as[v|]eqn:X;[|discriminate E];specialize(R v eq_refl);destruct v as[[y]|?|? ?];try discriminate E.
unfold ranged in R;apply flat_inside in R,A;unfold wordLang.word_sh in E;cbv beta iota delta[ValWord]in E;destruct(andb(negb _)_);[discriminate E|];injection E as<-.
refine(knows_put s l x _ y K X(inside_of _ _ _));cbn[fst snd];rewrite w2n_lsr in A;set(o:=flat(range l(Var Local x)))in*.
pose proof(N.pow_nonzero 2(w2n k)ltac:(lia))as P;pose proof(N.div_mod(w2n y) (2^w2n k)P)as D;pose proof(N.mod_lt(w2n y) (2^w2n k)P).
set(z:=2^w2n k)in*;set(d:=w2n y/z)in*.
assert(fst(flat a)*z<=d*z)by(apply N.mul_le_mono_r;lia);assert(d*z<=snd(flat a)*z)by(apply N.mul_le_mono_r;lia);rewrite(N.mul_comm z d)in D;lia.
Qed.
Lemma below_half_sound a(x:word 64):inside a(w2n x) ->w2n x<half ->inside(below_half a) (w2n x).
Proof.
unfold below_half;intros A B;unfold inside in A;destruct a as[a0 a1];cbn[fst snd]in*;cases_of;cbn[fst snd];apply inside_of;cbn[fst snd];lia.
Qed.
Lemma refine_sound(s:state 64 F)l e w:knows s l ->eval s e=Some(ValWord w) ->knows s(refine e(negb(bool_decide(w=n2w 0)))l).
Proof.
intros K E;destruct e as[| | | | | | | | | | |c a b| | | |];try exact K;cbn[refine];cbn[eval]in E.
destruct(eval s a)as[x|]eqn:A;[|discriminate E];destruct x as[[x]|?|? ?];try discriminate E;destruct(eval s b)as[y|]eqn:B;[|discriminate E].
pose proof(range_sound s l K a _ A)as IA;pose proof(range_sound s l K b _ B)as IB;destruct y as[[y]|?|? ?];try discriminate E;injection E as<-;unfold ranged in IA,IB.
pose proof IA as IA0;apply flat_inside in IA,IB.
replace(negb(bool_decide _))with(word_cmp c x y).
- pose proof(cut_sound c _ _ x y IA IB)as C;destruct(cut c _ _ _)as[p q];destruct C as[C1 C2].
destruct(andb _(andb _ _))eqn:Neg;[|exact(knows_learn s _ a p x(knows_learn s l b q y K B(inside_of q _ C2))A(inside_of p _ C1))].
apply andb_true_iff in Neg as[N1 Neg];apply andb_true_iff in Neg as[N2 N3];destruct c;try discriminate N1;destruct b as[z| | | | | | | | | | | | | | |];try discriminate N3.
cbn[eval]in B;injection B as<-;apply N.eqb_eq in N3;apply negb_true_iff in N2;cbn[word_cmp]in N2.
refine(knows_learn s l a _ x K A(below_half_sound _ x IA0 _)).
rewrite word_lt_Zs in N2;unfold Zs in N2;rewrite N3 in N2;change(INT_MIN 64)with half in N2;destruct(N.leb_spec half(w2n x))as[G|G];[|exact G].
exfalso;revert N2;change(half<=?0)with false;cbv iota;intro N2;apply Z.ltb_ge in N2;pose proof(Ymh x)as Bx;unfold wrap,half in*;change(dimword 64)with 18446744073709551616 in*;lia.
- destruct(word_cmp c x y);symmetry;[destruct(bool_decide _)eqn:Q;[apply bool_decide_spec in Q;apply(f_equal w2n)in Q;vm_compute in Q;discriminate Q|reflexivity]|rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity].
Qed.
Lemma hull_get l m x c:rassoc x(hull l m)=Some c ->exists a b,rassoc x l=Some a/\rassoc x m=Some b/\c=join_rng a b.
Proof.
induction l as[|[y a]r IH];cbn[hull rassoc];[discriminate|];destruct(rassoc y m)as[b|]eqn:M;cbn[rassoc];destruct(Yey x y)as[->|D].
- intros[= <-];exists a,b;auto.
- exact IH.
- intro H;destruct(IH H)as(? & ? &_&Q&_);congruence.
- exact IH.
Qed.
Lemma knows_left s l m:knows s l ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&A&_& ->);apply join_left;exact(K x a u A E). Qed.
Lemma knows_right s l m:knows s m ->knows s(hull l m).
Proof. intros K x c u H E;destruct(hull_get _ _ _ _ H)as(a&b&_&B& ->);apply join_right;exact(K x b u B E). Qed.
Lemma knows_leave(t:state 64 F)l x old:knows t l ->knows(set_locals(res_var(locals t) (x,old))t) (rdrop x l).
Proof.
intros K y a u;rewrite rassoc_drop;cbn[set_locals locals];destruct(Yey x y)as[->|D];[discriminate|intros A E].
refine(K y a u A _);revert E;unfold res_var;destruct old;rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence.
Qed.
End States.
 
Local Arguments N.add:simpl never.
Local Arguments N.max:simpl never.
Record result2:={rc:N;rn:option renv;rb:option renv;rr:option rng}.
Ltac open_rc:=try match goal with|- ?a<=rc {|rc:=?x;rn:=_;rb:=_;rr:=_|}=>change(a<=x)end.
Definition row:=(mlstring*(list rng*(N*rng)))%type.
Definition fit(a p:rng):bool:=orb(andb(fst p<=?fst(flat a)) (snd(flat a)<=?snd p)) (andb(snd p<?fst p) (andb(snd a<?fst a) (andb(fst p<=?fst a) (snd a<=?snd p)))).
Fixpoint fits(args pats:list rng):bool:=match args,pats with[] ,[]=>true|a::r,p::q=>andb(fit a p) (fits r q) |_,_=>false end.
Fixpoint row_of(T:list row)f args:option(N*rng):=match T with[]=>None| (g,(pats,out))::r=>if andb(YgP f g) (fits args pats)then Some out else row_of r f args end.
Fixpoint turns(c:N) (e:exp 64) (step:renv ->option result2) (fuel:nat) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match fuel with O=>None|Datatypes.S n=>match turns c e step n l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end end.
Definition scoped x(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=option_map(rdrop x) (rn r);rb:=option_map(rdrop x) (rb r);rr:=rr r|} end.
Definition charged(c:N) (o:option result2):option result2:=match o with None=>None|Some r=>Some {|rc:=c+rc r;rn:=rn r;rb:=rb r;rr:=rr r|} end.
Definition kept e q(l:renv):renv:=List.filter(fun a=>framed(fst a) (While e q))l.
 
Section Price.
Variable T:mlstring ->list rng ->option(N*rng).
Variable X:exp 64 ->prog 64 ->option N.
Variable fuel:nat.
Fixpoint price(p:prog 64) (l:renv) {struct p}:option result2:=let c:=YI p in match p with|panLang.Skip|Annot _ _|panLang.Store _ _|StoreByte _ _|Assign Global _ _=>Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|}
|Assign Local x e=>Some {|rc:=c;rn:=Some(setr x(range l e)l);rb:=None;rr:=None|}
|Primitive x _ _=>Some {|rc:=c;rn:=Some(setr x top l);rb:=None;rr:=None|}
|Dec x _ e q=>scoped x c(price q(setr x(range l e)l))
|Seq a b=>match price a l with None=>None|Some r=>match rn r with|None=>Some {|rc:=c+rc r;rn:=None;rb:=rb r;rr:=rr r|}
|Some l'=>match price b l' with None=>None|Some q=>Some {|rc:=c+rc r+rc q;rn:=rn q;rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} end end end|If e a b=>let g:=flat(range l e)in if snd g=?0 then charged c(price b(refine e false l))else if 1<=?fst g then charged c(price a(refine e true l))else
match price a(refine e true l),price b(refine e false l)with|Some r,Some q=>Some {|rc:=c+N.max(rc r) (rc q);rn:=join(rn r) (rn q);rb:=join(rb r) (rb q);rr:=join_ret(rr r) (rr q)|} |_,_=>None end|While e q=>match turns c e(price q)fuel l with Some r=>Some r|None=>match X e q with Some n=>Some {|rc:=n;rn:=Some(kept e q l);rb:=None;rr:=Some top|}|None=>None end end|panLang.Break=>Some {|rc:=c;rn:=None;rb:=Some l;rr:=None|}
|panLang.Return e=>Some {|rc:=c;rn:=None;rb:=None;rr:=Some(range l e)|}
|Raise _ _=>Some {|rc:=c;rn:=None;rb:=None;rr:=None|}
|panLang.Call kind f args=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>match kind with|None=>Some {|rc:=c+n;rn:=None;rb:=None;rr:=Some ret|}
|Some(Some(Local,x),None)=>Some {|rc:=c+n;rn:=Some(setr x ret l);rb:=None;rr:=None|}
|Some(_,None)=>Some {|rc:=c+n;rn:=Some l;rb:=None;rr:=None|}
|_=>None end end|DecCall x _ f args q=>match T f(List.map(range l)args)with None=>None|Some(n,ret)=>scoped x(c+n) (price q(setr x ret l))end|_=>None end.
 
Section Sound.
Variable F:Type.
Definition row_ok f args(out:N*rng):Prop:=forall ps body sh,FLOOKUP Yh f=Some(ps,(body,sh)) ->forall(s:state 64 F)vs,mapped s ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged args vs ->forall r t k,evaluate(body,s)=(r,t) ->r<>Some TimeOut ->source_work YI body s=Some k ->k<=fst out/\forall v,r=Some(panSem.Return v) ->ranged(snd out)v.
Definition rows_ok:=forall f args out,T f args=Some out ->row_ok f args out.
Definition loops_ok:=forall e q n,X e q=Some n ->@Yci F YI(While e q)n.
Definition meets(o:result2) (r:option(panSem.result 64)) (t:state 64 F) (k:N):Prop:=k<=rc o/\match r with|None=>exists l,rn o=Some l/\knows t l|Some panSem.Break=>exists l,rb o=Some l/\knows t l|Some(panSem.Return v)=>exists a,rr o=Some a/\ranged a v|Some panSem.Continue=>False|_=>True end.
Hypothesis Ts:rows_ok.
Hypothesis Xs:loops_ok.
Lemma join_l(s:state 64 F)o p l:o=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply knows_left;exact K|reflexivity|exact K]. Qed.
Lemma join_r(s:state 64 F)o p l:p=Some l ->knows s l ->exists m,join o p=Some m/\knows s m.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply knows_right;exact K|reflexivity|exact K]. Qed.
Lemma ret_l o p a v:o=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct p as[m|];cbn;eexists;split;[reflexivity|apply join_left;exact K|reflexivity|exact K]. Qed.
Lemma ret_r o p a v:p=Some a ->ranged a v ->exists b,join_ret o p=Some b/\ranged b v.
Proof. intros ->K;destruct o as[m|];cbn;eexists;split;[reflexivity|apply join_right;exact K|reflexivity|exact K]. Qed.
Lemma filter_get(P:mlstring ->bool)l x:rassoc x(List.filter(fun a=>P(fst a))l)=if P x then rassoc x l else None.
Proof.
induction l as[|[y b]r IH];cbn[List.filter rassoc fst];[destruct(P x);reflexivity|].
destruct(P y)eqn:Q;cbn[rassoc];destruct(Yey x y)as[->|D];rewrite ?Q;try reflexivity;try exact IH.
rewrite IH,Q;reflexivity.
Qed.
Lemma paid_eq n j k:Yji n(Some j)=Some k ->k=n+j.
Proof. intro H;change(Some(n+j)=Some k)in H;congruence. Qed.
Ltac pay W:=match type of W with _=Some ?k=>apply paid_eq in W;subst k end.
Lemma while_not_break e q:forall(s t:state 64 F),evaluate(While e q,s)<>(Some panSem.Break,t).
Proof.
intro s;remember(clock s)as n eqn:C;revert s C;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s C t E;subst n.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval s e)as[[[w]|?|? ?]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(q,dec_clock s))as[[o|]u]eqn:B;[destruct o|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[clock dec_clock set_clock]in Le;exact(IH(clock u)ltac:(lia)u eq_refl t E).
Qed.
Lemma knows_kept(s t:state 64 F)e q l:knows s l ->(forall x,framed x(While e q)=true ->FLOOKUP(locals t)x=FLOOKUP(locals s)x) ->knows t(kept e q l).
Proof.
intros K Same x a u A E;unfold kept in A;rewrite(filter_get(fun x=>framed x(While e q)))in A.
destruct(framed x(While e q))eqn:Fr;[rewrite(Same x Fr)in E;exact(K x a u A E)|discriminate A].
Qed.
Lemma meets_scope x c o r(t:state 64 F)old j k p:meets o r t j ->k<=c+j ->scoped x c(Some o)=Some p ->meets p r(set_locals(res_var(locals t) (x,old))t)k.
Proof.
intros[Le Out]Lk Sc;cbn[scoped]in Sc;injection Sc as<-;split;cbn[rc rn rb rr];[lia|].
destruct r as[[]|];try exact Out;destruct Out as(l&E&K);rewrite E;eexists;split;[reflexivity|apply knows_leave;exact K|reflexivity|apply knows_leave;exact K].
Qed.
Lemma ranges_args(s:state 64 F)l es:knows s l ->forall vs,extra.OPT_MMAP(eval s)es=Some vs ->List.Forall2 ranged(List.map(range l)es)vs.
Proof.
intro K;induction es as[|e r IH];intros vs E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;constructor.
- destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[w|];[|discriminate E];injection E as<-.
constructor;[exact(range_sound s l K e v V)|exact(IH w eq_refl)].
Qed.
Lemma row_paid f args n ret es vs body ls sh(s:state 64 F)l r t k:T f(List.map(range l)es)=Some(n,ret) ->mapped s ->knows s l ->args=es ->extra.OPT_MMAP(eval s)es=Some vs ->lookup_code Yh f vs=Some(body,(ls,sh)) ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->k<=n/\forall v,r=Some(panSem.Return v) ->ranged ret v.
Proof.
intros R M K _ V L Run Nt W;pose proof(ranges_args s l es K vs V)as A.
unfold lookup_code in L;destruct(FLOOKUP Yh f)as[[ps[b sh']]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:C;[|discriminate L];injection L as<- <- <-;apply andb_true_iff in C as[_ Sh];apply bool_decide_spec in Sh.
refine(Ts f _(n,ret)R ps b sh' D(set_locals _(dec_clock s))vs M eq_refl _ A r t k Run Nt W).
clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]].
Qed.
Definition turn_once c e(step next:renv ->option result2) (l:renv):option result2:=let g:=flat(range l e)in if snd g=?0 then Some {|rc:=c;rn:=Some l;rb:=None;rr:=None|} else
match step(refine e true l)with None=>None|Some b=>let out:=if 1<=?fst g then None else Some(refine e false l)in
match rn b with|None=>Some {|rc:=c+rc b;rn:=join out(rb b);rb:=None;rr:=rr b|}
|Some l'=>match next l' with None=>None|Some r=>Some {|rc:=c+rc b+rc r;rn:=join(join out(rb b)) (rn r);rb:=None;rr:=join_ret(rr b) (rr r)|} end end end.
Lemma turns_once c e step n l:turns c e step n l=turn_once c e step(match n with O=>fun _=>None|Datatypes.S m=>turns c e step m end)l.
Proof. destruct n;reflexivity. Qed.
Definition sound_for p(g:renv ->option result2):=forall(s:state 64 F)l o,mapped s ->knows s l ->g l=Some o ->forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->meets o r t k.
Lemma once_sound e q step next:sound_for q step ->sound_for(While e q)next ->sound_for(While e q) (turn_once(YI(While e q))e step next).
Proof.
intros Step Next s l o M K Q r t k E Nt W;unfold turn_once in Q;set(c:=YI(While e q))in*.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;fold c in W.
pose proof(range_sound s l K e)as Rg.
assert(Stop:c<=rc o).
{ destruct(snd(flat(range l e))=?0);[injection Q as<-;cbn;lia|];destruct(step _)as[b|];[|discriminate Q];destruct(rn b);[|injection Q as<-;cbn;lia].
destruct(next _);[injection Q as<-;cbn;lia|discriminate Q]. }
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb andb]in E,W,Kr.
{ apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg;injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|].
destruct(N.eqb_spec(snd(flat(range l e)))0);[injection Q as<-;exists l;auto|];destruct(step _)as[b|];[|discriminate Q].
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|];destruct(join_l s _(rb b)_ eq_refl Kr)as(m&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l s _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m(conj E1 K1))]. }
assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|];cbn[negb andb]in W.
destruct(N.eqb_spec(snd(flat(range l e)))0)as[Z0|_];[lia|];destruct(step _)as[b|]eqn:Sb;[|discriminate Q].
destruct(evaluate(q,dec_clock s))as[ob u]eqn:B;rewrite<-Ya7 in W;destruct(YaL YI q(dec_clock s))as[j J];rewrite J in W.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Step(dec_clock s)_ b M Kr Sb ob u j B No J)as[Lb Out];pose proof(YQ _ _ _ _ B(M:mapped(dec_clock s)))as Mu.
destruct(YaL YI(While e q)u)as[h Hh].
set(out:=if 1<=?fst(flat(range l e))then None else Some(refine e false l))in*.
assert(Bd:c+j<=rc o)by(destruct(rn b);[destruct(next _);[|discriminate Q]|];injection Q as<-;cbn;lia).
destruct ob as[ob|];[destruct ob|];cbn[Yk8]in W;cbn beta iota in Out;try contradiction;try solve[injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|exact I]].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(m&Em&Km);destruct(join_r u out _ m Em Km)as(m1&E1&K1).
destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rn];[destruct(join_l u _(rn p)_ E1 K1)as(m2&E2&K2);exact(ex_intro _ m2(conj E2 K2))|exact(ex_intro _ m1(conj E1 K1))].
- injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Bd|].
destruct Out as(a&Ea&Ra);destruct(rn b);[destruct(next _)as[p|];[|discriminate Q]|];injection Q as<-;cbn[rr];[exact(ret_l _(rr p)a _ Ea Ra)|exact(ex_intro _ a(conj Ea Ra))].
- rewrite Hh in W;pay W;destruct Out as(l' &E' &K');rewrite E' in Q;destruct(next l')as[p|]eqn:Np;[|discriminate Q].
pose proof(Next u l' p Mu K' Np r t h E Nt Hh)as[Lh Oh];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Oh.
+destruct Oh as(m&Em&Km).
exfalso;exact(while_not_break _ _ _ _ E).
+destruct Oh as(a&Ea&Ra);exact(ret_r(rr b)_ a _ Ea Ra).
+destruct Oh as(m&Em&Km);exact(join_r t _ _ m Em Km).
Qed.
Lemma turns_sound e q step n:sound_for q step ->sound_for(While e q) (turns(YI(While e q))e step n).
Proof.
intro Step;induction n as[|n IH];intros s l o M K Q;rewrite turns_once in Q;[refine(once_sound e q step(fun _=>None)Step _ s l o M K Q);intros ? ? ? ? ? H;discriminate H|exact(once_sound e q step _ Step IH s l o M K Q)].
Qed.
Ltac done_with t:=split;[open_rc;lia|t].
Theorem price_sound:forall p,sound_for p(price p).
Proof.
fix IH 1;intros p s l o M K Q r t k E Nt W;destruct p as[|x sh e p|vk x e|x op es|d e|d e|d e|p q|e p q|e p| | |kind f args|x sh f args p|f e1 e2 e3 e4|x e|e|op vk x e|op d e| |n1 n2];cbn[price]in Q;cbv zeta in Q;try discriminate Q.
9:{ destruct(turns _ _ _ _ _)as[o'|]eqn:Tq;[injection Q as ->;exact(turns_sound e p(price p)fuel(IH p)s l o M K Tq r t k E Nt W)|].
destruct(X e p)as[n|]eqn:Xq;[|discriminate Q].
injection Q as<-;split;[exact(Xs e p n Xq s r t k M E Nt W)|].
destruct r as[[]|];try exact I;[destruct(while_not_break _ _ _ _ E)|destruct(QPk.YaIR _ _ _ _ E)|exists top;split;[reflexivity|apply top_all]|].
eexists;split;[reflexivity|];refine(knows_kept s t e p l K _);intros x Fr;exact(Ybi x(While e p)Fr s t None E Logic.I). }
all:rewrite Ya7 in W;rewrite evaluate_eqn in E;cbn[work_layer]in W;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(Dec x sh e p)+rc p0)by(injection Q as<-;reflexivity).
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;pay W;done_with ltac:(exact I)].
rewrite<-Ya7 in W;change(set_locals(locals s|+ (x,v))s)with(set_var x v s)in W,E.
destruct(YaL YI p(set_var x v s))as[j J];rewrite J in W;pay W.
destruct(evaluate(p,set_var x v s))as[ob u]eqn:B;injection E as<- <-.
refine(meets_scope x _ p0 ob u _ j _ o _ _ Q);[|apply N.le_refl].
exact(IH p(set_var x v s)_ p0 M(knows_set s l x _ v K(range_sound s l K e v V))P ob u j B Nt J).
- destruct vk;injection Q as<-;(destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;done_with ltac:(exact I)]);
(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;done_with ltac:(exact I)]);injection E as<- <-;pay W;cbn[set_kvar].
+done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x _ v K(range_sound s l K e v V))].
+done_with ltac:(exists l;split;[reflexivity|exact K]).
- injection Q as<-;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(pan_primop op vs)as[v|];[|injection E as<- <-;pay W;done_with ltac:(exact I)].
destruct(is_valid_value _ _ _ _);injection E as<- <-;pay W;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(knows_set s l x top v K(top_all v))].
- injection Q as<-;assert(k=YI(panLang.Store d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[v|];[|injection E as<- <-;done_with ltac:(exact I)].
destruct(mem_stores _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- injection Q as<-;assert(k=YI(StoreByte d e))as ->by(pay W;lia).
destruct(eval s d)as[[[c]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(eval s e)as[[[v]|?|? ?]|];try(injection E as<- <-;done_with ltac:(exact I)).
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;done_with ltac:(first[exact I|exists l;split;[reflexivity|exact K]]).
- destruct(price p l)as[a|]eqn:Pa;[|discriminate Q].
destruct(evaluate(p,s))as[ob u]eqn:A;destruct(YaL YI p s)as[j J].
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(IH p s l a M K Pa ob u j A No J)as[La Out].
assert(Lo:YI(Seq p q)+rc a<=rc o)by(destruct(rn a);[destruct(price q _);[|discriminate Q]|];injection Q as<-;open_rc;lia).
destruct ob as[ob|].
+cbn beta iota in W;rewrite<-?Ya7,J in W;injection E as<- <-;pay W;split;[lia|].
destruct ob;try exact Out;destruct Out as(m&Em&Km);
(destruct(rn a);[destruct(price q _)as[b|];[|discriminate Q]|];injection Q as<-;cbn[rb rr];
[first[exact(join_l u _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)]|exact(ex_intro _ m(conj Em Km))]).
+cbn beta iota in W;rewrite<-?Ya7,J in W;destruct(YaL YI q u)as[h Hh];rewrite Hh in W;pay W.
destruct Out as(l' &El&Kl);rewrite El in Q;destruct(price q l')as[b|]eqn:Pb;[|discriminate Q].
pose proof(IH q u l' b(YQ _ _ _ _ A M)Kl Pb r t h E Nt Hh)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)].
- assert(Stop:YI(If e p q)<=rc o).
{ destruct(snd(flat(range l e))=?0);[destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(1<=?fst(flat(range l e)));[destruct(price p _);[injection Q as<-;cbn;lia|discriminate Q]|].
destruct(price p _);[|discriminate Q];destruct(price q _);[injection Q as<-;cbn;lia|discriminate Q]. }
pose proof(range_sound s l K e)as Rg.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]];specialize(Rg v eq_refl).
destruct v as[[w]|vs|nm fs];try(injection E as<- <-;pay W;rewrite N.add_0_r;split;[exact Stop|exact I]);unfold ranged in Rg;apply flat_inside in Rg.
pose proof(refine_sound s l e w K V)as Kr;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E,W,Kr;rewrite<-Ya7 in W.
+apply bool_decide_spec in Z;subst w;change(w2n(n2w 0:word 64))with 0 in Rg.
destruct(YaL YI q s)as[j J];rewrite J in W;pay W;pose proof(IH q s(refine e false l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0).
{ destruct(price q _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(N.leb_spec 1(fst(flat(range l e))));[lia|].
destruct(price p _)as[a|];[|discriminate Q];destruct(price q _)as[b|]eqn:Pb;[|discriminate Q].
destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_r t(rb a)_ m Em Km)|exact(ret_r(rr a)_ m _ Em Km)|exact(join_r t(rn a)_ m Em Km)].
+assert(W1:1<=w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q0|];[apply w2n_eq_0 in Q0;rewrite Q0,(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|lia]).
destruct(YaL YI p s)as[j J];rewrite J in W;pay W;pose proof(IH p s(refine e true l))as G.
destruct(N.eqb_spec(snd(flat(range l e)))0);[lia|].
destruct(1<=?fst(flat(range l e))).
{ destruct(price p _)as[b|]eqn:Pb;[|discriminate Q];destruct(G b M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|exact Out]. }
destruct(price p _)as[a|]eqn:Pa;[|discriminate Q];destruct(price q _)as[b|];[|discriminate Q].
destruct(G a M Kr eq_refl r t j E Nt J)as[Lb Out];injection Q as<-;split;[open_rc;lia|cbn[rn rb rr]].
destruct r as[[]|];try exact Out;destruct Out as(m&Em&Km);[exact(join_l t _(rb b)m Em Km)|exact(ret_l _(rr b)m _ Em Km)|exact(join_l t _(rn b)m Em Km)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
- unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
assert(Hx:YI(panLang.Call kind f args)+n<=rc o)by(destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;open_rc;lia).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls sh]]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls sh s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
2:{ destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection E as<- <-;pay W;split;try lia;exact I. }
destruct(negb _);[injection E as<- <-;pay W;split;[lia|exact I]|].
specialize(Out _ eq_refl).
destruct kind as[[[[[]x]|] [h|]]|];try discriminate Q;injection Q as<-;try(destruct(is_valid_value _ _ _ _);[|injection E as<- <-;pay W;split;[lia|exact I]]);injection E as<- <-;pay W;(split;[lia|cbn[rn rr]]);
(eexists;split;[reflexivity|]);first[exact Out|exact K|exact(knows_set(set_locals(locals s)u)l x ret _ K Out)].
- unfold YhX in W;destruct(T f _)as[[n ret]|]eqn:Rw;[|discriminate Q].
destruct(price p _)as[p0|]eqn:P;[|discriminate Q];assert(Lo:rc o=YI(DecCall x sh f args p)+n+rc p0)by(injection Q as<-;reflexivity).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as<- <-;pay W;split;[lia|exact I]].
rewrite(proj1 M)in E,W;destruct(lookup_code Yh f vs)as[[body[ls ret']]|]eqn:L;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(clock s=?0)eqn:C;[injection E as<- <-;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(body,set_locals ls(dec_clock s)))as[ob u]eqn:B.
assert(No:ob<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(YaL YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(row_paid f args n ret args vs body ls ret' s l ob u j Rw M K eq_refl Args L B No J)as[Ln Out].
destruct ob as[ob|];[destruct ob|];cbn beta iota in W;try solve[injection E as<- <-;pay W;split;[lia|exact I]].
specialize(Out _ eq_refl).
destruct(bool_decide(shape_of v=sh));cbn[andb]in E,W;[|injection E as<- <-;pay W;split;[lia|exact I]].
destruct(bool_decide(shape_of v=ret'));[|injection E as<- <-;pay W;split;[lia|exact I]].
cbn beta iota in E,W.
destruct(YaL YI p(set_var x v(set_locals(locals s)u)))as[h Hh];rewrite Hh in W;pay W.
change(set_locals(locals(set_locals(locals s)u) |+ (x,v)) (set_locals(locals s)u))with(set_var x v(set_locals(locals s)u))in E.
destruct(evaluate(p,_))as[z y]eqn:Ev;injection E as<- <-.
refine(meets_scope x _ p0 z y _ h _ o _ _ Q);[|lia].
exact(IH p(set_var x v(set_locals(locals s)u))_ p0(YQ _ _ _ _ B M) (knows_set(set_locals(locals s)u)l x ret v K Out)P z y h Ev Nt Hh).
- injection Q as<-;pay W;destruct(FLOOKUP _ _);[destruct(eval s e);[destruct(andb _ _)|]|];injection E as<- <-;done_with ltac:(exact I).
- injection Q as<-;pay W;destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;done_with ltac:(exact I)].
destruct(_<=? _)%N;injection E as<- <-;[|done_with ltac:(exact I)].
done_with ltac:(idtac);eexists;split;[reflexivity|exact(range_sound s l K e v V)].
- injection Q as<-;injection E as<- <-;pay W;done_with ltac:(exists l;auto).
Qed.
End Sound.
End Price.
 
Definition known(m:Yos) (T:list row)f args:option(N*rng):=match row_of T f args with Some r=>Some r|None=>match YaW m f with Some n=>Some(n,top)|None=>None end end.
Definition loop_price(m:Yos)e q:=YdL(YaW m) (While e q).
Definition body_price m T n p l:=price(known m T) (loop_price m)n p l.
 
Fixpoint distinct(l:list mlstring):bool:=match l with[]=>true|x::r=>andb(negb(List.existsb(YgP x)r)) (distinct r)end.
 
Definition sink T n(m:Yos)f:Yos:=match FLOOKUP Yh f with None=>m|Some(ps,(p,_))=>match body_price m T n p[]with None=>m|Some o=>match YaW m f with Some old=>if rc o<?old then m|+ (f,rc o)else m|None=>m|+ (f,rc o)end end end.
Section Tables.
Variable F:Type.
Definition row_fine(a:row):=row_ok F(fst a) (fst(snd a)) (snd(snd a)).
Lemma fit_sound a p(c:word 64):fit a p=true ->inside a(w2n c) ->inside p(w2n c).
Proof.
unfold fit;intros H A;apply orb_true_iff in H as[H|H].
- apply andb_true_iff in H as[H0 H1];apply N.leb_le in H0,H1;pose proof(flat_inside a c A);apply inside_of;lia.
- apply andb_true_iff in H as[H0 H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3];apply N.ltb_lt in H0,H1;apply N.leb_le in H2,H3.
unfold inside in*;destruct(N.leb_spec(fst a) (snd a)),(N.leb_spec(fst p) (snd p));lia.
Qed.
Lemma fits_sound args pats vs:fits args pats=true ->List.Forall2 ranged args vs ->List.Forall2 ranged pats vs.
Proof.
revert args vs;induction pats as[|p q IH];intros[|a r]vs H V;cbn[fits]in H;try discriminate H;[exact V|].
apply andb_true_iff in H as[H H2];inversion V as[|? v ? w V0 Vr];subst.
constructor;[|exact(IH r w H2 Vr)];unfold ranged in*;destruct v as[[c]|?|? ?];try exact I;exact(fit_sound a p c H V0).
Qed.
Lemma known_ok m T:@Ydt F(YaW m) ->List.Forall row_fine T ->rows_ok(known m T)F.
Proof.
intros Env All f args out H;unfold known in H;destruct(row_of T f args)as[r0|]eqn:Q.
- injection H as ->;induction All as[|[g[pats o]]T' Hd _ IH];cbn[row_of]in Q;[discriminate Q|].
destruct(Yey f g)as[->|D];cbn[andb]in Q;[|exact(IH Q)].
destruct(fits args pats)eqn:Ft;[|exact(IH Q)];injection Q as ->.
intros ps body sh L s vs M Loc Sh V;exact(Hd ps body sh L s vs M Loc Sh(fits_sound _ _ _ Ft V)).
- destruct(YaW m f)as[n|]eqn:P;[|discriminate H];injection H as<-.
intros ps body sh L s vs M Loc Sh V r t k E Nt W;split;[exact(Env f ps body sh n L P s r t k M E Nt W)|intros v _;apply top_all].
Qed.
Lemma loop_ok m:@Ydt F(YaW m) ->loops_ok(loop_price m)F.
Proof. intros Env e q n Q;exact(Ye8 _ Env _ _ Q). Qed.
Lemma knows_none(s:state 64 F):knows s[].
Proof. intros x a u H;discriminate H. Qed.
Lemma updates_other(ps:list mlstring) (vs:list(panSem.v 64))x:List.existsb(YgP x)ps=false ->forall m:fmap mlstring(panSem.v 64),FLOOKUP(m|++ZIP(ps,vs))x=FLOOKUP m x.
Proof.
revert vs;induction ps as[|p ps IH];intros vs D m;[destruct vs;reflexivity|];destruct vs as[|v vs];[reflexivity|].
cbn[List.existsb]in D;apply orb_false_iff in D as[D0 D];cbn[ZIP];rewrite(proj2(FUPDATE_LIST_THM _)),(IH vs D),FLOOKUP_UPDATE.
destruct(Yey x p);[discriminate D0|destruct(decide _);congruence].
Qed.
Lemma knows_args ps args vs(s:state 64 F):distinct ps=true ->List.Forall2 ranged args vs ->List.length ps=List.length args ->locals s=FEMPTY|++ZIP(ps,vs) ->knows s(List.combine ps args).
Proof.
intros Di V Le Loc x a u A E;rewrite Loc in E;revert E;generalize(FEMPTY:fmap mlstring(panSem.v 64)).
clear Loc;revert args vs Di V Le A;induction ps as[|p ps IH];intros args vs Di V Le A m E;[discriminate A|].
destruct args as[|b args];[discriminate Le|];inversion V as[|? v ? w V0 Vr];subst;cbn[List.combine rassoc distinct]in A,Di;apply andb_true_iff in Di as[Dp Di].
cbn[ZIP]in E;rewrite(proj2(FUPDATE_LIST_THM _))in E;destruct(Yey x p)as[->|D].
- injection A as<-;apply negb_true_iff in Dp;rewrite(updates_other ps w p Dp),FLOOKUP_UPDATE in E;destruct(decide(p=p));[injection E as<-;exact V0|congruence].
- injection Le as Le;exact(IH args w Di Vr Le A _ E).
Qed.
Lemma sink_sound T n m f:@Ydt F(YaW m) ->List.Forall row_fine T ->@Ydt F(YaW(sink T n m f)).
Proof.
intros Env All;unfold sink;destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|exact Env].
destruct(body_price _ _ _ _ _)as[o|]eqn:B;[|exact Env].
assert(P:@Ydt F(YaW(m|+ (f,rc o)))).
{ refine(Ymx m f ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok m T Env All) (loop_ok m Env)p s[]o M(knows_none s)B r t k E Nt W)). }
destruct(YaW m f)as[old|];[destruct(_<?_);[exact P|exact Env]|exact P].
Qed.
End Tables.
End QdwB.
Module QdwC.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QdwB QdJl.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
 
Definition op_num(f:asm.binop):N:=match f with asm.Add=>1|asm.Sub=>2|asm.And=>3|asm.Or=>4|_=>0 end.
Definition cmp_num(f:asm.cmp):N:=match f with asm.Equal=>1|asm.Lower=>2|_=>0 end.
Definition shift_num(f:ast.shift):N:=match f with ast.Lsl=>1|ast.Lsr=>2|_=>0 end.
Definition same_num(a b:N):bool:=andb(negb(a=?0)) (a=?b).
Definition two(l:list(exp 64)):option(exp 64*exp 64):=match l with p::r=>match r with q::t=>match t with[]=>Some(p,q)|_=>None end|_=>None end|_=>None end.
Fixpoint exp_same(a b:exp 64):bool:=match a with|panLang.Const c=>match b with panLang.Const d=>w2n c=?w2n d|_=>false end|Var Local x=>match b with Var Local y=>YgP x y|_=>false end|Op f l=>match b with Op g m=>andb(same_num(op_num f) (op_num g)) (match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end)|_=>false end|Panop f l=>match b with Panop g m=>match two m with Some(r,s)=>match l with p::t=>match t with q::t'=>match t' with[]=>andb(exp_same p r) (exp_same q s)|_=>false end|_=>false end|_=>false end|None=>false end|_=>false end|Cmp f p q=>match b with Cmp g r s=>andb(same_num(cmp_num f) (cmp_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|panLang.Shift f p q=>match b with panLang.Shift g r s=>andb(same_num(shift_num f) (shift_num g)) (andb(exp_same p r) (exp_same q s))|_=>false end|_=>false end.
Fixpoint prog_same(a b:prog 64):bool:=match a with|panLang.Skip=>match b with panLang.Skip=>true|_=>false end|Assign Local x e=>match b with Assign Local y f=>andb(YgP x y) (exp_same e f)|_=>false end|Seq p q=>match b with Seq r s=>andb(prog_same p r) (prog_same q s)|_=>false end|If e p q=>match b with If f r s=>andb(exp_same e f) (andb(prog_same p r) (prog_same q s))|_=>false end|_=>false end.
Lemma same_num_eq a b:same_num a b=true ->a=b/\a<>0.
Proof. unfold same_num;intro H;apply andb_true_iff in H as[H0 H];apply N.eqb_eq in H;apply negb_true_iff,N.eqb_neq in H0;split;assumption. Qed.
Lemma two_eq l r s:two l=Some(r,s) ->l=[r;s].
Proof. destruct l as[|p[|q[|? ?]]];cbn;intro H;try discriminate H;injection H as<- <-;reflexivity. Qed.
Lemma exp_same_eq:forall a b,exp_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a as[c|k x|es|i e|n fs|n e|sh e|e|e|f es|f es|f p q|f p q| | |];cbn[exp_same]in H;try discriminate H.
- destruct b as[d| | | | | | | | | | | | | | |];try discriminate H;apply N.eqb_eq in H;f_equal;apply word_eq_w2n;exact H.
- destruct k;[|discriminate H];destruct b as[|[]y| | | | | | | | | | | | | |];try discriminate H;destruct(Yey x y);[congruence|discriminate H].
- destruct b as[| | | | | | | | |g m| | | | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z].
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | |g m| | | | |];try discriminate H.
destruct(two m)as[[r s]|]eqn:M;[|discriminate H];apply two_eq in M;subst m;destruct es as[|p[|q[|? ?]]];try discriminate H.
apply andb_true_iff in H as[H1 H2];rewrite(IH p r H1),(IH q s H2);destruct f,g;reflexivity.
- destruct b as[| | | | | | | | | | |g r s| | | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
- destruct b as[| | | | | | | | | | | |g r s| | |];try discriminate H;apply andb_true_iff in H as[H0 H];apply same_num_eq in H0 as[H0 Z];apply andb_true_iff in H as[H1 H2].
rewrite(IH p r H1),(IH q s H2);f_equal;destruct f,g;cbn in H0,Z;congruence.
Qed.
Lemma prog_same_eq:forall a b,prog_same a b=true ->a=b.
Proof.
fix IH 1;intros a b H;destruct a;cbn[prog_same]in H;try discriminate H;try(match goal with k:varkind|- _=>destruct k end;try discriminate H);destruct b;try discriminate H;try reflexivity;try(match goal with k:varkind|- _=>destruct k end;try discriminate H).
all:repeat match goal with H:andb _ _=true|- _=>apply andb_true_iff in H as[? ?]end;repeat match goal with H:exp_same _ _=true|- _=>apply exp_same_eq in H;subst|H:prog_same _ _=true|- _=>apply IH in H;subst|H:YgP ?x ?y=true|- _=>destruct(Yey x y);[subst|discriminate H]end;reflexivity.
Qed.
Definition text:=((exp 64*prog 64)*N)%type.
Fixpoint text_price(L:list text)e q:option N:=match L with[]=>None|((f,r),n)::t=>if andb(exp_same f e) (prog_same r q)then Some n else text_price t e q end.
Definition any_loop L m e q:=match text_price L e q with Some n=>Some n|None=>loop_price m e q end.
 
Inductive step:=Sink(n:nat) (f:string)|Row(n:nat) (f:string) (args:list rng).
Definition state2:=(Yos*list row)%type.
Definition plan_price(L:list text) (a:state2)n p l:=price(known(fst a) (snd a)) (any_loop L(fst a))n p l.
Definition take(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p[]with None=>a|Some o=>match YaW(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match plan_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Definition texts_ok:=List.Forall(fun a:text=>@Yci F YI(While(fst(fst a)) (snd(fst a))) (snd a))L.
Hypothesis Ls:texts_ok.
Definition good(a:state2):Prop:=@Ydt F(YaW(fst a)) /\List.Forall(row_fine F) (snd a).
Lemma any_loop_ok m:@Ydt F(YaW m) ->loops_ok(any_loop L m)F.
Proof.
intros Env e q n Q;unfold any_loop in Q;destruct(text_price L e q)as[k|]eqn:P;[|exact(loop_ok F m Env e q n Q)].
injection Q as<-;induction Ls as[|[[f r]c]t Hd _ IH];cbn[text_price]in P;[discriminate P|].
destruct(andb _ _)eqn:S;[|exact(IH Ls P)];injection P as<-;apply andb_true_iff in S as[S1 S2];apply exp_same_eq in S1;apply prog_same_eq in S2;subst;exact Hd.
Qed.
Lemma take_good a x:good a ->good(take L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take];destruct(FLOOKUP Yh(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(plan_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydt F(YaW(fst a|+ (strlit f,rc o)))).
{ refine(Ymx(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s[]o M(knows_none F s)B r t k E Nt W)). }
destruct(YaW(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(price_sound _ _ n F(known_ok F(fst a) (snd a)Env All) (any_loop_ok(fst a)Env)p s _ o M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
Theorem plan_good xs a:good a ->good(List.fold_left(take L)xs a).
Proof. revert a;induction xs as[|x xs IH];intros a G;[exact G|exact(IH _(take_good a x G))]. Qed.
End Sound.
Definition trial_text:list text:=[((YkaU,YkaX),Ykae)].
Lemma trial_text_ok F:texts_ok F trial_text.
Proof. constructor;[exact(Ykaf F)|constructor]. Qed.
End QdwC.
Module QdwD.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QbM QcB Qa5U QjJ QdJl QnX QdJv QdJw.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work YK4 length_state.
Import QdpI QdpQ.
Definition economical:=leaves|+ (strlit "memzero",QdVt.zero) |+ (strlit "memcpy",QdVt.copy).
Lemma economical_ok {F}:@Ydt F(YaW economical).
Proof.
intros f ps p sh n Decl Lookup.
unfold economical,YaW in Lookup;rewrite FLOOKUP_UPDATE in Lookup.
destruct(decide _)as[A|C].
- subst f;injection Lookup as<-;exact(QdVt.YkRw F ps p sh Decl).
- rewrite FLOOKUP_UPDATE in Lookup;destruct(decide _)as[A|Z].
+subst f;injection Lookup as<-;exact(QdVt.zero_bound F ps p sh Decl).
+exact(Yd5S _ _ _ _ _ Decl Lookup).
Qed.
Import QdwA QdwB QdwC.
Definition compact_tree:list step:=[Row 8 "max" [(0,3);(0,3)];Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];Row 10 "alloc" [(0,256)];Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition buckets lo hi d:=List.fold_left(take[]) (List.app(List.firstn 4 compact_tree) [Row 12 "merkleize" [top;(lo,hi);(0,8);top]]) (economical,[Ylx0 lo d;log_row]).
Lemma Ylx2 F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->good F(buckets lo hi d).
Proof.
intros A B C;unfold buckets;apply(plan_good F[] (List.Forall_nil _)).
split;[apply economical_ok|constructor;[exact(Ylx1 F lo d A B C)|constructor;[exact(Yll0 F)|constructor]]].
Qed.
Definition Ylx3:=200000.
Lemma branch F lo hi d:lo<=8 ->d<=3 ->(d=0 \/ (d=1/\2<=lo) \/ (d=2/\3<=lo) \/ (d=3/\5<=lo)) ->
(let z:=buckets lo hi d in exists k,k<=Ylx3/\ known(fst z)(snd z) (strlit "merkleize") [top;(lo,hi);(0,8);top]=Some(k,(0,0))) ->row_ok F(strlit "merkleize") [top;(lo,hi);(0,8);top] (Ylx3,(0,0)).
Proof.
intros A B C(k&Le&Eq).
destruct(Ylx2 F lo hi d A B C)as(G&T).
intros ps p sh Decl s vs M L Sh R r t j E N W.
destruct(known_ok F _ _ G T _ _ _ Eq ps p sh Decl s vs M L Sh R r t j E N W)as(P&Q).
split;[exact(N.le_trans _ k _ P Le)|exact Q].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=Ylx3.
Definition Ylx4:row:=(strlit "merkleize",(small_args,(small_price,(0,0)))).
Lemma Ylx5 F:row_fine F Ylx4.
Proof.
change(row_ok F(strlit "merkleize") [top;(0,8);(0,8);top] (Ylx3,(0,0))).
intros ps p sh Decl s vs M L Sh R.
assert(C:forall v,ranged(0,8)v->ranged(0,1)v \/ranged(2,2)v \/ranged(3,4)v \/ranged(5,8)v).
{ intros[[w]| |]H;[|left;exact I|left;exact I].
change(inside(0,8)(w2n w))in H;apply Ykcs in H;[|lia].
destruct(N.le_gt_cases(w2n w)1)as[H1|H1];[left|right;destruct(N.le_gt_cases(w2n w)2)as[H2|H2];[left|right;destruct(N.le_gt_cases(w2n w)4)as[H4|H4];[left|right]]];cbn[ranged];apply inside_of;cbn[fst snd];lia. }
inversion R as[|? v ? tail H Rest];subst.
inversion Rest as[|? y ? ys H1 T];subst.
destruct(C y H1)as[Y|[Y|[Y|Y]]].
- refine(branch F 0 1 0 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 168625;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 2 2 1 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 146532;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 3 4 2 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 132935;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
- refine(branch F 5 8 3 ltac:(lia)ltac:(lia)ltac:(lia)_ ps p sh Decl s _ M L Sh _).
+exists 119338;vm_compute;split;[discriminate|reflexivity].
+constructor;[exact H|constructor;[exact Y|exact T]].
Qed.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof. apply Ykcm;exact(Ylx5 F). Qed.
Definition tree_state:state2:=(economical,Ylx4::snd QdpW.tree_state).
Lemma compact_good F:good F tree_state.
Proof. split;[apply economical_ok|constructor;[apply Ylx5|exact(proj2(QdpW.compact_good F))]]. Qed.
End QdwD.
Module QdwE.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk QdIq QdMl QdUC.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdWC QdWD.
Import QdWE.
Import QdWF QdWG QdWH QdWI QdWJ.
Import QdWK QdWL QdWM QdWO QwV.
Import QdJw QjJ QdpP QdwD.
Local Transparent Yh guestAst.
Lemma vector_decl:YlN(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yi guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygf 100);(strlit "heap_release",Ygf 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YlDS);(strlit "memzero",YlDS)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YkS3 F).
- exact(YkS4 F).
- exact(Ylkz F).
- exact(small_good F).
- exact(YlDT F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPm F)).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(500000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(Ykcn F(strlit "htr_bytes_vector") [top;(0,96);top]500000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply Ykcs in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YlDS;cbn[Yi body].
Ltac finish X R:=try solve[apply X;unfold small_price,Ylx3,after in*;lia|apply R;[unfold small_price,Ylx3,after in*;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import QbM QcB QdpI QnX QdpQ.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(economical,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydt F(YaW fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(economical,vector_row::snd tree_state)_)).
split;[apply economical_ok|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaW fast_leaves)Ylkn.
End QdwE.
Module QdwF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdpV QdpL QdpN QdpO QdwE.
Definition selected_call f:prog 64:=Call(Some(None,None))f YSO.
Definition selected_price f:=YdL(YaW fast_leaves)(selected_call f).
Import ListNotations.
Definition single_fee:N:=Eval vm_compute in 60+List.fold_right N.max 0(List.map(fun f=>match selected_price(strlit f)with Some k=>k|None=>0 end) ["htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
Print single_fee.
Lemma picked_fine {F} w f(s:state 64 F)r t k:pick w YVA=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->mapped s ->Ya s YEs w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaL YI(selected_call f)s)as(j&J).
destruct(Ylkv YSO w f YVA s j K P J)as(l&T&H).
unfold rb in*;rewrite W in T;injection T as<-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YkqN YSO w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye8 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma one_kind {F} w f:pick w YVA=Some f ->List.In(f,1%nat)YSk ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->forall s:state 64 F,mapped s->Ya s YEs w->QcT.YbM s request_loop(Ylkp rg rb single_fee).
Proof.
intros P In Bound;refine(Ylkq rg rb single_fee(fun u:state 64 F=>Ya u YEs w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YkqN YSO w f _ a Ka P)in E.
refine(Ykp5 YSk f YSO i_key(Var Local YkqC)32 1(fun u=>Ya u YEs w)Ykoy In(proj2 QdLT.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybi YEs(counted_call f YSO i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(Ykp6 _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.
Definition dispatch_loop_cost:=Ylkp rg rb single_fee.
Definition Ylx6 {F}(s:state 64 F):=exists c,c<=4/\Ya s YEs(n2w c).
Lemma request_loop_work {F}(s:state 64 F):mapped s->Ylx6 s->QcT.YbM s request_loop dispatch_loop_cost.
Proof.
intros M(c&B&K).
assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exact(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ykq5 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Ykq6 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ykq7 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ykq8 ltac:(vm_compute;discriminate)s M K).
- exact(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ykq9 ltac:(vm_compute;discriminate)s M K).
Qed.
End QdwF.
Module QdwG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QU QoP Qv8.
Import Ast.
Local Opaque Yh evaluate source_work.
Definition keyed {F} k w p n:=forall s:state 64 F,mapped s->Ya s k w->YbM s p n.
Lemma Ylx7 {F} k w c a b x sh f args tail:
@Ydt F c->c f=Some a->x<>k->@keyed F k w tail b->
@keyed F k w(DecCall x sh f args tail) (YI(DecCall x sh f args tail)+(a+b)).
Proof.
intros Env Price Ne Rest s M K.
apply QdYP.bound_call_args;[exact M| |].
- intros vs p ls rt A L;unfold lookup_code in L.
destruct(FLOOKUP Yh f)as[[ps[q ret]]|]eqn:D;[|discriminate].
destruct(andb _ _);[|discriminate];injection L as<- _ _.
intros r t j;exact(Env _ _ _ _ _ D Price(set_locals ls(dec_clock s))r t j M).
- intros v u Mu;apply Rest;[exact Mu|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
Lemma Ylx8 {F} k w b x sh e tail:x<>k->@keyed F k w tail b->
@keyed F k w(Dec x sh e tail) ((1+operand_steps e)+b).
Proof.
intros Ne Rest s M K r t j E G W;refine(Yq4 _ _ _ _ _ _ _ _ _ _ E G W).
intros v _ u o h;apply Rest;[exact M|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact K].
Qed.
End QdwG.
Module QdwH.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QU QoP Qv8.
Import Ast.
Import QcB QdwF QdwG QdLT QdwE QdvZ QL1.
Local Opaque Yh evaluate source_work.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaW fast_leaves)YkqO with Some n=>n|None=>0 end.
Print list_fee.
Lemma list_work {F} c:c<=4->@keyed F YEs(n2w c)YkqO list_fee.
Proof.
intro C.
assert(Weaken:forall b,@keyed F YEs(n2w c)YkqO b->b<=list_fee->@keyed F YEs(n2w c)YkqO list_fee).
{ intros b Q B s M K r t j E G W;exact(N.le_trans _ _ _(Q s M K r t j E G W)B). }
eapply Weaken.
- unfold YkqO;cbn[Yi guestFn_htr_request_list body].
eapply Ylx7;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylx7;[exact fast_sound|vm_compute;reflexivity|discriminate|].
eapply Ylx8;[discriminate|].
intros s M K;eapply YHh;[exact M| |].
+exact(request_loop_work s M(ex_intro _ c(conj C K))).
+eapply Ye8;[exact fast_sound|vm_compute;reflexivity].
- vm_compute;discriminate.
Qed.
End QdwH.
Module QdwI.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QU QoP Qv8.
Import Ast.
Import QdLT QdvZ QL1.
Local Opaque Yh evaluate source_work.
Section Sites.
Variable list_fee:N.
Hypothesis list_work:forall {F} c,c<=4->forall s:state 64 F,mapped s->Ya s YEs(n2w c)->YbM s YkqO list_fee.
Import lemmas.
Definition Ylx9(p:prog 64):option N:=match p with|panLang.Call(Some(None,None))f(Const w::_) =>if bool_decide(f=strlit "htr_request_list")then
if w2n w<=? 4 then Some(YI p+list_fee)else None else None|_=>None end.
Lemma YlxA {F} p n:Ylx9 p=Some n->@Yci F YI p n.
Proof.
destruct p;try discriminate;unfold Ylx9.
repeat match goal with|- (match ?x with _=>_ end) =_ ->_=>destruct x eqn:?;try discriminate end.
intro H;injection H as<-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true|- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _<=? 4)=true|- _=>apply N.leb_le in L end.
intros s r t k M;refine(YlwJ _ _ _ _ M _ r t k).
intros body ls rt(vs&Args&Look&_);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>destruct(QdLO.Ykor _ _ _ _ _ _ _ _ 0%nat YEs One w QdLU.YkqU Look eq_refl(QdLO.Ykoj s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> &K);refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.
End Sites.
End QdwI.
Module QdwJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QU QoP Qv8.
Import Ast.
Import QcB QdwF QdwG QdLT QdwE QdvZ QL1.
Local Opaque Yh evaluate source_work.
Import QdwH.
Import lemmas.
Import QdwI.
Definition total_requests:=Eval vm_compute in match call_site_quote(Ylx9 list_fee) (YaW fast_leaves)QdLU.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yci F YI QdLU.requests total_requests.
Proof. refine(Yaak(Ylx9 list_fee) (YlxA list_fee(@list_work))_ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End QdwJ.
Module QdwK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QfK Qd1 QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpI QdpJ QdwE.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(Ylkp g b)(YdL(YaW fast_leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YSk ->List.nth_error args j=Some Ylko ->leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Yci F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Ylkq g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye8 _ fast_sound _ _ Q a x y i Ma).
- apply(Ykp5 YSk f args i_key(Var Local YkqC)32 j);[exact Ykoy|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(Ykp6 _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
End QdwK.
Module QdwL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QfK QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpJ.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Import QdJ1 QJ Qaa Qau Qad QeM Qfg QeO QdLI QdPx Qcw QdpZ QdpU Qdpd Qdpe QdpI QdwE QdwJ Qke Qav Qaj.
 
Import QdwK.
Definition is_tx(b:prog 64):bool:=match b with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "htr_pbytes")|_=>false end.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some Qdw9.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match normal_quote_using thin_loop_fee(YaW fast_leaves)payload with Some n=>n|None=>0 end.
Lemma leaves_reached {F} root(start:state 64 F):YiD root start(YaW fast_leaves).
Proof. intros f ps p sh n D Q;apply Ye1;exact(fast_sound _ _ _ _ _ D Q). Qed.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:Qdw9.funded start.
Lemma tx_loop_reached:Yb2 QG.entry_call start Yllt Qdw9.fee.
Proof. exact(Qdw9.Ylwz start Ms Base Fund). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YVu _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=Qdw9.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ye1;change(leaf_loop_fee(YkqG Yllu) (loop_part Yllu)=Some price)in P.
exact(root_loop(YkqG(site YkqF payload))_(YkqH(site YkqF payload))_ price Ykq4(proj2(proj2(proj2 YkqI)))P).
Qed.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Lemma thin_env:YiD QG.entry_call start(YaW thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaW,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykqd as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ye1,requests_work. }
apply Ye1;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Definition thin_merkle:N:=Eval vm_compute in match YdL(YaW thin_prices) (Yi guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Theorem thin_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Qdw9.funded(set_clock k s0) ->Yb2 QG.entry_call(set_clock k s0) (Yi guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D Fund.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qav.Yae _ _ _ D)as B.
refine(YN6 _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B Fund)_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
Print thin_payload_fee. Print thin_merkle.
End QdwL.
Module QdwM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU Qcd.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "nodedb_build") &&bool_decide(k=strlit "nodedb")|_=>false end.
Example early_array_exclusion:forallb(YaG transaction_array_mark YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site transaction_array_mark YJx a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(skip_before_arrays Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaG transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaG transaction_array_mark Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU transaction_array_mark Yjn array_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QdwM.
Module QdwN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QdwM.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached YnP c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yi guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdwN.
Module QdwO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg QdwN QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->reached YnP c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\
low<=w2n root/\Yo h(Yab root(n2w 32)) /\w2n root+32<=w2n(Yab root(n2w 32)) /\
w2n(Yab root(n2w 32))<=w2n Yz/\reached YnP c payload_hash_call h/\
evaluate(payload_hash_call,h)=(None,t) /\reached Ya1k t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold YnP in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yab root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached YnP c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yh)by exact(YP _ _ C _ _ Here).
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QdwO.
Module QdwP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg QdwN QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Example post_decoder_floor_checks:excludes_site Yl1 Ymb YnP=true/\
YjY[]YnP=true/\Yhm YnP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yh ->YaJ low(globals c) ->reached YnP c p u ->transaction_array_mark p=true ->YaJ low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(Ynf YnP c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)YnP c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->exists d c base,reached QG.entry_call(set_clock k s0)Ygs d/\evaluate(Ygs,d)=(None,c) /\
reached YnP c p u/\ Yo d base/\ let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Ya c(strlit "si")si/\memory c si=panSem.Word(Yab si(n2w 96)) /\
memory c(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\
w2n si+96<=w2n array/\w2n(Yab si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc36 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3K input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yo in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yo in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3G in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc3C in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End QdwP.
Module QdwQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp Qdw9.
End QdwQ.
Module QdwR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp QaIq QaIr.
Import QaIt QaIu QaIv QaIw Qdw9 QdwQ QaIx QaIs.
End QdwR.
Module QdwS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaIx QaIy QaLN Qdw9 QdwR QaUh.
End QdwS.
Module QdwT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QdwM.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached root start YnP c/\reached YnP c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yi guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End QdwT.
Module QdwU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QdwM.
Definition attempt_mark(p:prog 64):=match p with|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers")
|_=>false end.
Definition YlxB f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example attempt_excluded_callers:forallb(YaG attempt_mark YlxB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached root start YnP c/\reached YnP c p u.
Lemma crosses_sequence a b:excludes_site attempt_mark YlxB a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:attempt_mark(Dec k sh e b)=false ->crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|];split;[eapply reached_child;[exact At|eapply seq_right_run;eassumption]|eassumption].
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg QdwN QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QdwO QdwM QaLN QaIx QaIK QdwP QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUj QdwS QdwT Qdw9 QdwM Qav Qaa.
End QdwU.
Module QdwV.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QdwO QdwM QaLN QaIx QaIK QdwP QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->transaction_array_mark p=true ->Yo d base ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists t,reached Ya1k t p u/\mapped t/\Y8 t/\Yb5 t Yc9 Yc8 YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YQ _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End QdwV.
Module QdwW.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw.
Definition attempt_body:=Yi guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yh ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yh f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yh ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yh f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yh f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QdwW.
Module QdwX.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW.
Local Transparent Yh.
Lemma forwards_attempt_l1:forwards_attempt_input(Yi guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(Yi guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(Yi guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(Yi guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(Yi guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(Yi guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(Yi guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(Yi guestFn_verify_stateless_new_payload).
Proof.
do 2(apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yi guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input Ya1k.
Proof.
eapply forwards_binding with(child:=Yi guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End QdwX.
Module QdwY.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(Ykh(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(Yg4 _ _ _ H)as(ptr& ->);pose proof(Yme _ _ _ _(Ybe _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End QdwY.
Module QdwZ.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS QdwY Qpb.
Definition headers_body:=Yi guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[Ykh(strlit "si")72;Ykh(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YMm _ _ _ _ _ _ _ E)as(Test&_).
destruct(YOy _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yh(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yh ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\
code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykh(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykh(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yg4 _ _ _ A)as(arr& ->);destruct(Yg4 _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Yme _ _ _ _(Ybe _ _ _ _ Si)A)|].
split;[exact(Yme _ _ _ _(Ybe _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QdwZ.
Module Qdwa.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS QdwZ Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah QaHT QdwY QdwZ QaVj QZ QaS Qan Qkc Qag Qcd.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys:keeps_key(strlit "keccak_st")YTe headers_body&&keeps_key(strlit "keccak_pad")YTe headers_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:mapped s ->Y8 s ->YaJ(N.max(w2n si+96)(w2n pl+136))(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached QdwY.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\Y8 v/\
Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\
YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O) (other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaK en hp fp sp)by(unfold YaK;rewrite G;exact P).
pose proof(fun a L R Top=>YcmH en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YQ _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yar _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yar _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qdwa.
Module Qdwb.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QdwO QdwM QaLN QaIx QaIK QdwP QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QdwV QdwW QdwX QdwY QdwZ Qdwa.
Theorem installed_after_headers input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->exists base v,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
reached headers_after v p u/\mapped v/\Y8 v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\
memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaJ(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc9) /\
FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc8) /\ w2n YG<=w2n si<=w2n pl/\
exists d c,reached QG.entry_call(set_clock k s0)Ygs d/\evaluate(Ygs,d)=(None,c) /\Yo d base/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(t&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y8 b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaK;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaJ(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc9 Yc8 Mb Ab Fb Siv Plb Ob
ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc9));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc8));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End Qdwb.
Module Qdwc.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS QdwZ QaNP Qak QwH Qpb.
Definition payload_gas_suffix:=match headers_after with|Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail|_=>panLang.Skip end.
Definition array_suffix {F}(a b:prog 64)(s:state 64 F)p u:code s=Yh ->excludes_site transaction_array_mark outside_array_callers a=true ->reached(Seq a b)s p u ->transaction_array_mark p=true ->exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros C X Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Lemma guard_zero_on_fallthrough {F} g tag arg(s t:state 64 F):evaluate(If g(Raise tag arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| | ]|];try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst;reflexivity|].
cbn[negb]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
End Qdwc.
Module Qdwd.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS QdwZ QaNP Qak QwH Qpb Qdwc QaVz Qad.
Definition gas_limit_args:= [Ykh(strlit "pl")88;Ykh(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:code s=Yh ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->reached payload_gas_suffix s p u ->transaction_array_mark p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\5000<=w2n limit/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(Ykh(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(Ykh(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg4 _ _ _ A)as(lim& ->);destruct(Yg4 _ _ _ B)as(parent& ->).
pose proof(Yme _ _ _ _(Ybe _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as<-.
assert(Fn:FLOOKUP Yh(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Ycmh,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Ycmh,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Ycmn en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(Ycmh,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);pose proof(Ycmk en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YcQo _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(Ycmh,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qdwd.
Module Qdwe.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdwN QdwM Qax Qaa QkK Qab QtQ Qbj Qbw QdwW QY QcX QRm QdS QdwZ QaNP Qak QwH Qpb Qdwc.
Definition layout_view {F} (s:state 64 F)l g:=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yh ->reached b s p u ->transaction_array_mark p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya2 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark)as(z&E&Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v&V&H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(YcQs _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,QdwY.attempt_validation,attempt_body,Yi,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End Qdwe.
Module Qdwf.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QdwO QdwM QaLN QaIx QaIK QdwP QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QdwV QdwW QdwX QdwY QdwZ Qdwa Qdwb Qdwc QaVy Qdwd Qdwe.
Theorem YlxC input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->exists base b,let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in
reached db_bindings b p u/\mapped b/\Y8 b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\
YaJ(N.max(w2n si+96)(w2n pl+136))(globals b) /\
FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc9) /\
FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc8) /\w2n YG<=w2n si<=w2n pl/\
Yj b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\
exists d c,reached QG.entry_call(set_clock k s0)Ygs d/\evaluate(Ygs,d)=(None,c) /\Yo d base/\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(installed_after_headers input ctxt s0 k p u array D Path Mark Arr)as(base&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Saved).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yh)by(rewrite<-(Ylt _ _ _ _ R),(Ylt _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Ycmg input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yj v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yj in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);rewrite Yq by(change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yh)by(rewrite<-(Ylt _ _ _ _ Rb),(Ylt _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaK;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yj in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qdwf.
Module Qdwg.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt QdwM QaW0 Qbj Qbw.
Definition YlxD:=QdwM.transaction_array_mark.
Definition db_off:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example db_unique_check:forallb(YaG YlxD db_off)(functions guestAst)=true/\
YeY(fun p=>negb(separated YlxD db_off p))QG.entry_call=[] /\
YdYl YlxD db_off db_bindings=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YlxE {F}(s t:state 64 F):code s=Yh ->reached db_bindings s db_bindings t ->s=t.
Proof.
intros C Path;destruct db_unique_check as(Closed&_&Safe).
destruct(Ya2 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdYn _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _ C Child)Off Tail);discriminate.
Qed.
End Qdwg.
Module Qdwh.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt QdwM QaW0 Qbj Qbw Qdwg QGs.
Definition pre_tx f:=negb(bool_decide(f=strlit "execute_block" \/f=strlit "process_transaction")).
Definition watch:=QGs.transaction_array_mark.
Lemma YlxF:forallb(cut_entry YlxD watch pre_tx)(functions guestAst)=true/\
Yfc YlxD watch pre_tx QG.entry_call=true/\
YeY YlxD QG.entry_call=[db_bindings].
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdwh.
Module Qdwi.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt QdwM QaW0 Qbj Qbw Qdwg Qdwh Qgb.
Definition YlxG:=Yi guestFn_nodedb_build.
Definition YlxH(p:prog 64):=match p with|Dec k _ _(Seq(While _ _) (DecCall t _ f _ _))=>bool_decide(k=strlit "cap") &&bool_decide(f=strlit "htab_new")
|_=>false end.
Definition YlxI f:=db_off f&&negb(bool_decide(f=strlit "nodedb_build")).
Definition YlxJ f:=negb(bool_decide(f=strlit "nodedb_build")).
Lemma YlxK:forallb(cut_entry YlxD YlxH YlxJ)(functions guestAst)=true/\
Yfc YlxD YlxH YlxJ QG.entry_call=true/\
Yfc YlxD YlxH YlxJ YlxG=false/\
forallb(YaG YlxH YlxI)(functions guestAst)=true/\
YdYl YlxH YlxI YlxG=true/\
excludes_site YlxH YlxI YcQU=true/\YlxH YlxG=true.
Proof. repeat split;try(vm_compute;reflexivity). Qed.
Lemma YlxL {F}(s t:state 64 F):code s=Yh ->reached YlxG s YlxG t ->s=t.
Proof.
intros C Path;destruct YlxK as(_&_&_&Closed&Safe&_&Hit).
destruct(Ya2 _ _ _ _ Path)as[(_&E)|(a&x&Child&Tail)];[exact E|].
pose proof(YdYn _ _ Closed _ _ _ _ C Safe Child)as Off.
pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _ C Child)Off Tail);congruence.
Qed.
Lemma YlxM {F}(start u:state 64 F):code start=Yh ->reached QG.entry_call start YlxG u ->exists b,reached QG.entry_call start db_bindings b/\reached db_bindings b YlxG u.
Proof.
intros C At;destruct YlxK as(Check&Init&Bad&_).
destruct(Yfo _ _ _ Check _ _ _ _ C Init Bad At)as(q&b&Mark&Seek&Next).
pose proof(Yc4 YlxD _ _ _ _ C Seek Mark)as Z;rewrite(proj2(proj2 YlxF))in Z;destruct Z as[<-|[]].
exists b;auto.
Qed.
End Qdwi.
Module Qdwj.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qfi Qa09.
Lemma capacity_test_value {F}(s:state 64 F)n cap:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->eval s Ya4Y=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn[Ya4Y YPx Yi guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64(if word_cmp Lower cap((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap<? 2*n+2 then n2w 1 else n2w 0))).
cbn[word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap<? 2*n+2);reflexivity.
Qed.
Theorem YlxN {F}(s t:state 64 F)n cap ceiling:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->ceiling<dimword 64 ->(exists j:N,w2n cap=2^j) ->evaluate(YPx,s)=(None,t) ->exists final,Ya t(strlit "cap")final/\2*n+2<=w2n final<=ceiling/\(exists j:N,w2n final=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max Fits;remember(clock s)as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s cap ->Len Cap Hi Pow Run;change(evaluate(While Ya4Y(Ya4R(strlit "cap")),s)=(None,t))in Run.
rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit)in Run.
destruct(N.ltb_spec(w2n cap)(2*n+2))as[Small|Room].
- cbn[ValWord]in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(Ya4S(dec_clock s)(strlit "cap")cap Cap)in Run.
eapply(IH(clock s-1)ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1)eq_refl);[apply Yat;[discriminate|exact Len]|apply YaS| | |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
destruct Pow as(j&P);exists(j+1);change(w2n(n2w(w2n cap*2):word 64)=2^(j+1));rewrite w2n_n2w,N.mod_small by lia;rewrite N.pow_add_r,<-P;reflexivity.
- injection Run as<-;exists cap;auto 6.
Qed.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak QfF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qae Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT QgA Qos Qa5 Qbc Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QdO QlC QiO Qnl Qvk Qeo Qef QaH QxB Qph Qy3 Qec.
Import Q1a Qx4 Q3n QJC Q27 QjQ QgZ Qjl Q4t QK3 Q4f Q56 Qy5 Q57 Q7N Q3w Q8j Qx0 Qs6 Qdi QaBS Q7l QLU Q2e Qmc QZV QZQ.
Import alignment.
Import Parameters.
Import Q6n.
Import QaBo Q58 Qlu Q8R QwP QAQ QOB QZv Q4I QKb Qlm QaC8 QaCF QJk QMB Qac QaCK QaCL QRf Qou QuW Qef Q4Y QaCf Q3d QfU QBM Qdy QfF QcQ Qly QeW QqE QhS Qp5 Qg8 QZ Qae QaH Qad QY QaZ QfH QaEe QaEf Qbb Q4g QaP QsK QeA Qcd Qua QaEh Qay Qa0B.
Import Parameters.
Import Qgj QSG QaND Qa09 Qfi QaEo.
Lemma YlxO {F}(s t:state 64 F)n:Ya s(strlit "n")(n2w n) ->Ya s(strlit "cap")(n2w 4) ->n<1073741824 ->evaluate(YPx,s)=(None,t) ->exists cap,Ya t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296/\(exists j:N,cap=2^j) /\Ya t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(YlxN s t n(n2w 4)4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia)ltac:(change(4<=4294967296);lia)ltac:(lia)ltac:(vm_compute;reflexivity)ltac:(exists 2;reflexivity)E)as(w&Out&Bounds&Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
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
Import QN QT QU QQ QaEe QaEh QaEk Qa09 Qds QaEn QaO QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QaNC QaNE QaEi Qaw Qae Qad QZ Qa0B Qa2 Qi6 QN Qa0 Qbc QaNF Qfi QaB Qah.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEk QaHX QaHY QoP QJl QcT QDv QaN9 QaNA QY QRm QcX QJ Qa0B QaNB.
Import alignment.
Import QaNG Qad Qae QaEe.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEe Qae Qau.
End Qdwj.
Module Qdwk.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QdtJ QaHX QaHY QoP QJl QcT QDv.
Import extra.
Import QcS Qgu Qat QaNE QaNF Qdwj QdtK QJ Qah QaEe Qad Qau Qae.
Lemma YlxP {F} key sh f args tail a b(s:state 64 F) (post:panSem.v 64 ->state 64 F ->Prop) :mapped s ->
(forall params body ret ls,FLOOKUP Yh f=Some(params,(body,ret)) ->QJ.entry_call s f args body ls ret ->let entry:=set_locals ls(dec_clock s)in QcT.YbM entry body a/\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) ->post v u) ->
(forall(u:state 64 F)v,mapped u ->post v u ->QcT.YbM(set_var key v(set_locals(locals s)u))tail b) ->QcT.YbM s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold YhX in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yh f)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _)eqn:Ar;[|injection W as<-;lia];destruct(clock s=?0)eqn:Tick;[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaL YI callee_body entry)as[j J];rewrite J in W;lazymatch entry with set_locals ?ls _=>assert(Site:QJ.entry_call s f args body ls ret)by(exists vs;split;[exact Args|];split;[unfold lookup_code;rewrite(proj1 M),L,Ar;reflexivity|apply N.eqb_neq;exact Tick]);destruct(call ps body ret ls eq_refl Site)as[paid returns]end;pose proof(paid res u j R ok J)as body_bound;pose proof(YQ _ _ _ _ R(M:mapped entry))as mid end.
clear Ar Args Tick.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaL YI tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as<-;lia.
Qed.
 
Lemma YlxQ {F}(s:state 64 F)tab keys nodes order cap n:sourceBase<=w2n tab ->2*n+2<=cap ->YK6 s tab keys nodes order cap 0 ->(exists j:N,cap=2^j) ->n<=1048575.
Proof.
intros Low Enough Index(j&Pow).
destruct Index as[(_&_& (( (A&B&C) &D&E&_) &_))|(pos&next&_&Bound&_)];[|lia].
change(w2n order+(cap+1)*8<=2952790016)in C.
change(2701131776<=w2n tab)in Low.
destruct(N.lt_ge_cases j 22)as[L|H].
- assert(2^j<=2^21)by(apply N.pow_le_mono_r;lia);lia.
- assert(2^22<=2^j)by(apply N.pow_le_mono_r;lia);lia.
Qed.
Theorem YlxR {F}(s:state 64 F)tab n:mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yz ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->YbM s(Yi guestFn_nodedb_build)returning_price.
Proof.
intros M Hp Range Al Nn Small r t k E Nt W;change(k<=db_count_price 1048575);unfold db_count_price.
apply(Yq4(strlit "cap")One(panLang.Const(n2w 4)) (Seq YPx Ya6B)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(Yzq YPx Ya6B en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc2b F en o u h M).
- intros mid Made;pose proof(YQ _ en _ _ Made M)as Mm.
destruct(YlxO en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(Yf7(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YPx eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yo mid tab)by(unfold Yo;rewrite G;exact Hp).
apply(YlxP _ _ _ _ db_iter _ _ mid(fun _ _=>n<=1048575));[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc2g _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcQM c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)as(_& (keys&nodes&order&Index) &_).
exact(YlxQ u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow).
+intros u val Mu Bound o z h Run Ok Work.
pose proof(counted_database_iter(set_var(strlit "t")val(set_locals(locals mid)u)) (n2w n)Mu ltac:(apply Yat;[discriminate|exact Fixed])o z h Run Ok Work)as Cost.
rewrite w2n_n2w,N.mod_small in Cost by(change(n<18446744073709551616);lia).
refine(N.le_trans _ _ _ Cost _);unfold db_iter_price,counted_database_work;repeat apply N.add_le_mono_l.
apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,Bound.
Qed.
End Qdwk.
Module Qdwl.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEk QaHX QaHY QoP QJl QcT QDv QaN9 QdtK QY QRm QcX QJ Qa0B.
Definition witness_database_args off:=[Ykh(strlit "si")off;Ykh(strlit "si")(off+8)].
Import Qdwk Qae QdtK QaNI Qad Qau Qa3K.
Import alignment.
Theorem YlxS {F}(s:state 64 F)si off n p ls rt high st pad out:YsD s high st pad out ->mapped s ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->QcT.YbM(set_locals ls(dec_clock s))p returning_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si Cell Small(vs&Args&Look&Fuel);rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(Ykh(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykh(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(Yg4 _ _ _ B)as(count& ->).
pose proof(Yme _ _ _ _(Ybe _ _ _(n2w(off+8))Si)B)as Match.
change(Yj s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as P L T;subst p ls rt|discriminate].
lazymatch goal with|- QcT.YbM ?entry _ _=>set(en:=entry)in*end.
assert(Count:Ya en(strlit "n")(n2w n))by reflexivity.
exact(YlxR en tab n M Hp(conj Base Cap)Al Count Small).
Qed.
End Qdwl.
Module Qdwm.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi QaEi.
Import Parameters SourceSemantics.
Import Qdf QcL QQ QoA QyX QdP QnG Qh0 QYL QaC Qg5 Qo8 QbR QaO Qa0 QaE QaEj QZ QaEk QaHX QaHY QoP QJl QcT QDv QaN9 QaNA QY QRm QcX QJ Qa0B QaNB.
Import alignment.
Import QaNG Qad Qae QaEe QaNH Qa3K QbH Qau Qf4 QlD QaS Qdk Qa2 QcL QaNI QaNJ QGs Qft Qbj Qax Qdwi QdtK Qdwg QaW0 Qgb Qbw Qaf Qdwl.
Lemma witness_step {F}(s u:state 64 F)off key q si n high st pad out:mapped s ->YsD s high st pad out ->Ya s(strlit "si")si ->Yj s si(off+8)=panSem.Word(n2w n) ->n<1073741824 ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s YlxG u ->YbM u YlxG returning_price \/exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\
reached q(set_var key ret(set_locals(locals s)t))YlxG u.
Proof.
intros M W Si Cell Small At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(Yfi _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>pose proof(YlxS s si off n pc ls rt high st pad out W M Si Cell Small H)as Cost;destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(YlxL _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YlxT {F}(s u:state 64 F)si n m high st pad out:mapped s ->YsD s high st pad out ->Ya s(strlit "si")si ->Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+72<=high ->high<dimword 64 ->reached(YcQG(strlit "nodedb"))s YlxG u ->YbM u YlxG returning_price.
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(witness_step s u 40(strlit "nodedb")_ si n high st pad out M W Si N0 N1 Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
destruct(YcQT s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(witness_step b u 56(strlit "codedb")_ si m high st pad out Mb Wb Sib Code M1 Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct YlxK as(_&_&_&Closed&_&Off&Hit).
pose proof(YP _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YQ _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaU _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
End Qdwm.
Module Qdwn.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaVn QaHG QaVo QaHH QaHI QaVk QaVp QaNQ QaVy QaUq Qdwf QaNI Qgb QQw QaHE Qaj Qav QaNB QkK QaHd QaW0 Qbi QdD QbW Qdwh QdwM Qdwm Qdwi QdtK Qdwg QJ.
Theorem YlxU input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->Yb2 QG.entry_call(set_clock k s0)YlxG returning_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(YlxM start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(QdwM.transaction_array_heap start caller db_bindings Map(Yae _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(Qdwf.YlxC input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)as(base&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Save).
pose proof(YlxE b caller(proj1 Mb)Self)as<-;change(reached(YcQG(strlit "nodedb"))b YlxG u)in Rest.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
set(high:=N.max(w2n si+96)(w2n pl+136))in*.
assert(A:w2n si+96<=high)by apply N.le_max_l.
assert(B:w2n pl+136<=high)by apply N.le_max_r.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yz)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(YcEv(set_clock k s0)d Ygs M(Yae _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
destruct(YcEv(set_clock k s0)b db_bindings M(Yae _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc17 input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Counts:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->exists n,Yj b si(off+8)=panSem.Word(n2w n) /\n<1073741824).
{ intros name off Choice;destruct(Ycip input ctxt s0 k d c base name off Choice D Site Dec Hp)as(n&H&Nn).
fold si in H;exists n;split;[|exact Nn];unfold Yj;rewrite Save;[exact H| |];destruct Choice as[(_& ->)|(_& ->)];rewrite Yq by lia;lia. }
destruct(Counts(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as(n&N0&N1).
destruct(Counts(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as(m&M0&M1).
assert(W:YsD b high Yc9 Yc8 out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).
exact(YlxT b u si n m high Yc9 Yc8 out Mb W Sb N0 N1 M0 M1 eq_refl eq_refl
ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End Qdwn.
Module Qdwo.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qax QbC QIW QaT QJz QG Qdw Qb2 Qbi QOt Qbj Qbw Qdpe QaIm QaIp Qaa.
Import words.
Import QQ.
Definition towards {F} p(s:state 64 F):=exists u,reached p s Y4E u.
Lemma YlxV {F} p(s:state 64 F):code s=Yh ->no_hash p=true ->towards p s ->False.
Proof.
intros M A(u&H);pose proof(YaU _ _ hash_exclusions _ _ _ _ M A H)as Off;rewrite tx_loop_body_marked in Off;discriminate.
Qed.
Lemma YlxW {F} p(s:state 64 F):towards p s ->Ylly p=false ->exists q t,child_run p s q t/\towards q t.
Proof.
intros(u&H)A;destruct(Ya2 _ _ _ _ H)as[(-> &_)|(q&t&C&T)].
- rewrite tx_loop_body_marked in A;discriminate.
- exists q,t;split;[exact C|now exists u].
Qed.
Lemma YlxX {F} p q(s:state 64 F):code s=Yh ->no_hash p=true ->towards(Seq p q)s ->exists t,evaluate(p,s)=(None,t) /\towards q t.
Proof.
intros M A H;destruct(YlxW _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exfalso;exact(YlxV _ _ M A T)|eauto].
Qed.
Lemma YlxY {F} p q(s:state 64 F):code s=Yh ->no_hash q=true ->towards(Seq p q)s ->towards p s.
Proof.
intros M A H;destruct(YlxW _ _ H eq_refl)as(a&t&C&T);inversion C;subst;[exact T|exfalso;exact(YlxV _ _(Yfi _ _ _ _ M C)A T)].
Qed.
Lemma dec_to {F} k sh e q root(start s:state 64 F):reached root start(Dec k sh e q)s ->towards(Dec k sh e q)s ->exists val,eval s e=Some val/\reached root start q(set_var k val s) /\towards q(set_var k val s).
Proof.
intros R H;destruct(YlxW _ _ H eq_refl)as(a&t&C&T);inversion C;subst;eexists;split;[eassumption|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]].
Qed.
Lemma YlxZ {F} k sh f args q root(start s:state 64 F):code s=Yh ->outside_hash f=true ->reached root start(DecCall k sh f args q)s ->towards(DecCall k sh f args q)s ->exists vs b ls rt val z,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\
towards q(set_var k val(set_locals(locals s)z)).
Proof.
intros M O R H;destruct(YlxW _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exfalso;exact(YlxV _ _(Yfi _ _ _ _ M C) (Yer _ _ hash_exclusions _ _ _ _ _ _ M E O)T)end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 5 eexists;split;[exact Args|split;[exact Look|split;[eapply reached_child;[exact R|eapply bound_run;exact E]|split;[eassumption|split;[reflexivity|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]]]]end.
Qed.
Lemma call_to {F} f args root(start s:state 64 F):reached root start(panLang.Call(Some(None,None))f args)s ->towards(panLang.Call(Some(None,None))f args)s ->exists vs b ls rt,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\towards b(set_locals ls(dec_clock s)).
Proof.
intros R H;destruct(YlxW _ _ H eq_refl)as(a&t&C&T);inversion C;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&Args&Look&_);exists vs;do 3 eexists;split;[exact Args|split;[exact Look|split;[exact(reached_child _ _ _ _ _ _ R C)|exact T]]]end.
Qed.
End Qdwo.
Module Qdwp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr QaHu Qdwo.
Lemma Ylxa {F}root(start s:state 64 F)key e tail n hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->reached root start(DecCall key One(strlit "alloc")[e]tail)s ->towards(DecCall key One(strlit "alloc")[e]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
towards tail b.
Proof.
intros M H Fit Small V At E;destruct(YlxZ _ _(strlit "alloc")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with towards _ ?x=>exists x end;split;[exact Here|].
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit Body)).
Qed.
Lemma YNY {F}root(start s:state 64 F)key tail hp:mapped s ->Yo s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->towards(DecCall(key)One(strlit "heap_mark")[]tail)s ->exists(b:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yy b=Yy s/\
towards tail b.
Proof.
intros M H At E;destruct(YlxZ _ _(strlit "heap_mark")_ _ root start s(proj1 M)eq_refl At E)as(vs&pc&ls&sh&val&z&Args&Look&_&Call&_&Here&Body).
injection Args as<-;assert(Fn:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with towards _ ?b=>exists b end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];exact Body.
Qed.
End Qdwp.
Module Qdwq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp Qdw9 Qdwo Qdwp.
Lemma Ylxb {F} (origin start s:state 64 F)hp n:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc88 s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yz ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->towards Yc88 s->funded origin.
Proof. intros Whole M Site H Lo Hi Nw Cap E.
destruct(YNY payload_hash_body start s(strlit "m2")Yc87 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Ylxa payload_hash_body start b(strlit "roots")(Yc83 "ntx")Yc86(n*32+32)hp Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc89 b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n;split;[exact(Qaa.Yn _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yz)with 2952790016 in Limit;lia]].
Qed.
Lemma Ylxc {F} root(start s:state 64 F)pl txs n:reached root start Yc7f s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Yc7f s ->exists b,reached root start Yc88 b/\towards Yc88 b/\
Yy b=Yy s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc8A s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc8A c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End Qdwq.
Module Qdwr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB.
Definition payload_hash_body:=Yi guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc5P op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\
forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qdwo Qdpe QaIj QaIl.
Lemma Ylxd {F} root(start:state 64 F)ch width:mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->Yc5Q p=true ->YaJ(w2n ch)(globals st)) ->forall ops,forallb(field_fits width)ops=true ->forall tail(s:state 64 F),Ya s(strlit "ch")ch ->reached root start(emit_field_prefix ops tail)s ->towards(emit_field_prefix ops tail)s ->exists u,reached root start tail u/\towards(tail)u/\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);destruct(YlxX(Yc5P op)_ _(YP _ _(proj1 M)_ _ At)ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc5P op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YxZ _ _ _ _ Call))).
destruct(IH Next tail b ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem Ylxe {F}(start s:state 64 F)ch:mapped start ->YaJ(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->towards(payload_chunks_body)s ->exists u,reached payload_hash_body start payload_extra_stage u/\towards(payload_extra_stage)u/\
locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(Ylxd payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s Ch At E).
intros p st Path Mark;refine(Ynf payload_hash_body start _(proj1 M)_ Yc5Q field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem Ylxf {F}(start s:state 64 F)ch pl scratch n:mapped start ->YaJ(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->towards(payload_extra_stage)s ->exists u,reached payload_hash_body start Yc7f u/\towards(Yc7f)u/\locals u=locals s/\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(YlxX Yc7e _ _(YP _ _(proj1 M)_ _ At)eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc7e s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc7i start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yal _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc7j s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YxZ _ _ _ _ Call))as L.
destruct(Ylxd payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc7h;rewrite Mark;reflexivity)Yc7g Good Yc7f z ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yq;lia.
Qed.
End Qdwr.
Module Qdws.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIw Qdwo Qdwp Qdwr.
Theorem Ylxg {F}(s:state 64 F)hp pl out scratch n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->towards payload_hash_body s ->exists u,reached payload_hash_body s Yc7f u/\towards Yc7f u/\
Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\
forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(dec_to(strlit "raw")One(Yc7d 0)Yc8a payload_hash_body s s(reached_root _ _)Run)as(v&_&Site&Alloc).
set(b:=set_var(strlit "raw")v s)in*.
set(sz:=Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)]:exp 64).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[sz]payload_chunks_body).
destruct(YNY payload_hash_body s b(strlit "mark")alloc hp M H Site Alloc)as(a&A&Ma&La&Da&AllocRun).
assert(Ha:Yo a hp)by(unfold Yo;rewrite(f_equal snd Da:globals a=globals b);exact H).
destruct(Ylxa payload_hash_body s a(strlit "ch")sz payload_chunks_body 608 hp Ma Ha Hi ltac:(vm_compute;reflexivity)eq_refl A AllocRun)as(c&At&Mc&Lc&Mem0&_&Lim&_&Body).
assert(Mem:memory c=memory b)by exact(eq_trans Mem0(f_equal fst Da)).
assert(Fit:w2n hp+608<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 608)));lia).
assert(Ch:Ya c(strlit "ch")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Vars:forall x w,strlit "ch"<>x ->strlit "mark"<>x ->Ya b x w ->Ya c x w).
{ intros x w X Y Z;unfold Ya;rewrite Lc,La,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact Z. }
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylxe s c hp M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yq;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(Ylxf s x hp pl scratch n M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&AtU&Tail&Lu&W).
exists u;split;[exact AtU|];split;[exact Tail|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros addr Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End Qdws.
Module Qdwt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp QaIq QaIr.
Import QaIt QaIu QaIv QaIw Qdw9 QdwQ QaIx QaIs Qdwo Qdwq Qdws.
Lemma Ylxh {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaJ(w2n ch)(globals start) ->reached payload_hash_body start Yc7f s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->towards Yc7f s ->funded origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Ynf payload_hash_body start _(proj1 M)_ Yc8I tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(Ylxc payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(Ylxb origin start b hp n Whole M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem Ylxi {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc8d(memory s)pl hp scratch ->towards payload_hash_body s ->funded origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylxg s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc8e s b hp scratch pl)as Cell1.
exact(Ylxh origin s b hp pl txs ntx Whole Lo M Floor At Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap Body).
Qed.
End Qdwt.
Module Qdwu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9 QaIB QaIC QaID QaIE QaIF Qg5 Qji QaIG QaHo Qsw QdP QaII QaIJ QaIL QaIK QaIM QaIP QYg Qa00 QaGU QaGV QaGW.
Import QaIR Qir Qay QaIS QaGX Qk8 QaG QaGh QaIQ QaIT QaIU QaIV QaIW QaIX QaGm QaIY QaGi QaIZ QaIa QaIK QaIc QaId QaIe QaIf QaIg QaIh QaIL QaIi QaIB QaIj QaIk QaIl QaIH QaIG QbR Qat QaE QaIm QaIF QfW QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw QaIx QaIy QaLN Qdw9 QdwR QaUh Qdwo Qdwp Qdwt.
Lemma Ylxj {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc7T s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc8d(memory s)pl hp scratch ->towards Yc7T s ->funded origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc7N 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc7U s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(Ylxi origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Ylxk {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin Y9Z s ->2701131776<=w2n ch ->mapped s ->Yo s ch ->w2n ch<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ0(memory s)si ch scratch ->towards Y9Z s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc7T Yc7S).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YNY Y9Z s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yo b ch)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Ylxa Y9Z s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yab ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(YlxY Yc7T Yc7S c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yal _ _ Keys Y9Z s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc7T c).
{ eapply reached_child;[exact(Qaa.Yn _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(Ylxj origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcIy _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem Ylxl {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJ0(memory s)si hp scratch ->towards payload_hash_call s ->funded origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YciK _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(Ylxk origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End Qdwu.
Module Qdwv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QdwM Qdpe.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->Ylly p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached root start YnP c/\reached YnP c p u.
Lemma crosses_sequence a b:excludes_site Ylly outside_hash a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ hash_exclusions _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:Ylly(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ hash_exclusions _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ hash_exclusions q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ hash_exclusions Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;[eassumption|split;[eapply reached_child;[exact At|exact Edge]|exact Tail]].
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yi guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qdwv.
Module Qdww.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QdwM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QdwM Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg QdwN QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QdwO QdwM QaLN QaIx QaIK QdwP QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUj QdwS QdwT Qdw9 QdwM Qav Qaa.
Import Qdwo Qdwp Qdwu Qdwv Qdpe QaIm.
Theorem Ylxm input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Y4E u ->funded(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Qdwv.main_crosses_decoder HostMemory _ start _ u Y4E M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YciI input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Ylxa YnP c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached YnP c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(YlxY payload_hash_call Ya1k h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yab fin(n2w 32))).
{ pose proof(YciV start d M(Yae _ _ _ D)At)as Ad.
pose proof(Qav.YbKq d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(YciY _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yo in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(Ylxl start h si fin(Yab fin(n2w 32))scratch(Yn _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash).
Qed.
End Qdww.
Module Qdwx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qgu QU Qdf QT QN QkK QaZ QcL QQ Qh0 QqD QaO Qhm Qay Qec Qa0 QaY Qaa Qa2 QdLO Qyv Qds QdLP QdLQ QJ Qab QaN QaHt Qa06 Qa05 Qyo QdLR QdLS QdLT.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qfi QdLU QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QfK QLa Qa04 Qoe QdpE QdpF QDv QdpG Qa6p QKj QdpH Qqd QdpJ.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QqL QPJ QdIq QdIr QdIw.
Import QwV QdIs IRBackCapDecoderItems QdIu QdIx.
Import QdJ1 QJ Qaa Qau Qad QeM Qfg QeO QdLI QdPx Qcw QdpZ QdpU Qdpd Qdpe QdpI QdwE QdwJ Qke Qav Qaj.
 
Import QdwK QdwL Qdww.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start Yllt u ->Qdw9.funded start.
Lemma tx_loop_reached:Yb2 QG.entry_call start Yllt Qdw9.fee.
Proof. intros u r t k At;exact(Qdw9.Ylwz start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:Yb2 QG.entry_call start payload thin_payload_fee.
Proof.
refine(YVu _ start thin_loop_fee _(leaves_reached _ start)_ _ _ _);[|vm_compute;reflexivity].
repeat split;intros price P.
- assert(E:price=Qdw9.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
- apply Ye1;change(leaf_loop_fee(YkqG Yllu) (loop_part Yllu)=Some price)in P.
exact(root_loop(YkqG(site YkqF payload))_(YkqH(site YkqF payload))_ price Ykq4(proj2(proj2(proj2 YkqI)))P).
Qed.
Lemma thin_env:YiD QG.entry_call start(YaW thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaW,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct Ykqd as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ye1,requests_work. }
apply Ye1;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Yb2 QG.entry_call(set_clock k s0) (Yi guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(Qav.Yae _ _ _ D)as B.
refine(YN6 _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>Ylxm input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End Qdwx.
Module Qdwy.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 Qa3f QyN QfK Qa4v QrO QxI QFh QbW QvD QwD QhT Qek Qel.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import Qke.
Import Classical_Prop.
Import QdtU Qdw7 Qdpm QdwL.
Import Qdw6 Qa4y QbW.
Definition Ylxn(p:prices)cap n:=covered_starts(fun _ _ s0 k=>limited(set_clock k s0)cap ->YanS QG.entry_call(set_clock k s0)(Y0Z p) ->Yb2 QG.entry_call(set_clock k s0)YiU n).
Definition full(p:prices)hashes block:=Qdw7.fast_attempt_rest+hashes+p Init+p Header+block.
Definition cost(p:prices)hashes block:=(1+(p Main+thin_merkle+(full p hashes block+119))).
End Qdwy.
Module Qdwz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Import SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import QaO QRN QZ QV0 QbR Qat QaE.
Import string.
Import mlstring.
Import Ast.
Import QV0 QbR Qat QaE Q5N QT Qsw.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q1F Qdj QQ Qat QaE QcB QbM QcL QbR FrameIterationWork Qmf Qaa QJ Qbp QeP QaB Qc5 Qa4 Qam Qbf QcS.
Import Qa5k Qa5l QdJz QaN QcX QU Qtb Qh0 Qg5 QRN QdP Qsw Qx8 QdK0 Qgt QjJ QGI QnX Qlq Qwl QwK QdJl Qva QrK Qwp QWm QpX Qq4 Qek Qel Qke.
Import list.
Import finite_map.
Import SourceSemantics.
Import QJN QpJ Qfg QeO QFS.
Open Scope N_scope.
Import QcS QyA QdM3 QlZ QVp QTs QSz.
Import QxQ.
Open Scope N_scope.
Import Qqk QdUe QH9 QGg QTN QdYY QdUf QdM0 Qdli QjJ Qlq QdJl.
Local Opaque evaluate Yh guestAst source_work.
Import QdYw QgV.
 
Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Y0G trial_text accounted 60 p[])else None.
Lemma code_port:option_map(fun d=>fst(snd d)) (FLOOKUP Yh(strlit "get_code"))=Some(Yi guestFn_get_code).
Proof. vm_compute;reflexivity. Qed.
Definition special_row(f:mlstring):option N:=if bool_decide(f=strlit "get_code")then Some QdYx.YlHs else None.
Definition scan_open:=List.map strlit["idx_start_account";"add_balance_change";"add_nonce_change";"add_code_change";"bal_ensure_account"].
Import Qdlj.
Definition account_rate:N:=10000000000000.
Definition scan_cost:=partial_quote account_rate scan_quote scan_open special_row 60 Ydk.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Lemma scan_cost_ok:partial_quote account_rate scan_quote scan_open special_row 60 Ydk=Some scan_fee.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Yb3 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Y0G _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(Yyu _ _ _ _ _ Fl),Ye1;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm&All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(Yks0 F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Local Opaque partial_quote scan_quote account_rate scan_fee Ydk.
Theorem account_settled:settled root start 0 account_rate Ydk scan_fee.
Proof.
refine(Yley root start 0 account_rate scan_quote scan_open scan_quote_ok special_row _ 60 Ydk scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold special_row;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof code_port as J;rewrite D in J;injection J as ->. intros[= <-].
apply Yyu;[vm_compute;reflexivity|exact(Ye1 _ _ _ _ QdYx.YlHt)].
Qed.
End Account.
End Qdwz.
Module Qdx0.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QU0 QdYg QdYw Qdwz.
Definition counted_price m tail:N:=YI YnQ+(YI Y9s+(YI YS9+(YI Ye8C+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).
Import Qa5i QEw QDv QbH Qik QCa Q8f QdoK.
Lemma Ylxo {F}:@YaD2 F account_loop.
Proof. exact(Yv9 _ Yatj account_loop ltac:(vm_compute;reflexivity)). Qed.
Definition Ylxp:=Eval vm_compute in counted_price(YCT 24)wd_tail_cost.
Print Ylxp.
Theorem builder_paid {F} root(start s:state 64 F):count_at_site root start YS9(strlit "aw") (YCT 24) ->YkZC root start 0 ->reached root start YnQ s ->mapped s ->has_heap s ->Y8 s ->Yff account_rate s YnQ Ylxp.
Proof.
intros Ac Out At M H A.
change Ylxp with(counted_price(YCT 24)wd_tail_cost);unfold counted_price.
pose proof(reached_root YnQ s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI YnQ)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Y9s))by(rewrite<-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in*;unfold Y9s in*.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
set(z:=set_var(strlit "aw")w y)in*.
destruct(Ac z(Yn _ _ _ _ _ _ At R2)M A)as(acc&m&Az&Cz&Bound).
replace(YI YS9)with(YI(Dec(strlit "cap")One(Ye84(strlit "aw"))Ye8C))by(rewrite<-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-*at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YN8 z _ acc m c Az Cz Vc)as ->.
rewrite Yksh in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as<-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in*end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(YXt account_rate u _ _ _(YlGt account_rate account_row_price YnQ s u(strlit "i")(strlit "cap")Ydk scan_fee m(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(Yyu account_rate _ _ _ _ Yksg(Ye1 _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled YnQ s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+apply N.add_le_mono_l,N.mul_le_mono_l;exact Bound.
- intros q Eq Hq.
pose proof(Yn _ _ _ _ _ _ At(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq)))as Rq.
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbJ)u)(seq_right_run _ _ _ _ Eq)))as Mq.
pose proof(Ylxo u q None Mu A Eq I)as Aq.
refine(Qn2.YHn _ _ _ _ _ Mq Hq _);[vm_compute;reflexivity|].
intros rr tt kk;unfold wd_tail_cost;rewrite storage_tail_shape in Rq|-*.
eapply(Y0e _ _ _ _ _ _ _ _ _ _ _ Rq);intros vv VV Rc t res j.
exact(YkZM root start 0 Out _ res t j(conj Rc Aq)Mq).
Qed.
End Qdx0.
Module Qdx1.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Import QyA Qv8 QcB QAb QzH QBJ Qtc Q4J QasB Qa5f Qa5h QaN Qdi QaH QaG Qa5b QgV QE2 QT4 Q7I Qaxx QUy QeO Qab QdLv QdLy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdLz QdM1 Qck QbN QdM2.
Import HostMemory.
Import QhT Qek Qel Qke Qni QCk IRBackCapBuilderShift Qe4 Qim Qqk.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QU0 QdYg QdYw Qdwz.
Definition counted_price m tail:N:=YI YnQ+(YI Y9s+(YI YS9+(YI Ye8C+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).
Import Qa5i QEw QDv QbH Qik QCa Q8f QdoK Qdx0 Qi9 QdVz QdoF QSz.
Definition Ylxq:=6+Ylxp+YlCo.
Lemma Ylxr {F} root(start:state 64 F)C:Yb3 C root start(panLang.Return(panLang.Const(n2w 0)))2.
Proof.
apply Yyu;[vm_compute;reflexivity|].
intros s r t k R M E Nt W;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-;vm_compute;discriminate.
Qed.
Theorem Ylxs {F} root(start:state 64 F)C:account_rate<=C ->count_at_site root start YS9(strlit "aw") (YCT 24) ->YkZC root start 0 ->
(forall st,reached root start merge_program st ->YbM st merge_program YlCo) ->
(forall st,reached root start YhS st ->Y8 st) ->Yb3 C root start YhS Ylxq.
Proof.
intros Big Ac Out Merge Arena s R M H.
pose proof(Arena _ R)as A.
unfold YhS,Yi in R|-*;cbn[guestFn_incorporate_tx_into_block body]in R|-*.
refine(Qn2.at_seq C _ _ _(1+(Ylxp+0)) (1+((1+(YlCo+0))+2))_ _).
- refine(Qn2.at_call C _ _ _ _ Ylxp 0 M H _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YHq _ _ _ _ _ _ YnQ M En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(YKr account_rate C(set_locals ls(dec_clock s))YnQ Ylxp Big ltac:(vm_compute;reflexivity)M H _).
exact(builder_paid root start _ Ac Out(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run)M H A).
- intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Eu))as Ru.
pose proof(YQ _ _ _ _ Eu M)as Mu.
refine(Qn2.at_seq C _ _ _(1+(YlCo+0))2 _ _).
+refine(Qn2.at_call C _ _ _ _ YlCo 0 Mu Hu _ _ _);[|reflexivity|intros;discriminate].
intros b ls rt En.
pose proof(called_run(Some(None,None))_ _ _ _ _ _ En)as Run.
pose proof(YHq _ _ _ _ _ _ merge_program Mu En ltac:(vm_compute;reflexivity))as Body;subst b.
refine(Qn2.YHn C(set_locals ls(dec_clock u))merge_program YlCo _ Mu Hu _);[vm_compute;reflexivity|].
exact(Merge _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))Run)).
+intros t Et Ht.
exact(Ylxr root start C t(reached_child _ _ _ _ _ _ Ru(seq_right_run _ _ _ _ Et))(YQ _ _ _ _ Et Mu)Ht).
Qed.
End Qdx1.
Module Qdx2.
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
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QqL QBz QjZ Qyr QsR Qo8 Qnd QLx QxI QlY QNv Qis QtN Qit QCt QOs QdP QY QlZ QrV Qna Qm6 QmW Qnn QDv QcT.
Import Qqx QeM Qdk QaS Qfl QJ Qaa Qgu Qat QbH Qau QaO Qik Qa1 QbI Qf4 Qtb Qx8 Qad Qaw QhW QtT Qw6 Qag Qfg QpD Qcn Qcs Qco QbL Qax QfE.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yh root_lookup.
Import QeO QTN.
Section Rate.
Context {F:Type} (C:N).
Theorem Ylxt root(start:state 64 F)g body price d:Yb3 C root start body price ->Yb2 root start body price ->
@takes F body d ->0<d ->YI(While g body)+price<=C*d ->Yb3 C root start(While g body) (YI(While g body)+price).
Proof.
intros Pay Flat Step Pos Fits s Re M H.
remember(room s)as n eqn:I;revert s I Re M H.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I Re M H r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaL YI body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
rewrite<-Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];nia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:pose proof(Step(dec_clock s)u _ M H B eq_refl)as[Adv Hu];change(room(dec_clock s))with(room s)in Adv;pose proof(Flat(dec_clock s)_ _ _(reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M B nt J)as Pay0;assert(smaller:room u<n)by lia;destruct(YaL YI(While g body)u)as[h Hw];destruct(IH _ smaller u eq_refl(reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YQ _ _ _ _ B M) (Y eq_refl)_ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[nia|exact Y2].
Qed.
End Rate.
End Qdx2.
Module Qdx3.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdMy QdNI QdNH SiteTracker Qor Qeq Qci QgT QbOI.
Import Qdx1 QjK Q3l QpX QdOt QdoI QdoL QcT QDv Qat QdVA QTN QeO Qdx2 Qc2.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Definition wd_rates:=[(strlit "create_ether",wd_credit_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=Ylxq+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate/\
wd_cost wd_rates Qc2.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):Yb2 root start credit_body wd_credit_price ->Yb2 root start withdrawal_iteration wd_iter_rate/\
Yb2 root start Qc2.fresh_tx_call 3706.
Proof.
intros Credit.
assert(G:List.Forall(YbU root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-;exact Credit.
- constructor. }
destruct wd_rates_ok as(A&C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|exact(wd_cost_sound _ _ _ _ _ G C)].
Qed.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+((YI(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)+wd_end_rate)))))).
Lemma Ylxu {F}:@takes F withdrawal_iteration 56.
Proof. exact(YlAN 40 withdrawal_iteration 56 ltac:(vm_compute;reflexivity)). Qed.
Theorem Ylxv {F} (s:state 64 F)C:10000000000000<=C ->Yb2 wb s(Yi guestFn_create_ether)wd_credit_price ->Yb3 C wb s(Yi guestFn_incorporate_tx_into_block)Ylxq ->Yb3 C wb s wb withdrawal_cost.
Proof.
intros Big Credit Inc.
destruct(wd_parts wb s Credit)as(Iter&FreshWork).
assert(Loop:Yb3 C wb s(While withdrawal_guard withdrawal_iteration)
(YI(While withdrawal_guard withdrawal_iteration)+wd_iter_rate)).
{ refine(Ylxt C _ _ _ _ wd_iter_rate 56(Yyu C _ _ _ _ _ Iter)Iter Ylxu _ _).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- refine(N.le_trans _ _ _ _(N.mul_le_mono_r _ _ 56 Big));vm_compute;discriminate. }
assert(Head:Yb3 C wb s Qc2.fresh_tx_call 3706)by(apply Yyu;[vm_compute;reflexivity|exact FreshWork]).
assert(Tail:Yb3 C wb s wtail wd_end_rate).
{ unfold wtail;refine(paid_seq C _ _ _ _(1+(Ylxq+0))2 _(Ylxr _ _ C)).
refine(paid_call C _ _ _ _ _ Ylxq 0 _ _ _);[|reflexivity|intros;discriminate].
intros ps p sh Lookup;rewrite YkwA in Lookup;injection Lookup as<- <- <-;exact Inc. }
unfold withdrawal_cost;unfold Yi;cbn[guestFn_process_withdrawals panLang.body].
apply paid_seq;[exact Head|].
apply paid_dec,paid_dec,paid_dec,paid_seq;[exact Loop|exact Tail].
Qed.
Eval vm_compute in withdrawal_cost.
End Qdx3.
Module Qdx4.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdoG QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdoI QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import Qdx3 QeO QkE.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Import QdoT QdOp QdoU QdOo Qdx1 Qdx3.
Theorem Ylxw C:10000000000000<=C ->YF9 C wb Qdx3.withdrawal_cost.
Proof.
intro Big.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)
(Yav _ _(Yav _ _(Ykyn YcZ Yfy)(Ykyo YcZ Yfy))
(Yav _ _(withdrawal_create_price YcZ Yfy)(withdrawal_merge_price YcZ Yfy))))).
intros input ctxt s0 k((D&Un) & (Counts&Accounts) &Price&Merge)sys Root Ms Heap.
unfold start_setup in D;pose proof(Yae _ _ _ D)as B.
unfold YfC in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct(Counts sys Root)as(Out&Inn).
assert(Budget:Yb3 C wb sys(Yi guestFn_incorporate_tx_into_block)Ylxq).
{ refine(Ylxs wb sys C Big(Accounts sys Root)Out(Merge sys Root)_).
intros x At;exact(YkZ8(set_clock k s0)x 0 M0 B U0 P0(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)). }
exact(Ylxv sys C ltac:(lia) (Price sys Root)Budget sys(reached_root _ _)Ms Heap).
Qed.
End Facts.
End Qdx4.
Module Qdx5.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 QdIr Qmu QsR QdIv QbM Qa4y QcB QdIw QbW QvD QqL QJ QLx QxI QlY Qsg QeY QfK QhT Qek Qel Qke Qoa Qni QdJ2 QDi QEl QdLb QdJP Qqd QdJI QEj QCt QjZ.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh source_work.
Import Qaj QdLc Qtb QG QaT Qafq QdP0 QdP8 QdP9 Qdrr.
 
Import Qdru QeO QbW Qb2 Qdw Qke QdtS QdLE.
Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yi guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition Ylxx:=strlit "process_withdrawals".
Definition item c a d w(p:prog 64):=match p with|panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else if bool_decide(f=Ylxx)then Some(YI p+(w+0))else ordinary c p|_=>ordinary c p end.
Section Tail.
Variable last_price w:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=match fuel,p with|O,_=>Some last_price|Datatypes.S j,Seq(While _ _)q=>Yji 1(YoM(Some b)(pool c a b d j q))
|Datatypes.S j,Seq l q=>Yji 1(YoM(item c a d w l)(pool c a b d j q))
|Datatypes.S j,Dec _ _ _ q=>Yji(YI p)(pool c a b d j q)
|_,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Yb2 QG.entry_call start Yy4 bloom_call_price.
Hypothesis Calls:YanS QG.entry_call start c.
Hypothesis Sys:Yb3 C QG.entry_call start YsO a.
Hypothesis Req:Yb3 C QG.entry_call start request_program d.
Hypothesis Wd:Yb3 C QG.entry_call start(Yi guestFn_process_withdrawals)w.
Hypothesis Tx:Yb3 C QG.entry_call start Yek b.
Definition enough p v:=forall n,v=Some n ->Yb3 C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply Yyu;[exact Fl|exact(YlsC start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d w p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R.
2:{ destruct(bool_decide(m=Ylxx))eqn:WdEq;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in WdEq;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh Ylxx=Some([(strlit "pl",One)],(Yi guestFn_process_withdrawals,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Wd.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh request_name=Some([], (request_program,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yh system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(YsO,One)))by(vm_compute;reflexivity).
rewrite E in Decl;injection Decl as _<- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->QdvF.finish_paid C QG.entry_call start p n.
Hypothesis Done:QdvF.finish_paid C QG.entry_call start Qdnr.YGh last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(Yji 1(YoM x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(QdvF.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(QdvF.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq Yek q)(pool c a b d(Datatypes.S j) (Seq Yek q)).
Proof. intro Q;refine(seq_ok Yek q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma end_done:terminal Qdnr.YGh(pool c a b d O Qdnr.YGh).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as<-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaV(pool c a b d 15%nat YaV).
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
End Qdx5.
Module Qdx6.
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
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcvM QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QcvJ Qd6x QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QyI QdDP QdF Qh6 QdDQ QAq QRI QLK.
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
Import Q81 QTK Q62 QND Qc2y Q4F QlA Qcdv Qzw QUW Qcdz Qcdy QeT QXW QAV Q7C Qcu8 QUN Q6u.
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn QdLC QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO Qdtc Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM QTz QdLD QY5 QdOw QdPu QdPv QdUa QdUc QdUh QdUg QFS QdUk QdUl Qfg QdM7 QU0 Qqk QdUm Qdtd QdUx QyV QdlY QdV0 QVp QdQ2 Q1D QdV3 QdV4 QAN QBC QJN Qdl8 Qdte QdZ0 Qdtf Qdtj QdYq Qdtk Qdtl Qdu5 Qdu7 Qdu8 QdlZ QdUM Qdla QduA QduD QduG QduI QduJ QduL QduN QduO QduQ QdV5 Qdv0 Qdv3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import Qtb Qdv4 Qdv2 QdtS QdtT QdtU Qdru QdvB QdP9 Qdrr QU0 Qb2 QdLE Qfg Qke Qel Qe4 Qim QvD QdvE QdvC QeO.
Import Classical_Prop.
Import QxI.
Lemma Ylxy:QdPQ.covered_exit_facts_late 17.
Proof.
refine(YbT _ _ _(QdvB.covered_exit_facts_hold YcZ Yfy)).
intros input ctxt s0 k E T b last At Visit Time.
destruct(E T b last At Visit Time)as(bo&arr&pl&rows&n&bs&c&raw&stable&rcs&nib&data&m&cap&A&B&C&D&G&F&H&I&J&Small&R).
exists bo,arr,pl,rows,n,bs,c,raw,stable,rcs,nib,data,m,cap.
exact(conj A(conj B(conj C(conj D(conj G(conj F(conj H(conj I(conj J R))))))))).
Qed.
Definition fixed:N:=Qdvr.YlwR.
Definition last p:=Qdvd.allowance fixed(Y0Z p).
Import Qdvx Qdw0.
Definition Ylxz:=match YaV with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition remainder:=match YaV with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yly0:YaV=Seq(panLang.Call(Some(None,None)) (strlit "process_unchecked_system_transaction")Ylxz)remainder.
Proof. reflexivity. Qed.
Import Qdw6 Qdwy.
Definition Yly1(p:prices)cap n:=covered_starts(fun _ _ s0 k=>
(cap=234880305 \/limited(set_clock k s0)cap) ->YanS QG.entry_call(set_clock k s0)(Y0Z p) ->Yb2 QG.entry_call(set_clock k s0)YiU n).
Theorem Yly2(Ready:QdoE.Yljw) (p:prices)cap rate a b d k spent total:
(forall cost,region_quote Qdvc.YlwQ silent(QdvQ.known_env cost)Qdnr.YGh=Some(open_value cost(fixed,Qdvd.final_sites))) ->10000000000000<=rate ->YF9 rate YsO a ->YF9 rate Yek b ->YF9 rate request_program d ->Qdx5.pool(last p)Qdx3.withdrawal_cost(Y0Z p)a b d 15%nat YaV=Some k ->k+rate*cap<=spent ->1000<=spent ->region_quote(from_beacon spent)silent block_known YiU=Some total ->Yly1 p cap total.
Proof.
intros Final Big S T Req Price SmallCap Gap Head.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS(Yav _ _ YcZ(Qdx4.Ylxw YcZ Yfy rate ltac:(lia))))
(Yav _ _(Qdvq.covered_bloom_call_late 17 ltac:(lia) (QdvB.covered_exit_facts_hold YcZ Yfy)) (Yav _ _(Yav _ _(Qdvi.Ylwe 17 ltac:(lia)Ylxy)S) (Yav _ _ T(Yav _ _ Req(Yav _ _ QdvJ.Ylvm(Yav _ _ Qdnh.sharp_set(Yav _ _ Qdnh.sharp_root(QdoE.state_root_low Ready)))))))))).
intros input ctxt s0 r((D&Facts&Wd) &CheapBloom& (Hash&System) &Rows&Request&TailPrices&SetCost&RootCost&Z)Limit Calls.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
assert(Bloom:Yb2 QG.entry_call(set_clock r s0)Yy4 bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);vm_compute;discriminate. }
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock r s0)M B(YgE _(proj1 M)Sites))as(U&P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(Ylvc(set_clock r s0)u M B U P At)as(H&Cap).
rename Rows into Loop.
pose proof(Qdvd.YlwV fixed Final(set_clock r s0) (Y0Z p)M Hash CheapBloom Calls SetCost RootCost(fun s=>Qdvw.Ylwm input ctxt s0 r s D Sites)TailPrices Z rate ltac:(lia))as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)YsO sys))as[(sys&Reach)|Absent].
2:{ rewrite Yly0 in At,E,W.
pose proof(Qdw1.Ylwo _ _ _ _ _ _ _ _ QdKD.YkfI Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ Gap));vm_compute;discriminate. }
assert(Reduced:room u<=cap).
{ destruct Limit as[->|Limit];[|exact(Limit u At)].
destruct(Qdvx.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp&Ph&Low&High)&Size).
rewrite(YAd u hp Ph High);change(w2n Yz)with 2952790016;lia. }
pose proof(Qdx5.pool_ok(last p)Qdx3.withdrawal_cost(set_clock r s0) (Y0Z p)rate a b d M Bloom Calls System Request Wd Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(N.le_trans _ _ _(N.le_trans _ _ _ X(proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Reduced)))SmallCap).
Qed.
Lemma Yly3 p cap n:Yly1 p cap n ->Ylxn p cap n.
Proof. intro H;refine(YbT _ _ _ H);intros i c s k J L;exact(J(or_intror L)). Qed.
Lemma Yly4 p n:Yly1 p 234880305 n ->YlsE p n.
Proof. intro H;refine(YbT _ _ _ H);intros i c s k J;exact(J(or_introl eq_refl)). Qed.
End Qdx6.
Module Qdx7.
 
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
Import QaA QbA Qb3 QbI QcX Qdr Qkg Qzj QY QT Qag QU Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qh3 Qds Qcd QaH QaN QQ Qaw Q5h Qa9 Qeu Qab QaC QdB Qv6 QnD Qa0 QbJ QJ QbQ Qgh Qa4 Qaa QN Qdd Qfp Qaq Qas Qc1 Qae Qa3 Qdy Qam QiB Qay Qrj Qb1o QFE QiY Qamr Qad.
Open Scope N_scope.
Import alignment.
Import Qjn.
Local Opaque Yh guestAst evaluate.
Local Abbreviation lo:=(n2w 88:word 64).
Lemma Yly5 {F}(s6 s7:state 64 F)mv tx ev n:Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->Ya s6(strlit "tx")tx ->w2n tx+208<=w2n mv ->w2n mv+176<dimword 64 ->Yj s6 tx 200=panSem.Word n ->evaluate(Yel1,s6)=(None,s7) ->Yj s7 mv 96=panSem.Word n.
Proof.
intros Lm Le Lt Below Fit Cell Run;rewrite call_branch_shape in Run.
change(m_chain Yel6)with(Seq(Y3C 32(YKF 152))(Seq(Y3C 88(YKF 192))(Seq(Y3C 96(YKF 200))(m_chain(List.skipn 3 Yel6)))))in Run.
destruct(Ya3 _ _ _ _ Run)as(x1&R1&T1);destruct(Ya3 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya3 _ _ _ _ T2)as(x3&R3&T3).
assert(Lw:forall k(s:state 64 F)v,eval s(YKF k)=Some v ->exists w,v=ValWord w)by(intros k s v E;exact(Yg4 s _ v E)).
destruct(Y7X s6 x1 32 _ mv R1 Lm(fun v E=>Lw 152 _ v E))as(w1&_&K1&_&_&L1&_).
destruct(Y7X x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lm) (fun v E=>Lw 192 _ v E))as(w2&_&K2&_&_&L2&_).
destruct(Y7X x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lm) (fun v E=>Lw 200 _ v E))as(w3&E3&_&P3&_&L3&_).
assert(Lx:locals x3=locals s6)by congruence.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yel6) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Yel6 List.skipn List.In]in In;unfold Ya in Le.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Lx,Le in Ev;injection Ev as<-;eauto|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel8 _ x3 s7 mv T3 ltac:(rewrite Lx;exact Lm)Wd)as(K&_).
unfold Yj in*;rewrite K,P3.
2:{ intros o e In E;cbn[Yel6 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia. }
assert(T:Ya x2(strlit "tx")tx)by(unfold Ya;rewrite L2,L1;exact Lt).
pose proof(Yme x2 _ _ _(Ybe x2(strlit "tx")tx(n2w 200)T)E3)as Q.
assert(Far:forall o,o<=88 ->(tx+n2w 200)%w<>(mv+n2w o)%w)by(intros o O E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia).
rewrite K2,K1 in Q by(apply Far;lia);rewrite Cell in Q;symmetry;exact Q.
Qed.
Lemma Yly6 {F}(s6 s7:state 64 F)mv ev:code s6=Yh ->Ya s6(strlit "m")mv ->Ya s6(strlit "empty")ev ->w2n mv+176<dimword 64 ->evaluate(YOB,s6)=(None,s7) ->Yj s7 mv 96=panSem.Word(n2w 0).
Proof.
intros C Lm Le Fit Run;rewrite creation_branch_shape in Run.
destruct(YelD _ _ _ _ _ s6 s7 Run)as(b1&ls1&rt1&v1&u1&last&En1&Ev1&Inner& ->).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in*.
destruct(YelD _ _ _ _ _ en last Inner)as(b2&ls2&rt2&v2&u2&last2&En2&Ev2&Tail& ->).
assert(Cen:code en=Yh)by(unfold en;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Ev1);exact C).
destruct(Y9l en u2 _ b2 ls2 rt2 v2 Cen En2 Ev2)as(p&nb&_&_& -> &_).
set(en2:=set_var(strlit "ct")(ValWord p)(set_locals(locals en)u2))in*.
destruct(Ya3 _ _ _ _ Tail)as(y1&Ec&Es).
destruct(YbE _ _ _ _ _ Ec Logic.I)as(vs3&b3&ls3&rt3&v3&z3&_&_&_&_&Ey1).
assert(Lct:Ya y1(strlit "ct")p)by(subst y1;unfold Ya,en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lmy:Ya y1(strlit "m")mv)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite YgA by discriminate;unfold en;cbn[set_locals locals];rewrite YgA by discriminate;exact Lm).
assert(Ley:Ya y1(strlit "empty")ev)by(subst y1;unfold Ya;cbn[set_locals locals];unfold en2;rewrite YgA by discriminate;unfold en;cbn[set_locals locals];rewrite YgA by discriminate;exact Le).
clearbody en en2;clear Ey1 Tail Ec.
change(Yj last2 mv 96=panSem.Word(n2w 0)).
change(m_chain Yel7)with(Seq(Y3C 32(Var Local(strlit "ct")))(Seq(Y3C 88(Var Local(strlit "empty")))(Seq(Y3C 96(panLang.Const(n2w 0)))(m_chain(List.skipn 3 Yel7)))))in Es.
destruct(Ya3 _ _ _ _ Es)as(x1&R1&T1);destruct(Ya3 _ _ _ _ T1)as(x2&R2&T2);destruct(Ya3 _ _ _ _ T2)as(x3&R3&T3).
unfold Ya in Lct,Ley,Lmy.
destruct(Y7X y1 x1 32 _ mv R1 Lmy ltac:(intros v E;cbn[eval]in E;rewrite Lct in E;injection E as<-;eauto))as(w1&_&_&_&_&L1&_).
destruct(Y7X x1 x2 88 _ mv R2 ltac:(rewrite L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;rewrite L1,Ley in E;injection E as<-;eauto))as(w2&_&_&_&_&L2&_).
destruct(Y7X x2 x3 96 _ mv R3 ltac:(rewrite L2,L1;exact Lmy)ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w3&E3&_&P3&_&L3&_).
cbn[eval]in E3;injection E3 as<-.
assert(Wd:forall o e,List.In(o,e)(List.skipn 3 Yel7) ->forall(s:state 64 F)v,locals s=locals x3 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v _ Ev;cbn[Yel7 List.skipn List.In]in In.
destruct In as[E|[E|[E|[]]]];injection E as<- <-;first[exact(Yg4 s _ v Ev)|cbn[eval]in Ev;injection Ev as<-;eauto]. }
destruct(Yel8 _ x3 last2 mv T3 ltac:(rewrite L3,L2,L1;exact Lmy)Wd)as(K&_).
unfold Yj;rewrite K,P3;[reflexivity|].
intros o e In E;cbn[Yel7 List.skipn List.In]in In;destruct In as[Q|[Q|[Q|[]]]];injection Q as<- <-;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by lia;lia.
Qed.
Definition Yly7 {F}(s:state 64 F)mv(dlen:word 64):=Yj s mv 96=panSem.Word(n2w 0) \/Yj s mv 96=panSem.Word dlen.
Theorem Yly8 {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yo m h0 ->w2n h0<=w2n Yz ->YkJ bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YAG s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->
(exists hp,Yo s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yz) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YKF 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) ->
(forall u,reached YMA s5 YOB u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YelF m h0 bo arr pl rows n bs cells u(clock site)) ->
(exists st pad,Yb5 s5 st pad YG) ->forall tx dlen,Ya s5(strlit "tx")tx ->w2n tx+208<=w2n mv ->Yj s5 tx 200=panSem.Word dlen ->caller_path Ym6 YcP site YMA s5 ->Ya site(strlit "m")mv/\Yly7 site mv dlen.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)tx dlen Tx5 TxLow Len5 R.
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
assert(Cell7:Yly7 s7 mv dlen).
{ destruct(bool_decide(r=n2w 0));cbn[negb]in E7.
- change(evaluate(YOB,s6)=(None,s7))in E7.
left;exact(Yly6 s6 s7 mv hp5(proj1 M6)Lm6 Le6 ltac:(pose proof(w2n_lt tab);lia)E7).
- change(evaluate(Yel1,s6)=(None,s7))in E7;right.
refine(Yly5 s6 s7 mv tx hp5 dlen Lm6 Le6 _ TxLow ltac:(pose proof(w2n_lt tab);lia)_ E7).
+unfold Ya;rewrite Lc6 by discriminate;exact Tx5.
+unfold Yj;rewrite Mem6;exact Len5. }
assert(Post:(r=n2w 0 ->Yj s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yj s7 mv field=Yj s6 mv field) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\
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
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yel1,s6)=(None,s7))in E7.
destruct(YelC m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yo;rewrite G7;exact Hs6|split;[exact(Ylx _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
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
split;[unfold Ya;rewrite L11,L10,L9,L8;exact Lm7|].
unfold Yly7,Yj in*;assert(Off:w2n(mv+n2w 96)%w=w2n mv+96)by(apply Yxq;pose proof(w2n_lt tab);lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yxq in E by(pose proof(w2n_lt tab);lia);lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 96)%w(or_introl(conj eq_refl eq_refl)))by(unfold YB;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);exact Cell7.
Qed.
Theorem Yly9 {F}(a:state 64 F)mv bo arr pl rows n bs cells site:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->YkJ bo arr pl rows n bs cells a ->(exists c,cells c) ->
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
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YelF a mv bo arr pl rows n bs cells u(clock site)) ->forall tx dlen,Ya a(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+208<=w2n mv ->Yj a tx 200=panSem.Word dlen ->caller_path Ym6 YcP site YjI a ->Ya site(strlit "m")mv/\Yly7 site mv dlen.
Proof.
intros Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA tx dlen Txa TxLo TxHi Len R.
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
apply(Yekr a mv bo arr pl rows n bs cells s1 tab stop site YjI a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia)
(Ylx _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(Yekw a mv bo arr pl rows n bs cells s3 tab site YjI a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
change(w2n YG)with 2701132496 in TxLo,G80.
assert(Off:w2n(tx+n2w 200)%w=w2n tx+200)by(apply Yxq;pose proof(w2n_lt mv);lia).
refine(Yly8 a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ylx _ _)Atk Ti5 Gk Hp5
M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab _ _ _ tx dlen _ TxHi _ R5).
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YB;change(w2n lo)with 88;lia.
+intros u AtU Mem Send;apply(GA u(Yn _ _ _ _ _ _ Q5 AtU)).
*rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
*intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2).
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yal _ _ Cs YjI a YMA s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yal _ _ Cp YjI a YMA s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
+unfold Ya;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;rewrite La_s1 by discriminate;exact Txa.
+unfold Yj in*;rewrite(Mc5(tx+n2w 200)%w ltac:(lia)ltac:(lia)),(Mc3(tx+n2w 200)%w ltac:(unfold YB;change(w2n lo)with 88;lia)),
(Low1(tx+n2w 200)%w ltac:(lia)),(Ksn(tx+n2w 200)%w ltac:(lia));exact(eq_trans(Low(tx+n2w 200)%w ltac:(lia))Len).
Qed.
End Qdx7.
Module Qdx8.
 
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf Q1S QdZ3 Q6m Q7X QY QmS Qa7g Q5N.
Import QdZ4 QN3.
Import QGn Qax Qkh Qbj Qa7b Qjn.
Local Definition YlyA(p:prog 64):=match p with Dec x _ _ _=>bool_decide(x=Q1S.access_key)|_=>false end.
Local Definition any_call(f:funname):=existsb(fun g=>bool_decide(f=strlit g))["count_tokens_in_data";"u256_is_zero";"memeq"].
Local Definition YlyB:prog 64:=match Y5J with Dec _ _ _(Dec _ _ _ q)=>q|_=>Skip end.
Local Definition YlyC:exp 64:=match Y5J with Dec _ _ e _=>e|_=>Const(n2w 0)end.
Local Example body_shape:Y5J=Dec(strlit "data")One YlyC(Dec nkey One(Yv6 200)YlyB).
Proof. vm_compute;reflexivity. Qed.
Local Example tail_marked:YlyA Yb9r=true/\YlyA Y5J=false/\
YlyA(Dec nkey One(Yv6 200)YlyB)=false/\local_path_check nkey any_call YlyB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example fees_closed:forallb(YaG YlyA any_call)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YlyB Yb9r Y5J YlyC.
Lemma YlyD {F}(s a:state 64 F)tx n:code s=Yh ->Ya s(strlit "tx")tx ->reached Y5J s Yb9r a ->Ya a nkey n ->Yj s tx 200=panSem.Word n.
Proof.
intros C Tx R Nn;destruct tail_marked as(Mt&Mb&Mn&Check).
destruct(Ya2 _ _ _ _ R)as[(E&_)|(q&u&Edge&Rest)];[rewrite E in Mb;congruence|].
rewrite body_shape in Edge;inversion Edge;subst.
destruct(Ya2 _ _ _ _ Rest)as[(E&_)|(q&w&Edge2&Rest2)];[rewrite E in Mn;congruence|].
inversion Edge2;subst.
pose proof(YbkI YlyA any_call nkey YlyB(set_var nkey val0(set_var(strlit "data")val s))fees_closed C Check _ _ Rest2 Mt)as Same.
lazymatch goal with H:eval _(Yv6 200)=Some _|- _=>rename H into Ev2 end.
unfold Ya in Nn;rewrite Same in Nn;cbn[set_var set_locals locals]in Nn;rewrite FLOOKUP_UPDATE in Nn.
destruct(decide _)as[_|Bad]in Nn;[|contradiction Bad;reflexivity];injection Nn as ->.
rewrite(Yb9c _ s)in Ev2;[exact(YbCb s tx 200 n Tx Ev2)| |reflexivity|reflexivity].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Transparent YlyB Yb9r Y5J YlyC.
Theorem YlyE {F} (s t:state 64 F)ret:forall tx,Ya s(strlit "tx")tx ->mapped s ->evaluate(Y5J,s)=(Some(panSem.Return ret),t) ->exists ws n r v,Yj s tx 200=panSem.Word n/\YbAL s ws/\ (eval s(Yv6 0)=Some(ValWord(n2w 0)) ->ws=[]) /\ w2n n<=Yjt 1/\r<=12000/\
ret=panSem.RStruct[v;ValWord(n2w 0);ValWord(n2w((4*w2n n+YbAG ws)*16+(12000+r)))].
Proof.
intros tx Tx M E;destruct(YbAo _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(YgK _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ma':mapped a)by(split;[rewrite(Ylt _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
destruct(YbAO a z ret Ma' Seg)as(ws&q&fin&Receipt&Qpath&_&_&_&Tok).
pose proof(YbAP _ _ _ _ _ Qpath _ Path)as ->.
assert(Chosen:exists widths,YbAL a widths/\ (eval a(Yv6 0)=Some(ValWord(n2w 0)) ->widths=[]) /\ Ya charge Y8V(n2w(YbAG widths))).
{ destruct(classical_dec(eval a(Yv6 0)=Some(ValWord(n2w 0))))as[Legacy|Typed].
- exists[];split;[left;auto|split;[auto|exact(YlIB a z charge ret Legacy Seg Path)]].
- exists ws;split;[exact Receipt|split;[contradiction|exact Tok]]. }
clear Receipt Tok Qpath ws;destruct Chosen as(ws&Receipt&Chose&Tok).
destruct(YaD Yb9X Yb9Z charge last ret eq_refl Work)as(mid&B&Tail).
destruct Prices as(Nn&_&Rec&_&Size&_&Cap&_).
assert(Nmid:Ya mid nkey n).
{ unfold Ya;rewrite(QaO.Ybi nkey Yb9X eq_refl _ _ _ B Logic.I),(Slots nkey(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Nn. }
assert(Rmid:Ya mid recipient r).
{ unfold Ya;rewrite(QaO.Ybi recipient Yb9X eq_refl _ _ _ B Logic.I),(Slots recipient(or_intror(or_introl eq_refl)));exact Rec. }
assert(Tmid:Ya mid Y8V(n2w(YbAG ws)))by(unfold Ya;rewrite(QaO.Ybi Y8V Yb9X eq_refl _ _ _ B Logic.I);exact Tok).
destruct(YlIA mid _ ret n r ws Nmid Rmid Tmid Tail)as(v&Value).
assert(Fa:forall off,eval a(Yv6 off)=eval s(Yv6 off))by(apply Yb9c;[exact TxA|exact Ma|exact(YbD _ _ _ _ R)]).
exists ws,n,(w2n r),v;split;[exact(YlyD s a tx n(proj1 M)Tx R Nn)|].
split;[|split;[rewrite<-(Fa 0);exact Chose|auto]].
unfold YbAL in*;destruct Receipt as[(-> &Tag)|(p&k&Addr&Nrows&Rows)].
- left;rewrite<-Fa;auto.
- right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nrows|]].
pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows.
Qed.
Definition YlyF {F}(s:state 64 F)tx:=exists p count widths,Yj s tx 208=panSem.Word p/\Yj s tx 216=panSem.Word count/\list.LENGTH widths=w2n count/\slots widths<=92274688/\
stored_widths(memory s)p 0 widths.
Definition YlyG {F}(s:state 64 F)tx:=exists n,Yj s tx 200=panSem.Word n/\w2n n<=262144.
Theorem YlyH {F} (s t:state 64 F)tx ret:Ya s(strlit "tx")tx ->mapped s ->evaluate(Yanc,s)=(Some(panSem.Return ret),t) ->YlyF s tx ->YlyG s tx.
Proof.
intros Tx M Run Listed;pose proof(proj1 M)as C.
destruct(YaMp _ _ _ C Run)as(gas&reg&fl&_&Val&_&_&Limit).
destruct(Yyx _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&val&z&endst&Args&L&R&Calc&Cont&Tail).
assert(D:FLOOKUP Yh(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Y5J,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yb9b s _ _ _ _ _ _ _ Args D C L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
destruct(YlyE child z val tx Local M Calc)as(ws&n&r&v&Cell&Receipt&Legacy&Data&Rec& ->).
exists n;split;[exact Cell|].
pose proof(YbAS _ _ Receipt)as Rows.
assert(Keys:slots ws<=92274688).
{ destruct Receipt as[(-> &_)|(q&m&Q&NumM&Cells)];[vm_compute;discriminate|].
destruct Listed as(p&count&widths&Base&Num&Len&Keys&Stored).
pose proof(YbCb _ _ _ _ Local Q)as Bq.
pose proof(YbCb _ _ _ _ Local NumM)as Bm.
change(Yj s tx 208=panSem.Word q)in Bq;change(Yj s tx 216=panSem.Word m)in Bm.
rewrite Base in Bq;injection Bq as<-;rewrite Num in Bm;injection Bm as<-.
assert(Same:widths=ws)by(eapply YbBt;[exact Cells|exact Stored|exact Len|intros;reflexivity]).
subst ws;exact Keys. }
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(u&last&_&Slots&End).
apply Yt3 in End;change(FLOOKUP(locals u)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
injection End as<-;unfold YaMo in Val;injection Val as _<-.
change(Yjt 1)with 31104957929 in Data;change(Yjt 24)with 1296039915 in Rows.
clear - Limit Keys Rows Data Rec.
change(w2n(n2w((4*w2n n+YbAG ws)*16+(12000+r)):word 64)<=N.min(w2n gas)16777216)in Limit.
rewrite w2n_n2w in Limit;unfold YbAG in Limit.
rewrite N.mod_small in Limit by(change(dimword 64)with 18446744073709551616;lia).
pose proof(N.le_min_r(w2n gas)16777216);lia.
Qed.
Import QG QJ QQ QnD QN QT Qab Qaa Qaj Qav QU Q3B Qam Qvh Q4y Q7Q QSq Qcf Q7D Qbp QN3 QaN Q3D QCE Qkg QSY QaM Qai Qad Qae Q5i Qaw Qah QdK Qan Qaf ProtectedGlobal Qag QdZ6 QdZD QZ QaXP Q7X.
Local Abbreviation price:= (Yfd "price").
Local Abbreviation charge:=(Yfd "intrinsic").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Theorem YlyI {F}(start m p:state 64 F)tx:mapped start ->reached QG.entry_call start(Ydg false)m ->caller_path price YfS p(Ydg false)m ->Ya p(strlit "tx")tx ->YlyF p tx ->YlyG p tx.
Proof.
intros M R Path Name Listed.
destruct YlIG as(First&Slots&Read).
destruct(YwK charge price _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ R(cut_path_reaches _ _ _ _ _ Head)))as Ms.
assert(Tx:Ya s(strlit "tx")tx)by(unfold Ya in*;rewrite(YxA _ _ _ _ _ _ Tail Slots)in Name;exact Name).
destruct(YfJ _ _ _ _ _ Tail)as(last&Before&Data).
assert(Env:@read_env F validation)by(intros f D;unfold validation in D;apply bool_decide_spec in D;subst;exact Yadx).
pose proof(Yf7 _ Env _ Read _ _ _(proj1 Ms)Before)as Kept.
pose proof(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory s)as Mem.
unfold YlyF,YlyG,Yj in*;rewrite Mem in*.
assert(No:price YaeM=false)by reflexivity.
unfold YaeM in No,Tail.
destruct(YPw _ _ _ _ _ _ _ _ _ No Tail)as(pc&ls&rt&v&z& (vs&Args&L&_) &Calc&_).
assert(D:FLOOKUP Yh(strlit "validate_transaction")=Some([(tx_key,One);(Y0w,One)],(Yanc,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)D L)as ->.
pose proof(Yb9b s _ _ _ _ _ _ _ Args D(proj1 Ms)L)as Param.
set(child:=set_locals ls(dec_clock s))in*.
assert(Local:Ya child(strlit "tx")tx)by(unfold Ya,child;cbn[set_locals locals];unfold tx_key in Param;rewrite Param;exact Tx).
exact(YlyH child z tx v Local Ms Calc Listed).
Qed.
Lemma YlyJ {F}(p en:state 64 F)tx hp:YcrS en tx ->Yo en hp ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n hp ->memory p a=memory en a) ->YlyF p tx/\(forall i,i<=216 ->Yj p tx i=Yj en tx i).
Proof.
intros(a&n&widths&Base&Num&Len&K&S& (h&fp&sp&Ph&_&Above&Region) &Low)H Words.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as<-.
assert(Header:forall i,i<=216 ->Yj p tx i=Yj en tx i).
{ intros i B;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
split;[|exact Header].
exists a,n,widths;rewrite !Header by lia;split;[exact Base|split;[exact Num|split;[exact Len|split;[exact K|]]]].
apply(YbCC(memory en));[exact S|].
intros j J;assert(Cast:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[lia|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Low _ Cast);lia|exact(Region _ Cast)].
Qed.
End Qdx8.
Module Qdx9.
 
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
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU.
Import QcEK QcEy QcFR QcED QcFS Qb2u Qay QcFU QcFV QcFN QbX6 QcFT QgF QYj QPO QRc Qcj Q5D QcFP QcFO QpE Qlo QPI QJP QjR QcFB QcF8 Qcb QcFQ Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ Qcb QcFW QcFi.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Example environment_path_slots:first_before(Yfd "price")YeE(Ydg false)=Some YfS/\
spine_slot YeE(strlit "tx")(Ydg false)=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Import QdZ6 QdZD QcFM Qdx8 QaXP.
Lemma YlyK {F}(s:state 64 F)tx hp:YcrS s tx ->Yo s hp ->w2n tx+208<=w2n hp.
Proof.
intros(a&n&widths&_&_&_&_&_& (h&fp&sp&Ph&_&Above&_) &_)H.
unfold Yo in H;rewrite(proj1 Ph)in H;injection H as<-;lia.
Qed.
Theorem YlyL input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->exists decoded ts,Ya en(strlit "tx")decoded/\Yo en ts/\w2n decoded+208<=w2n ts/\YcrS en decoded/\YlyG en decoded.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwK(Yfd "price")YeE _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhok input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
exists decoded,hp;split;[exact Named|split;[exact(proj1 Ap)|]].
destruct(YhnX start en lower decoded M At Te Input Named)as(_&Pre&_);split;[exact(YlyK _ _ _ Pre(proj1 Ap))|split;[exact Pre|]].
assert(TpName:Ya p(strlit "tx")decoded).
{ destruct(YbE _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_&Em).
unfold Ya;rewrite(YxA _ _ _ _ _(strlit "tx")Head eq_refl),Em;exact Named. }
destruct(YlyJ p en decoded hp Pre(proj1 Ap))as(Listed&Header).
{ intros a Lo Hi;apply PriceWords;[change(2701132496<=w2n bs)in Sponge;lia|right;lia|exact Hi]. }
destruct(YlyI start m p decoded M Rm Head TpName Listed)as(n1&Cell&Small).
exists n1;split;[rewrite<-Header by lia;exact Cell|exact Small].
Qed.
End Qdx9.
Module QdxA.
 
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
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qca Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu Qcrd QiK QmA Qtn.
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
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml QaY Qau QkR QPL QwB QaX Qbw QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM QMX Qw1 QiB QTk Qcre QcEx Q6u Qb2f QbXD QcEK QcEy QcED QcFS QcE4 QaT Qax Qkh Qbi QcFU QcFA QcFf QcFh QcFe QcFg QcFX QbXB QoI QoZ Qjn Qaw4 QgF QYj QPO QRc Qcj Q5D QcFP QcFO Qlo QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcF8.
Import QcFQ Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ.
Import QcFW QpE QcFB QcFN QPI QJP Qmw QbW QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QHr QcFt QcFv QcEV QoY QSM QRx QcEW QcG0 QcFj QSS QcFi Qcrf QcG2 QmA.
Import Qb20 Qb2I Qb2u Qb2K Qb29 Q4k QcFV QSq Qdx7.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Definition YlyM {F}(e:state 64 F):=exists tx ts n,Ya e(strlit "tx")tx/\Yo e ts/\
w2n YG<=w2n tx/\w2n tx+208<=w2n ts/\Yj e tx 200=panSem.Word n/\w2n n<=262144.
 
Definition YlyN {F}(s:state 64 F):=exists msg,Ya s(strlit "m")msg/\
exists n,Yj s msg 96=panSem.Word n/\w2n n<=262144.
Theorem YaWc input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall pre m site,reached QG.entry_call start Yai pre ->inv pre ->Yj pre bo 24=Yj first bo 24/\Yo0 pre bs bo arr ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->caller_path Ym6 YcP site(Ydg false)m ->lower<=clock site ->inv m ->YeaT bo arr pl rows n bs cells m ->
(forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->YlyM e) ->YlyN site.
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YCI input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yqa input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables Data.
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
assert(InvE:forall e,caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(YhmZ input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
destruct(YwK Ylp Ym6 _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(YwK YeE Ylp _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(YaE _ _ _ _ Ras)as Ta;pose proof(YaE _ _ _ _ Rea)as Te.
pose proof(InvE e ToE ltac:(lia))as Ie.
assert(Fl:Yelr e bs(w2n YG)).
{ pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(Yhlu e bs pl rows n bo arr c Cat row tab Member RowSlot);lia. }
assert(Bs:w2n bs<=w2n bo)by lia.
pose proof(Yae _ _ _ D)as B.
pose proof(Yn _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yelx start e a bo arr pl rows n bs cells M B Cells AtE EtoA Sponge Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&OrdA).
pose proof(Yn _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeaL start m lower M B U P Mid ltac:(pose proof(YaE _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm pre m e a mv At Initial Fresh ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit)as(((nk&Nk&Bound) &RowsA) &Recipient).
assert(NkVal:w2n(n2w nk:word 64)=nk)by(rewrite w2n_n2w;apply N.mod_small;change(nk<18446744073709551616);lia).
destruct(Yela m a h mv(n2w nk)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(YbxA start e Yeb M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
destruct(Data e ToE ltac:(lia))as(tx&ts&dlen&NameE&Hts&FloorTx&RoomTx&Cell&Small).
unfold Yo in Hts,He;rewrite He in Hts;injection Hts as<-.
pose proof(OrdA eh He)as Oh.
assert(TxA:Ya a(strlit "tx")tx)by(unfold Ya;rewrite(YxA _ _ _ _ _(strlit "tx")EtoA eq_refl);exact NameE).
assert(CellA:Yj a tx 200=panSem.Word dlen).
{ unfold Yj in*;rewrite(Yemh e a eh _ _(tx+n2w 200)%w Me He Le(Yelw start e M B AtE)EtoA);[exact Cell| |];rewrite Yq by(pose proof(w2n_lt eh);lia);lia. }
destruct(Yly9 a mv bo arr pl rows n bs cells site Ma Ha Limit Ia Cells Sp ltac:(exists Yc9,Yc8;exact Lay)KS KK)with(tx:=tx)(dlen:=dlen)as(Named&Short).
- intros sn s1 tab Q Cr Hp.
destruct(Yemb start sn s1 tab M B(Yn _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L0&R0).
split;[exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L0;lia|exact R0]]|].
split;[exact(RowsA sn s1 tab Q Cr Hp)|].
exact(YeoG start e a sn s1 mv tab M B AtE EtoA Ha Limit OrdA Recipient Q Cr Hp).
- intros u R Send MemKeep.
destruct(Hits e a u mv ToE ltac:(lia)EtoA Ha OrdA R Send MemKeep)as(key&Name1&Pair).
exact(YemF a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name1(Pair _)).
- exact TxA.
- exact FloorTx.
- lia.
- exact CellA.
- exact After.
- exists mv;split;[exact Named|destruct Short as[Z|Z]].
+exists(n2w 0);split;[exact Z|change(0<=262144);lia].
+exists dlen;split;[exact Z|exact Small].
Qed.
Theorem YlyO input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->forall entered fresh,reached QG.entry_call start Yai entered ->evaluate(Qc2.fresh_tx_call,entered)=(None,fresh) ->caller_path Ym6 YcP sc(Ydg false)fresh ->YlyN sc.
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
intros en mid Ren Fresh Path.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexi start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YVn start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
apply(YaWc input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables).
intros e PathE TimeE.
assert(Body1:forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v)by(intros u v r Ru Ev Tv Gu;exact(Body u v r Ru Ev ltac:(lia)Gu)).
assert(Inp:forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(proj1(Spans iter T R))).
destruct(Qdx9.YlyL input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(tx&hp&Nm&Hen&Room&_& (dlen&Cell&Small)).
destruct(QdZG.YlIX input ctxt s0 k first en mid e lower bs pl rows n bo arr ws D U P Init Body1 Inp Ren Fresh PathE TimeE Mf Seed Low Sponge BsBo BoArr Code)as(_&_&_&_&tx1&hp1&Nm1&NmE&Hen1&Ts&Keep& ((LocE&_) &_) &Lo&_).
unfold Ya in Nm,Nm1;rewrite Nm in Nm1;injection Nm1 as<-.
unfold Yo in Hen,Hen1;rewrite Hen in Hen1;injection Hen1 as<-.
assert(Rm:reached QG.entry_call start(Ydg false)mid)by(eapply reached_child;[exact Ren|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ PathE))as AtE.
destruct(Yhp4 input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init Body1 Spans Mf Seed Low Sponge BsBo BoArr Code en mid e Ren Fresh PathE TimeE)as(_& (tx2&r2&eh&Nm2&_&_&He&Hr&_) &_).
unfold Ya in NmE,Nm2;rewrite NmE in Nm2;injection Nm2 as<-.
exists tx,eh,dlen;split;[exact NmE|split;[exact He|split;[exact Lo|split;[exact(Qdx9.YlyK _ _ _ LocE He)|split;[|exact Small]]]]].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdxA.
Module QdxB.
 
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
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y QND QcHO QcC6 QbXK QcBt QaD Qa4 QHr QcHP QlA QBL QdX QY.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Import QaN QnD QdxA.
Theorem YlyP input ctxt s0 k lower(eligible:word 64->Prop):
(forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YhsX eligible start(lower+1) ->forall sc,reached QG.entry_call start YcP sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yai entered ->evaluate(Qc2.fresh_tx_call,entered)=(None,fresh) ->caller_path Ym6 YcP sc(Ydg false)fresh ->YlyN sc.
Proof.
intros Eligible D start U P Res sc Site Time entered fresh Renter Fresh0 Path0.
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
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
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
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Yga b bo arr pl rows n bs ws u ->Yga b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yey6 start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yai pre ->lower+1+1<=clock pre ->YkJ bo arr pl rows n bs(fun c=>c=ws)pre ->YjT pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhs5 input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
exact(YlyO input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low
BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time entered fresh Renter Fresh0 Path0).
Qed.
Theorem YlyQ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->forall sc,reached QG.entry_call start YcP sc ->lower+1<=clock sc ->forall entered fresh,reached QG.entry_call start Yai entered ->evaluate(Qc2.fresh_tx_call,entered)=(None,fresh) ->caller_path Ym6 YcP sc(Ydg false)fresh ->YlyN sc.
Proof.
intros D start U P Res.
refine(YlyP input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws)
(fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QdxB.
Module QdxC.
 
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
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QkD Qcc QjA QZ QlN QjW QaF QbK Qaj QmZ QqP Qiz QoB Qrd QbG QaU QQ QbS QaK QnA Qdj Qk1 Qab Qai QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qh6 Qmh QJ Qac Qil Qb4 QmL Qct Qaa QN QG Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QxE Qk6 QcUn QcUm QbBF QbBM QbVw.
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
Import alignment.
Import SourceSemantics Parameters.
Import QFa QbWX QbWZ QxN QbeF QI1 QbeH Qar QT Qag Qci QjA QZ Qap QjW QaF Qaj QaD QaU QQ Qab QdT Qj8 Qw2 QdG Q5J Qaf Qao QJ Qbu Qah QhD QvA QqA QYG Qaa QN QdC QG QkT Qm1 Qla Qas QOZ Qcf5 QaV QcR Qe0.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qbl Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF QoD Qbo QuE Qdo.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee QeH QY QT QU Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ QZ Qap Qbg QaF Qaj Qvc Qm5 QjX QQ Qab QBm Qai QJ Qac QDh Qaa Qm3 QN QkC QdC QG Qae Qbf Qad Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN Qb6 QJj Qaf Qgw QAn Qmv QNi Qa2 Qmy Qao Qjq Qj0 Qak.
Import QaL QaG SiteTracker QqA QvA QCd QFa Qau Qj4 QbS.
Import QyW QRT QSc QjK Qli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax Qdu QdG Qaf QN QHO Qa6h Qa6q Qa2j QaAI Qgd Qbj Qbw QdWZ QkT Qj8 QaU QacO Qbe Qah QdW8 Qk6 QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import Q9B QZg QMY Qad QaL Qiz Qak QaG QbG QaD Qse QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
Import ffi.
Import List.
Import QcHQ QcID Qcu Qar Qxy QcHa QaX QdE Qfn Qdm QdG Qac Qb4 Qa4 Qq5 QcHY QcHe QcHf QcHg QcHh QcHj Qey Qj4 QOF QdV Qaq Qas QcHk QcHl QcHm QcHo QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF Qh6 QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah Qej QoH Qn4 QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ QcI8 QcI9 QZK Quk QcIA QcIB QcIC QcHi QHr QaW Qea QlH QgT Qae.
Import Parameters SourceSemantics.
Import Qcdg Qey Qi8 QcI9 QcI5 Qzu QcHZ QcHf QcHa QcID QcIA QcIB QcE3 QcHh QcI8 QcHT Q0u QcHU Qej QZK Qwm QcG3 Qcda Qcdb Qcdd Qcdi QlA QbRX QcIE QFg QcHG QcHF Qav QMs QT9 Q6S QcoJ Qd4z QPE QYY Qd2I Qd2Z Qj6 QQO QcPo QRr QCK Qdz Qfo QaNb Qg2 QcHQ QcIC QcHp Qd58 Qd5B Qd5C Qd5D QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF Qh6 QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import Qac QQd Q4w Qbg Qer Qct Qq5 Qw7 QjM QZs Q2D QZ QXw QNZ QNJ QcR Qbu QbX Qaa QtK QqG QCM Qag Qcc QKd QaF Qa5 Qav Qc7 QmZ QXI Qq1 Qey Qd5G Qc8 QcHp QdF Qh6 Qej QlA Qd58 Qd5D Qd5H Qd5K QxE Qdt QGp QW9 Qj6 Qcb Qd5n Qd5o.
Import panLang.
Import QbNv QkT QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF Qh6 QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import panLang.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qh6 Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ Qcc Qag Qap QG QJ Qao Qaf QN QT Qaa QiF QaP Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QZ QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QciA QcHS QOF Qas Qar Qdt QciB QUv Qey Qcf6 QYG QkT Qci QaU Qbo Qae Qad QbP QcUm QcUn.
Import HostMemory.
Import alignment.
Import Qd5p QSR QdWa Q1j QYG QOF QcUn QcUm QacO Qbu Qbe QOZ Qcf5 QaV QUv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
 
Theorem YlyR(Reg:T->Prop) (p z x:T)r lower site args:
(forall a b,mapped a ->Yln a b ->Reg a ->Reg b) ->mapped p ->Reg p ->evaluate(prologue,p)=(r,z) ->lower<=clock z ->YTk Reg p lower(strlit "move_ether") ->YTk Reg p lower(strlit "emit_transfer_log") ->reached prologue p site x ->YN site(strlit "run_precompile")args ->Reg x.
Proof.
intros Frame Mp Init Run Time Move Emit At Here.
set(Tracked:=YinJ Reg).
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YksI as(Closed&Prefix).
set(Inv:=fun s:T=>forall v,Yy v=Yy s ->memaddrs v=memaddrs p ->be v=be p ->Tracked v).
assert(End:Inv x).
{ refine(QacO.reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue p
Inv _ _ _ Closed prologue Prefix p site x(proj1 Mp)(reached_root _ _)_ At Mark).
- intros s t Same Prior v Eq Dom Byte;exact(Prior v(eq_trans Eq Same)Dom Byte).
- intros q Pure u o t Now Prior RunQ _ v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
exact(Ydq _(@YbV HostMemory.HostMemory 3)q Pure u t o(YP _ _(proj1 Mp)_ _ Now)RunQ).
- intros q f args0 Ok Called u b ls rt o t Now Prior Enter RunQ Flow.
pose proof(path_mapped _ _ _ _ Mp Now)as Mu.
pose proof(YbN _ _ _ _ _ _ _ _ _ Now Called Enter)as Visit.
destruct(evaluate_invariants _ _ _ _ RunQ)as(Dom1&_&Byte1&_).
pose proof(YbD _ _ _ _ Visit)as Dom0;pose proof(reached_byte_order _ _ _ _ Visit)as Byte0.
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+intros v Eq Dom Byte;refine(Prior v(eq_trans Eq _)Dom Byte).
destruct Enter as(vs&Args&Look&Tick);pose proof(proj1 Mu)as Cu;rewrite Cu in Look.
exact(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t o Cu RunQ).
+apply bool_decide_spec in M;subst f.
pose proof(YaO _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YinL Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Move q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YinM Reg t v);[|exact(YinK Reg t(YQ _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
+apply bool_decide_spec in M;subst f.
pose proof(YaO _ _ _ _ Visit)as Tm;rewrite Run,RunQ in Tm;cbn[snd]in Tm.
pose proof(YinL Reg Frame _(Prior(set_locals ls(dec_clock u))eq_refl Dom0 Byte0))as Ru.
pose proof(Emit q u args0 b ls rt o t Now Called Enter Visit RunQ Flow ltac:(lia)Ru)as Rt.
intros v Eq Dom Byte.
apply(YinM Reg t v);[|exact(YinK Reg t(YQ _ _ _ _ RunQ(path_mapped _ _ _ _ Mp Visit))Rt)].
split;[exact(f_equal snd Eq)|split;[congruence|split;[congruence|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]].
- intros v Eq Dom Byte;apply(YinM Reg p v);[|exact(YinK Reg p Mp Init)].
split;[exact(f_equal snd Eq)|split;[exact Dom|split;[exact Byte|intros a _;exact(f_equal(fun d=>fst d a)Eq)]]]. }
exact(YinL Reg Frame x(End x eq_refl(YbD _ _ _ _ At) (reached_byte_order _ _ _ _ At))).
Qed.
 
Theorem YlyS input ctxt s0 k cut(x en fin:T)r ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->setter_tables_from start(clock(x)) ->cut+1<=clock x ->2<=clock x ->YjXh start(clock x-1) ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yl en=Yl x ->YpN x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->cut<=clock fin ->Yj en ev 112=Word msg ->~YiC en msg ->Yfvy en.
Proof.
intros D start U P Setters Cut Two(Systems&Txs&Res&Au)Origin Visit Frame Root Fr Floor Gap Run Time Ptr Busy.
assert(E:exists low,clock x=low+1+1)by(exists(clock x-2);lia).
destruct E as(low&E).
assert(E1:clock x-1=low+1)by lia.
rewrite E1 in Systems,Txs,Res,Au;rewrite E in Setters.
assert(U0:YD QG.entry_call start(low+1))by(intros q a f args b ls sh C S A E0 B;exact(U q a f args b ls sh C S A E0 ltac:(lia))).
assert(P0:YC QG.entry_call start(low+1))by(intros tag a sp fp S B;exact(P tag a sp fp S ltac:(lia))).
assert(Index:Yht7 en msg).
{ refine(YjXg input ctxt s0 k low x en ev rec msg D U0 P0 Systems Txs Res Setters Au ltac:(lia)Origin Visit Frame Root Fr Floor Gap Ptr Busy). }
assert(Ev:YF en ev)by(change(YF(Yl en)ev);rewrite Frame;exact(proj1 Root)).
exact(YjXJ input ctxt s0 k cut en r fin ev msg D U P Visit Run Time Ev Fr Ptr(Yht8 input ctxt s0 k en msg D Visit Index)).
Qed.
Theorem YlyT input ctxt s0 k cut x en r fin ev rec(Reg:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->YbY start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->
(forall m,Yj en ev 112=panSem.Word m ->~YiC en m ->Yfvy en) ->
(forall s,Reg s ->exists hp,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall s t hp top,mapped s ->table_heap_frame s t hp top ->
(forall key,List.In key[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->Reg s ->Reg t) ->YTk Reg en cut(strlit "emit_transfer_log").
Proof.
intros D start U P Seeds Time At Evx Curx Site Frame Run NoErr TimeFin Raw Hp Heap.
destruct(Seeds cut(N.le_refl _))as(Setters&Auth&_).
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSs input ctxt s0 k x cut D U P(Yix _ _ Setters) (proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yh)by exact(YP _ _ C0 _ _ Site).
destruct(YiSu input ctxt s0 k x cut D U P(Yix _ _ Setters) (proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvZ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgX en ev(rec+n2w 16)%w).
{ apply(YtJ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0O start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
assert(Protect:forall cell,w2n(rec+n2w 16)%w<w2n cell ->YwM en cell).
{ intros cell Later.
destruct(classic(YiC en msg))as[Quiet|Busy].
{ destruct(Yays en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yht4 en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yd8(w2n w)(globals en) ->YwM en w).
{ exact(Raw msg eq_refl Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
}
intros site caller args body ls rt v y Hit Here Enter Visit Body Good Cut Init.
assert(F:YgX caller ev(rec+n2w 16)%w).
{ apply(YtJ en caller ev _ Fr FreshEn).
intros w Later.
refine(YW7 input ctxt s0 k en caller site w cut D Site _ _ Hit(ex_intro _ args Here)).
- rewrite Run;exact TimeFin.
- intros q u a bd ls0 rt0 rr t R0 Call Entry E0 Fl _;exact(Protect w Later q u a bd ls0 rt0 R0 Call Entry rr t E0 Fl). }
pose proof(YP _ _ Ce _ _ Hit)as C.
assert(A:YF caller ev).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)Hit));exact Even. }
destruct(YcD caller y(strlit "emit_transfer_log")args body ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:body=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body caller _ _ _ _ _ C Enter);reflexivity).
subst body.
assert(M:mapped start)by exact(conj C0(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Reach.
destruct(Hp _ Init)as(hp&PtrH&Al&Cap).
destruct(Yirt input ctxt s0 k _ y ev(rec+n2w 16)%w rv hp D M Reach Fr A
ltac:(lia)F PtrH Al Cap Body)as(top&Framed&Names).
exact(Heap _ _ hp top(path_mapped _ _ _ _ M Reach)Framed Names Init).
Qed.
 
Theorem YlyU input ctxt s0 k cut x en r fin ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->setter_tables_from start(cut+1) ->Yh3 start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->r<>Some panSem.Error ->cut<=clock fin ->Yj en ev 112=panSem.Word msg ->(~YiC en msg ->Yfvy en) ->forall a,w2n ev<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P Setters Auth Time At Evx Curx Site Frame Run NoErr TimeFin Ptr Above a High.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
assert(M:mapped start)by exact(conj C0(YR guestAst _ s0 D)).
destruct(YiSs input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(YiSu input ctxt s0 k x cut D U P Setters(proj1 Auth)Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvZ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgX en ev(rec+n2w 16)%w).
{ apply(YtJ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0O start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Slot:memaddrs en(ev+n2w 112)%w).
{ exact(QRQ.Yg1W en ev Men Fr 112 ltac:(lia)eq_refl). }
assert(Move:forall w,w2n rec+16<=w2n w ->YwM en w).
{ intros w Hw;destruct(classic(YiC en msg))as[Quiet|Busy].
- intros site caller args b ls rt Ac Call _;exfalso.
exact(Yht4 en caller site args ev msg(proj1 Men)Even Slot Ptr(proj2(Yays en fin ev msg r Even Ptr Run NoErr))Quiet Ac Call).
- refine(Above Busy w ltac:(lia)_).
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
assert(Emit:forall site y args,reached prologue en site y ->YN site(strlit "emit_transfer_log")args ->YgX y ev(rec+n2w 16)%w).
{ intros site y args Ay Call;apply(YtJ en y _ _ Fr FreshEn);intros w Later;rewrite Tag in Later.
refine(YW7 input ctxt s0 k en y site w cut D Site _ _ Ay(ex_intro _ args Call)).
- rewrite Run;exact TimeFin.
- intros p u args0 b ls rt r0 z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r0 z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter RunC FlowC;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t RunC FlowC).
- exact(YfTL input ctxt s0 k en site caller args b ls rt ev(rec+n2w 16)%w a D C0 Site Even Fr ltac:(lia)High
Emit Ac Call Enter o t RunC FlowC).
Qed.
End QdxC.
Module QdxD.
 
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdZZ QdZt QdZx Qel Qe4 Qim Qek Qch Qc8 Qcb QaV QGy QdxA QdxB Q6u Qb1L Q8h Qdg.
Theorem YlyV:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall en site,reached QG.entry_call start Yai en ->reached Yai en YcP site ->1<=clock site ->YlyN site).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ Yfy))).
intros input ctxt s0 k(D&Facts&Meter&_)start en site Top Path Time.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qav.Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &Late) &_).
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Top))Path eq_refl)as Way.
rewrite Yh9g in Way.
destruct(Y04 _ _ _ _ _ _ Way Yh9h)as(mid&Ev&R).
refine(YlyQ input ctxt s0 k 0 D U1 P1 Res site(Yn _ _ _ _ _ _ Top Path)_ en mid Top Ev _).
- lia.
- exact(Yh9f YOj Ym6 _ _ _ _ R Yh9i Yh9k).
Qed.
End QdxD.
Module QdxE.
Import QlM QdA Qfu QiY QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 QAc QBJ Qzp Qd9 Qbw QDG QB7 QbX Qbt QzF Qmt QcH QEt Qaa.
Import QaM Q2J Qzz QaCr QaCs QpN Quk Q50 Qhm Qe8.
Import Qvu Qbz QPV QEx Qch Qc8 QaI Qap Qcz Qab Qan Qao Qai QaQ Qaj Qav QjG Qiz QcoD Qo9 Qw3 Qdg Qdm Qaw QC0 Qkr Qeb QayM Qfw QFL QxN QbP QjF Qag QbF QiG QQw QaX QaN QQ QiV QdJ Qfn QmT Qbr QuT QJ Qc0 QN Qae Qbo Qbf QtD Qad QrL QA9 QYi Qb33 QQO QhQ Q7B QqS QT0 Qmi QaR QdB QcGF QcGN QcGH Qac Qdz QKZ QaD QcGB QcGE QcGA QcGO QZi Qb3o QTJ QbQT Qah QcGP QcGr QOm QZ QY QU Qtn QcGD.
Import panSem.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import QDp Qb3P Qaj QiI QM4 QUu QcGs QDD Qaz.
Import finite_map.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf Qm1 Qla Qas Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe QHr Quk Qw3 Qgo QbT QcoF QcoE QwJ QagX QCR QiL QRv QcoG QGy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
 
Definition range_creation_seat(start mid:S)msg:Prop:=exists(bo arr pl rows n bs ws tx log buf dir:word 64)(floor:N)(fence first:word 64)(base:word 64->N->Prop)(packet stop:word 64),
(Ybc start pl/\w2n YG<=w2n pl/\w2n pl<=w2n bs/\w2n pl<=w2n arr+128/\w2n pl<=floor) /\
(w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n log+YJ<=w2n arr+128/\w2n arr+128<=floor) /\
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) /\
w2n msg+176<=w2n packet/\
YCe mid bs tx log msg fence first(Yah base packet stop) /\
Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yah base packet stop)packet(w2n stop-w2n packet).
Lemma range_seat_data(start s t:S)msg:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->range_creation_seat start s msg ->range_creation_seat start t msg.
Proof.
intros M Data Dom Byte(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&Low&Bounds&Incl&Room&Seed&Reg).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Mf&Fh&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
destruct Seed as((Cold&Key) &Names&Env&Zero&Loc&Sender).
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,packet,stop.
split;[exact Low|split;[exact Bounds|split;[exact Incl|split;[exact Room|split]]]].
- split;[split;[exact(Yeor s t bs tx msg fence first _ h h(proj1 Reg)Cold Fr)|exact(YhpM s t bs tx msg fence first _ Data Dom Byte Key)]|].
split;[unfold Ybt in*;now rewrite Gl|].
split;[apply(YhpH s t msg fence Env);intros a _;now rewrite Mem|].
split;[unfold Yj in*;now rewrite Mem|].
split;[apply(YII s t msg);[unfold Yj;now rewrite Mem|exact Loc]|].
exact(Yg5S s t bs tx msg fence first h h Sender Fr ltac:(lia)).
- exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg(or_intror(conj eq_refl eq_refl))Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl)).
Qed.
 
Lemma range_below_output {F}(start en:state 64 F)p:code start=Yh ->Yfc Yh2 Y1N Yvc p=false ->reached QG.entry_call start p en ->Ygl start p en.
Proof.
intros C Bad At.
destruct block_output_dominates_messages as(Closed&Base&_&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Definition creation_child_mark:=Yn9(strlit "process_message").
Definition before_creation:=outside_names(map strlit["process_create_message";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example creation_output_cut:forallb(cut_entry Yh2 creation_child_mark before_creation)(functions guestAst)=true/\
Yfc Yh2 creation_child_mark before_creation QG.entry_call=true/\
Yfc Yh2 creation_child_mark before_creation creation_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma creation_below_output {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start creation_body en ->Ygl start creation_body en.
Proof.
intros C At.
destruct block_output_dominates_messages as(_&_&_&Only&_).
destruct creation_output_cut as(Closed&Base&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad At)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R Sub).
Qed.
Theorem range_deployed_seat input ctxt s0 k lower caller msg ls rt val mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->reached QG.entry_call start create_branch caller ->Ya caller(strlit "msg")msg ->QJ.entry_call caller(strlit "account_deployable")YDS deploy ls rt ->evaluate(deploy,set_locals ls(dec_clock caller))=(Some(panSem.Return val),mid) ->lower<=clock mid ->range_creation_seat start mid msg/\memory mid(msg+n2w 96)%w=memory caller(msg+n2w 96)%w.
Proof.
intros D start U P Sources Pack At Msg Enter Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1 M)as C;pose proof(Qav.Yae _ _ _ D)as B.
destruct(Yj0u start caller C At)as(w&Path&W&Pre&Branch&Slot).
assert(Mw:Ya w(strlit "msg")msg)by(unfold Ya in*;rewrite<-Slot;exact Msg).
pose proof(YP _ _ C _ _ W)as Cw.
pose proof(YaE _ _ _ _ Branch)as T1.
pose proof(evaluate_clock _ _ _ _ Run)as T2;cbn[set_locals dec_clock set_clock clock]in T2.
destruct(YbdX _ _ _ _ _ _ _ _ route_callers C W Mw)as(p&u&T3&Calls&Ru&Arg&Same).
destruct Calls as[<-|[<-|[]]].
{ exfalso;destruct(YIt start u msg lower M B Ru U P ltac:(lia)Arg)as(ptr&Low&Region&Field).
assert(Value:Yj w msg 24=Word ptr)by(unfold Yj;rewrite(f_equal fst Same:memory w=memory u);exact Field).
exact(Yj0t w caller msg ptr Cw Mw(Y0i u w msg(f_equal snd Same)Region)Value Low Path). }
destruct(Pack u Ru ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&prot&Cat&BsArr&LogArr&Nib&Sponge&PlBs).
destruct Cat as(tx&log&buf&dir&floor&fence&e&_&_&_&J&_&BufTx&ArrFloor&_&Catalog&_&Own&msg' &first&Arg' &Warm&_&Sender&Empty&Rec).
unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
destruct(Own msg first Warm)as(Tables&Cold&Storage).
assert(Region:YpF u msg).
{ apply(Ybdn start u msg M);[|exact Ru|exact Arg].
intros a R T;exact(Sources _ a(or_intror eq_refl)R ltac:(lia)). }
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(Y0i u w msg(f_equal snd Same)Region)as RegionW.
pose proof RegionW as(hp&fp&sp&Arena&Ordered&Room).
destruct(YK8 w caller YdG hp fp sp Cw Arena Ordered Pre)as(Ptrs&Order&Span&Older).
set(stop:=Yab hp(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
pose proof(f_equal fst Same:memory w=memory u)as Mem;pose proof(f_equal snd Same:globals w=globals u)as Gl.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals caller)key=FLOOKUP(globals u)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite<-Gl;exact(Yz9 key(Reflected key In)w caller YdG hp fp sp Cw Arena Ordered Pre). }
assert(Fr:table_heap_frame u caller hp stop).
{ constructor.
- pose proof(proj1 Arena)as H;unfold Yo in H|-*;now rewrite<-Gl.
- exact(proj1 Ptrs).
- exact Align.
- exact Bound.
- apply Keys;now left.
- apply Keys;right;now left.
- rewrite(YbD _ _ _ _ At),(YbD _ _ _ _ Ru);reflexivity.
- rewrite(reached_byte_order _ _ _ _ At),(reached_byte_order _ _ _ _ Ru);reflexivity.
- intros a H;rewrite<-Mem;exact(Older a H). }
assert(ZeroU:Yj u msg 24=Word(n2w 0)).
{ pose proof(Yj0v w caller msg Cw Mw RegionW Path)as Z;unfold Yj in*;now rewrite<-Mem. }
assert(Zero:Yj caller msg 24=Word(n2w 0)).
{ unfold Yj in*;rewrite(table_older_words _ _ _ _ Fr);[exact ZeroU|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
destruct Rec as(target&Target& (_&Range) &_).
set(base:=YLy(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)prot arr).
assert(Incl:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len)by(intros b len R;now left).
destruct(Y6P u caller hp stop bs pl rows n bo arr tx log buf ws dir floor fence first msg base
Mu Tables Catalog Fr Span Keys)as(Regs&Packet).
assert(Runtime:Yao caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YdY caller bs tx msg fence first(Yah base hp stop)_(fun b len R=>or_introl(Incl b len R))Regs). }
destruct(Y9b start w C W)as(d&Init&From).
pose proof(YP _ _ C _ _ Init)as Codeq.
assert(Jr:FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ(Yn _ _ _ _ _ _ From Branch))),
<-(proj2(Yal _ _ JK _ _ _ _ Codeq StableJ From)),Gl;exact J. }
destruct(YiTp input ctxt s0 k d _ caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init(Yn _ _ _ _ _ _ From Branch)Runtime Jr)as(_&_&_&BsLog&LogTx&Cap).
pose proof(LogArr log J)as LogEnd.
assert(Facts:w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first).
{ pose proof Tables as(h&os&fs&ws0&_&_&_&A0&A1&A2&A3&_);auto. }
assert(Off:w2n(msg+n2w 96)%w=w2n msg+96)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
set(x:=set_locals ls(dec_clock caller))in*.
assert(Ax:reached QG.entry_call start deploy x).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
assert(Below:Ygl start deploy x).
{ destruct(range_below_output start w Ybf C(proj1(proj2(proj2 block_output_dominates_messages)))W)as(out&Ro&Sub).
exists out;split;[exact Ro|refine(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Branch _))].
eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]. }
pose proof(YhpL u caller(locals u)target bs tx msg fence first hp stop base(YP _ _ C _ _ At)
(Incl bs 80 ltac:(left;left;left;auto))Cold Tables Target Range ltac:(destruct Fr;constructor;assumption)Room ltac:(lia)Msg Zero ls rt Enter)as Operand.
pose proof(Yeoq u caller(locals u)tx msg bs fence first hp stop base Storage Cold Tables(Incl(n2w 88) (w2n bs+80-88)ltac:(left;left;right;right;right;right;right;auto))ltac:(destruct Fr;constructor;assumption)Room)as ColdC.
pose proof(YhpP u caller(locals u)target msg fence hp stop Target Range Empty ltac:(destruct Fr;constructor;assumption)Room Zero)as EnvC.
pose proof(YhpQ u caller(locals u)target msg hp stop Target Range ltac:(destruct Fr;constructor;assumption)Room Zero)as PlaceC.
pose proof(Yg5S u caller bs tx msg fence first hp stop Sender Fr Room)as SenderC.
destruct(Yj0z input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base(fun a=>a=(msg+n2w 96)%w)x mid val hp stop
D U P Nib Sponge PlBs ltac:(lia)ltac:(lia)ltac:(intros a ->;lia)Incl
ltac:(intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia])
(conj Operand(conj ColdC(conj(conj Jr Cap)(conj EnvC(conj Zero(conj PlaceC(YhpC caller x bs tx msg fence first eq_refl SenderC)))))))Below Ax Run Time Room ltac:(intros a ->;lia)
(Ygb caller x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Regs Packet)))as(Seat&Reg&Keep).
split;[|exact(Keep _ eq_refl)].
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,base,hp,stop.
split;[repeat split;try assumption;lia|split;[repeat split;try assumption;lia|exact(conj Incl(conj Room(conj Seat Reg)))]].
Qed.
 
Lemma range_creation_call_origin {F}(start v:state 64 F)msg:mapped start ->reached QG.entry_call start creation_call v ->Ya v(strlit "msg")msg ->exists b ls rt val mid,reached QG.entry_call start create_branch b/\Ya b(strlit "msg")msg/\
QJ.entry_call b(strlit "account_deployable")YDS deploy ls rt/\
evaluate(deploy,set_locals ls(dec_clock b))=(Some(panSem.Return val),mid) /\clock mid=clock v/\Yy v=Yy mid.
Proof.
intros Map Site Msg;destruct(YeG _ _ _ _ _ _ create_route_checked(proj1 Map)Site)as(en&At&Steps).
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call v)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&y& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst v.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
pose proof(path_mapped _ _ _ _ Map Inside)as M.
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
pose proof(Qci.entry_body b _ _ _ _ _(proj1 M)Enter)as Body;change(pc=deploy)in Body;subst pc.
exists b,ls,rt,val,mid;repeat split;assumption.
Qed.
Definition range_deploy_returns(start:S)lower:=forall s m p ls rt val mid,reached QG.entry_call start create_branch s ->Ya s(strlit "msg")m ->QJ.entry_call s(strlit "account_deployable")YDS p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->lower<=clock mid ->memory mid(m+n2w 96)%w=memory s(m+n2w 96)%w.
Definition range_prefix_returns(start:S)lower:=forall en m s,reached QG.entry_call start creation_body en ->Ya en(strlit "msg")m ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body en ->lower<=clock s ->memory s(m+n2w 96)%w=memory en(m+n2w 96)%w.
Theorem range_deploy_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_deploy_returns start lower.
Proof.
intros D start U P Sources Pack s m p ls rt val mid At Msg Enter Run Time.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Qci.entry_body s _ _ _ _ _(YP _ _ C _ _ At)Enter)as Body;change(p=deploy)in Body;subst p.
exact(proj2(range_deployed_seat input ctxt s0 k lower s m ls rt val mid D U P Sources Pack At Msg Enter Run Time)).
Qed.
Theorem range_prefix_returns_sound input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y9O start lower ->range_payload_catalogs start lower ->range_prefix_returns start lower.
Proof.
intros D start U P Sources Pack en m s At Msg Path Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as T1.
destruct(YbdX _ _ _ _ _ _ _ _ creation_callers(proj1 M)At Msg)as(q&v&T2& [<-|[]] &V&Vm&State).
destruct(range_creation_call_origin start v m M V Vm)as(b&ls&rt&val&mid&Vb&Mb&Enter&Run&T3&Data).
destruct(range_deployed_seat input ctxt s0 k lower b m ls rt val mid D U P Sources Pack Vb Mb Enter Run ltac:(lia))as(Seat&_).
assert(Rm:memaddrs mid=memaddrs start/\be mid=be start).
{ assert(Rx:reached QG.entry_call start deploy(set_locals ls(dec_clock b)))by(eapply reached_child;[exact Vb|eapply bound_run;exact Enter]).
split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(YbD _ _ _ _ Rx)|rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))));exact(reached_byte_order _ _ _ _ Rx)]. }
assert(Mm:mapped mid).
{ split;[rewrite(evaluate_code_invariant _ _ _ _ Run);exact(YP _ _(proj1 M)_ _ Vb)|rewrite(proj1 Rm);exact(proj2 M)]. }
apply(range_seat_data start mid en m Mm(eq_trans State Data)
(eq_trans(YbD _ _ _ _ At)(eq_sym(proj1 Rm)))(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(proj2 Rm))))in Seat.
destruct Seat as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&base&packet&stop&
(Nib&Sponge&PlBs&PlArr&PlFloor) & (L1&L2&L3&L4) &Incl&Room&Seed&Reg).
pose proof(proj1 Reg)as(h&os&fs&ws0&_&_&_&BsTx&TxFence&FenceMsg&MsgFirst&_).
assert(Off:w2n(m+n2w 96)%w=w2n m+96)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
refine(Yj11 input ctxt s0 k lower bo arr pl rows n bs ws m tx log buf dir floor fence first base(fun a=>a=(m+n2w 96)%w)en s packet stop
D U P Nib Sponge PlBs PlArr PlFloor _ Incl _ L1 L2 L3 L4 _ Seed Msg(creation_below_output start en(proj1 M)At)At Path Time Room _ Reg _ eq_refl).
- intros a ->;lia.
- intros a ->;exists fence,(w2n first-w2n fence);split;[apply Incl;right;auto|unfold YB;lia].
- intros a ->;lia.
- intros a ->;lia.
Qed.
End QdxE.
Module QdxF.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX.
Local Opaque evaluate Yh guestAst.
Import QWu QdZY QdxE.
Section Amount.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start sys:S) (lower:N) (Map:mapped start) (Top:reached QG.entry_call start Yai sys).
Hypothesis Sources:Y9O start lower.
Hypothesis Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected.
Hypothesis Deploy:range_deploy_returns start lower.
Hypothesis Child:range_prefix_returns start lower.
Lemma sys_mapped:mapped sys.
Proof. exact(path_mapped _ _ _ _ Map Top). Qed.
Lemma route_region s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->YXr s ptr.
Proof. intros T R N;exact(proj1(Yj0k start s ptr lower Map Sources(fun z=>Warm z ptr)T(YOk _ _ Top _ _ R)N)). Qed.
Context(wrapper:S) (base:word 64) (Rwrap:reached Yai sys Yho wrapper)
(NameWrap:Ya wrapper(strlit "msg")base).
Definition low(s:S)msg:=msg=base/\Yj s msg 96=Yj wrapper base 96.
Lemma route_low s ptr:lower<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")ptr ->low s ptr.
Proof.
intros Cut R Msg;pose proof(YlJM _ _ _(proj1 sys_mapped)Rwrap R)as<-.
unfold Ya in Msg;rewrite NameWrap in Msg;injection Msg as<-;split;reflexivity.
Qed.
Lemma low_after_output(last:S)msg:(forall s,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")msg ->YXr s msg/\low s msg) ->reached Yai sys(Yrb(strlit "process_message"))last ->Ya last(strlit "msg")msg ->low last msg.
Proof.
intros Source At Msg;pose proof sys_mapped as M;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ ordinary_route_checked At eq_refl)as(entry&R&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_no])Yho entry(Yrb(strlit "process_message"))last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YVo entry u p C Prefix)as(Slot& ->);apply YbS9 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:YpF entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v entry u _ msg C Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold low,Yj in*;now rewrite Keep.
Qed.
Lemma deploy_origin_tx(last:S)msg:lower<=clock last ->
(forall s m,clock last<=clock s ->reached Yai sys Yho s ->Ya s(strlit "msg")m ->YXr s m) ->reached Yai sys creation_call last ->Ya last(strlit "msg")msg ->exists en,clock last<=clock en/\reached Yai sys Yho en/\Ya en(strlit "msg")msg/\Yj last msg 96=Yj en msg 96.
Proof.
intros Time Source Site Msg;pose proof Deploy as W;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ create_route_checked Site eq_refl)as(en&At0&Steps);pose proof(YOk _ _ Top _ _ At0)as At.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en creation_call last)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo en u p(YP _ _(proj1 Map)_ _ At)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by(exact(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Prefix))).
rewrite(proj2 Yq1)in Suffix;destruct Suffix as(sel&v& [= <-] &SeqE&branch&b& [= <-] &IfE&cont&c& [= <-] &Bind&f&z& [= <-] &Guard&_&T);subst last.
assert(Inside:reached QG.entry_call start create_branch b).
{ rewrite(proj2 Yq1)in Ru;eapply reached_child;[eapply reached_child;[exact Ru|exact SeqE]|exact IfE]. }
inversion SeqE;subst;inversion IfE;subst.
assert(M:mapped b)by(split;[exact(YP _ _(proj1 Map)_ _ Inside)|rewrite(YbD _ _ _ _ Inside);exact(proj2 Map)]).
change(child_run create_branch b YJw c)in Bind.
change(child_run YJw c creation_call z)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ b c YbVw(proj1 M)Bind)as(pc&ls&rt&val&mid&Enter&Run& ->).
unfold YJw in Guard;inversion Guard;subst. lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
unfold Ya in Msg;cbn[set_var set_locals locals]in Msg;rewrite FLOOKUP_UPDATE in Msg.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source en msg Earlier At0 Me)as(hp&fp&sp&Ptr&Ord&End&_).
assert(Reg:YpF en msg)by(exists hp,fp,sp;auto).
pose proof(Yd7v en b _ msg(YP _ _(proj1 Map)_ _ At)Reg Prefix(msg+n2w 96)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Out.
pose proof(W b msg pc ls rt val mid Inside Msg Enter Run Time)as Keep.
exists en;split;[exact Earlier|split;[exact At0|split;[exact Me|]]].
unfold Yj;cbn[set_var set_locals memory];now rewrite Keep.
Qed.
Lemma creation_origin_tx(s:S)msg:lower<=clock s ->reached Yai sys Ye5 s ->Ya s(strlit "msg")msg ->exists en,clock s<=clock en/\reached Yai sys creation_body en/\Ya en(strlit "msg")msg/\Yj s msg 96=Yj en msg 96.
Proof.
intros Time At Ptr;pose proof Child as Layout;destruct(Ykyy start sys(proj1 Map)Top _ _ _ _ _ child_route_checked At eq_refl)as(en&R0&Steps);pose proof(YOk _ _ Top _ _ R0)as R.
pose proof(YMJ _ _ _ _ _ Steps)as Earlier.
assert(M:mapped en)by(split;[exact(YP _ _(proj1 Map)_ _ R)|rewrite(YbD _ _ _ _ R);exact(proj2 Map)]).
destruct child_prefix_plan as(Sp&Slots&Arenas&Checked&_).
pose proof(Ymc _ _ _ _(strlit "msg")en s child_route_checked Slots(proj1 M)Steps)as Same.
assert(Me:Ya en(strlit "msg")msg)by(unfold Ya;rewrite<-Same;exact Ptr).
pose proof(YtK _ _ _ _ _ en s child_route_checked Sp(proj1 M)Steps)as Path.
pose proof(Layout en msg s R Me(Yj17 _ _ _ Path)Time)as Keeps.
exists en;split;[exact Earlier|split;[exact R0|split;[exact Me|]]].
unfold Yj;now rewrite Keeps.
Qed.
Theorem process_exact s msg:lower<=clock s ->reached Yai sys Ycj s ->Ya s(strlit "msg")msg ->low s msg.
Proof.
intros Cut At Msg.
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ process_callers At Msg eq_refl)as(p&u&Time&Calls&R&Arg&Same).
assert(From:low u msg).
{ destruct Calls as[<-|[<-|[]]].
- destruct(creation_origin_tx u msg ltac:(lia)R Arg)as(en&Earlier&Re&Name&Cell).
destruct(Ykyz start sys(proj1 Map)Top _ _ _ _ _ _ _ creation_callers Re Name eq_refl)as(q&v&Prev& [<-|[]] &V&Vm&State).
destruct(deploy_origin_tx v msg ltac:(lia) (fun x ptr Before X W=>route_region x ptr ltac:(lia)X W)V Vm)as(x&Tx&X&W&Bound).
pose proof(route_low x msg ltac:(lia)X W)as Amount.
assert(Cell2:Yj en msg 96=Yj v msg 96)by(unfold Yj;now rewrite(f_equal fst State:memory en=memory v)).
unfold low in*;now rewrite Cell,Cell2,Bound.
- exact(low_after_output u msg(fun x T X W=>conj(route_region x msg ltac:(lia)X W)(route_low x msg ltac:(lia)X W))R Arg). }
unfold low,Yj in*;now rewrite(f_equal fst Same:memory s=memory u).
Qed.
End Amount.
End QdxF.
Module QdxG.
 
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import extra.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QjR Qaz.
Import Qc2.
Import QbB QLW QiH QpV Qp3 QGu QxH Qym QA4 QaV QBY Qvb Qai QN QT QJ Qag QU QG QQ Qaa Qbw Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x QZ6 Qb0Z QcSo QbP Qmm QwC QcTC Qc0 QA9 QYi Q6H Qaz2 QxN QcTD Qcu QcQL QcQJ QacU QcTE Qfn Qdm QaX Qa4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QaM QB1 QaA QaK Qai.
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
Import QG QbC QQ Qah Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmi Qe9 Qe2 Qky Qa6 Qg2 Qb4 Qeg.
Import extra.
Import option.
Import QcQ QaL QgE QaG.
Import asm.
Import list.
Import alist.
Import Qxy Qlx Q5C Q6c Q8M QgP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb4 QaK QG Qah.
Import asm.
Import QgE Qak QU QgP.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QjG Qeg Qxy Qch QgP Qb0Q Qak QaL QaG Qg2 Q8M QaK.
Import Qc5 QbC.
Import QaT Qao QbB.
Import Qb4 Qcl Qfn.
Import QdL.
Import Qky QgE.
Import QCb Qby Q52.
Import QlW Q85 Q5C QZ Qbo QaA Qaz QaV QN QT QJ Qaf Qag Qbr QU QG Qah QQ Qaa Qbz QaX Qa4 Qae Qad Qab Qaj Qbd QaQ QdQ Qav QY Qan Qc9 QaM Qau Qb2 Qdw Qdp Qac Qa9 Qas Qb7 QaW Qcm Qbs Qb1 QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Qdm Qmi QJ6 Q70 Qo9 Q6W Qe9 Qe2 Qa2 Qar QiV QCB Qfe QmT QuT QrL Qb5 QaNb Qb0R Qsh QZG Qb0W.
Import ffi.
Import QBY.
Import QaV Qbr.
Import Qaa Qbz QaX Qae Qad Qaj Qbd QaQ QdQ Qav QY.
Import Qau Qb2 Qac Qaz Qa9 Qas Qb7 QaW Qcm QjR QGa.
Import Qc2 QIZ Qib Qbs Qb1 QKB QNN.
Import Qag Qa7 QQ Qab Qan Qc9 Qdw Qdp Qex QiH Qca Qar Qb0Y Qb0X.
Import Qax Qao Qcl Qb4 QaK QdM Qam QcP QgE Qak QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QN QT QJ Qaf QU Qvt QaO QdA QbL Qld QG Qll Qcs Qbt Qb0b Qb0c QcC7 Qw3 QaM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaK QG Qah.
Import asm.
Import QU Qfe Qc5 QbC Qaf.
Import Parameters.
Import QaT QaX Qa4 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbB Qdm Qe9 Qb4.
Import extra.
Import option.
Import list.
Import Qcl Qfn.
Import QdL Qai QY Qmi Qe2 Qky QgE.
Import QCb Qby Q52.
Import QlW Qdm Qb0R Q85 Q5C Qaa.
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
Import QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QQ Qav Qaj Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar Qa6 QaD Qa4 Qaz QeE QN QT Qca QgF Qib Qae Qb0b Qdm QaX QQs Qic QJ Qaf QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QJm QaCt Qxe Qdg Qdm Qdj QbC QcUf Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI QHp QxE Qd4q Qmh QcUe Qco7 QaX QYY QcTE Qb0b QWu QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QcUj QcoI QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu QdZZ QdZt QdZx Qel Qe4 Qim Qek Qch Qc8 Qcb QaV QGy.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm QaCt Qxe QB7 QEt Qbz Qw3 Qdm Qdj QbC QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QcUj QcoI QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu QdZZ QdZt QdZx Qel Qe4 Qim Qek Qch Qc8 Qcb QaV QGy QdxA QdxB Q6u Qb1L Q8h Qdg QduZ QdxD QdxF QdxE QdZY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
 
 
Theorem YlyW(start sys proc:T):mapped start ->reached QG.entry_call start Yai sys ->reached Yai sys Ycj proc ->exists e m sc,reached Yai sys Yho e/\Ya e(strlit "msg")m/\
reached Yai sys YcP sc/\Ya sc(strlit "m")m/\memory e=memory sc/\clock proc<clock sc.
Proof.
intros M Top At.
pose proof(YP _ _(proj1 M)_ _ Top)as Cs.
assert(Up:exists e,reached Yai sys Yho e/\clock proc<=clock e).
{ destruct(Yluh _ _ _ _ _ sys proc process_callers Cs At eq_refl(Ykyw start sys(proj1 M)Top _))as(c&u&m&ls&In0&Rc&Mc&Me&Enter&Ee&CE).
pose proof(YaE _ _ _ _ CE)as T1.
destruct In0 as[<-|[<-|[]]].
- destruct(Ykyy start sys(proj1 M)Top _ _ _ _ _ child_route_checked Rc eq_refl)as(en&R0&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as T2.
destruct(Yluh _ _ _ _ _ sys en creation_callers Cs R0 eq_refl(Ykyw start sys(proj1 M)Top _))as(q&v&m1&ls1&In1&R1&_&_&_&_&CE1).
pose proof(YaE _ _ _ _ CE1)as T3.
destruct In1 as[<-|[]].
destruct(Ykyy start sys(proj1 M)Top _ _ _ _ _ create_route_checked R1 eq_refl)as(e&R2&Steps2).
pose proof(YMJ _ _ _ _ _ Steps2)as T4.
exists e;split;[exact R2|lia].
- destruct(Ykyy start sys(proj1 M)Top _ _ _ _ _ ordinary_route_checked Rc eq_refl)as(e&R0&Steps).
pose proof(YMJ _ _ _ _ _ Steps)as T2.
exists e;split;[exact R0|lia]. }
destruct Up as(e&Re&T1).
destruct(Yluh _ _ _ _ _ sys e route_callers Cs Re eq_refl(Ykyw start sys(proj1 M)Top _))as(c&sc&m&els&In2&Rc&Mc&Me&Enter&Ee&CE).
destruct In2 as[<-|[<-|[]]];[exfalso;exact(Ykz3 start sys(proj1 M)Top sc Rc)|].
exists e,m,sc.
split;[exact Re|split;[exact Me|split;[exact Rc|split;[exact Mc|split;[subst e;reflexivity|]]]]].
destruct Enter as(vs&_&_&Tick).
subst e;change(clock proc<=clock sc-1)in T1;lia.
Qed.
Theorem YlyX:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall sys proc msg,reached QG.entry_call start Yai sys ->reached Yai sys Ycj proc ->Ya proc(strlit "msg")msg ->1<=clock proc ->exists n,Yj proc msg 96=panSem.Word n/\w2n n<=262144).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ Yfy YlyV)))).
intros input ctxt s0 k(D&Facts& (Meter&_) &Lengths)start sys proc msg Top R N Cut.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qav.Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
set(lower:=0+1).
pose proof(range_payload_package input ctxt s0 k 0 D U1 P1 Res)as Pack.
pose proof(YL3 start lower M(Yae _ _ _ D)U1 P1)as Sources.
assert(Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected).
{ intros u ptr Visit L _;destruct(Pack u Visit ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
destruct(YlyW start sys proc M Top R)as(e&m&sc&Re&Me&Rsc&Mc&Mem&Tsc).
destruct(QdxF.process_exact start sys lower M Top Sources Warm(QdxE.range_deploy_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)
(QdxE.range_prefix_returns_sound input ctxt s0 k lower D U1 P1 Sources Pack)e m Re Me proc msg Cut R N)as(-> &Cell).
destruct(Lengths sys sc Top Rsc ltac:(lia))as(m1&Mc1&n&Cn&Short).
unfold Ya in Mc,Mc1;rewrite Mc in Mc1;injection Mc1 as<-.
exists n;split;[|exact Short].
rewrite Cell;unfold Yj in*;now rewrite Mem.
Qed.
End QdxG.
Module QdxH.
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm Quk QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUe QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QUr QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 Qmh QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI.
Open Scope N_scope.
Import ListNotations.
Import QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem prepared_meter_tx input ctxt s0 k(sys s:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yai sys ->
(forall proc msg,lower<=clock proc ->reached Yai sys Ycj proc ->Ya proc(strlit "msg")msg ->YbQU proc msg/\Ybj proc msg 40<=budget) ->lower<=clock s ->reached Yai sys prepared s ->YiSe budget start s.
Proof.
intros D start Top Fund Time Site0;pose proof(YOk start sys Top _ _ Site0)as Site;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(Ykz4 start sys C Top s Site0)as(x&u&en&z&ret&T&Open&Enter0&Body&Kind& (msg&Msg&Arg) &Same&Back&At0&Prep);pose proof(YOk start sys Top _ _ At0)as At;pose proof(YOk start sys Top _ _ Enter0)as Enter.
destruct(Ykz5 start sys C Top x msg Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as(Operand&Amount).
{ pose proof(eq_trans Same Frame)as From.
destruct(YbQV proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybj en msg 40).
assert(Bound:gas<=budget).
{ unfold gas,Ybj,Yj;rewrite Memory;exact Amount. }
pose proof(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Yez input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Yez input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSa en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSb v child rec gas).
{ intros v Eq;apply(YiSc v child rec gas(YyX z v _ _ _ Eq Credit)).
unfold spendable,Ybj,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaL YI preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YBp u s work(YP _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
Qed.
Theorem startup_grant_tx input ctxt s0 k(sys:S)lower budget:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YZp start lower ->Yif start lower ->reached QG.entry_call start Yai sys ->budget<=16777216 ->
(forall proc msg,lower<=clock proc ->reached Yai sys Ycj proc ->Ya proc(strlit "msg")msg ->Ybj proc msg 40<=budget) ->forall h,lower<=clock h+1 ->reached Yai sys driver h ->exists ev rec gas,gas<=budget/\ Qq5.root_credit h ev rec gas.
Proof.
intros D start U P Pack Setters Auth Sites Top MaxBudget Grant h Time Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YL3 start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWk input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YjWh input ctxt s0 k lower D U P Setters Auth Sites)as Writers.
destruct(Ykys sys h(Ykyu start sys(proj1 M)Top)Site)as(x&y&Earlier&Later&At0&Call&End);pose proof(YOk start sys Top _ _ At0)as At.
destruct(Ykyt sys x(Ykyu start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiSe budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N;split.
- exact(proj1(Yj1C start proc msg lower M Sources Warm Deploy Child Cut(YOk start sys Top _ _ R)N)).
- exact(Grant proc msg Cut R N). }
destruct(YjWl input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOH z x ev rec w gas(YyX post z _ _ _ Same Fund)Geo Snap Store)as Launch.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Yez input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yi guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|lia]]. }
assert(Act:reached QG.entry_call start(Yi guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb4.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
assert(Final:Qq5.root_credit last ev rec gas).
{ apply(Yj0m entry last ev rec ret gas Mx Empty Geo);[|exact Body].
intros e t r Inside Frame Exit Run;destruct(classic(YjR x ev))as[Quiet|Busy].
- apply(YyX x t _ _ _);[|exact Launch].
exact(YdAF x e t ev r Mx(proj1(proj1 Launch))Quiet Frame ltac:(intros ->;exact Exit)Run).
- destruct(classic(Yj0o e ev r))as[Q|Other].
+assert(Me:mapped e)by(change(mapped(Yl e));rewrite Frame;exact Mx).
assert(Ce:Qq5.root_credit e ev rec gas)by(exact(YyX x e _ _ _(f_equal(@Yy _)Frame)Launch)).
exact(YyX e t _ _ _(Yj0p e t ev r Me(proj1(proj1 Ce))Exit Run Q)Ce).
+pose proof(YBh _ _ _ _ Inside)as Clock;rewrite Body,Run in Clock;cbn in Clock.
change(clock h+1<=clock last)in Later.
exact(Writers x e t r ev rec gas At ltac:(lia) (Yn _ _ _ _ _ _ Act Inside)Frame Geo Launch ltac:(lia)Busy Exit Run ltac:(lia)Other). }
exists ev,rec,gas;exact(conj Cap(YyX last h _ _ _ End Final)).
Qed.
End QdxH.
Module QdxI.
 
Import QcUl QcUR Qd4r QZ Q50.
Import QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH Qaa.
Import QaM Qw3 Q2J Qzz QaCr QaCs QpN Quk Qfw QUr Qbz QEt Qab.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak Qbb QQ QoV Qbr QbB QmT Qdr QiY QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN Qbf QDG QB7 Q50 QrL QZ QcUe Quk Qw3 Qco7 Qai.
Import Qa4 QcUg QHr.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qjj Qjd Qia Qi0 QnJ QAP QXs QaJU QmX Q2y.
Import QaMv QT QN QaMx QQ Q0v Qm6 QmW Qaj Qav Qc8 Qch Qcw Qau Qba QaM2 QqT QrF QaKm QF2 QGt QaKc Q0q.
Import QVP Qakj Qh4 Qjc QqB Qyu Qai Qna Qaa QJ QaK QbG QgS QbV Qeh Qa8.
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
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qih QWG Qa9S QaG Qa9c Qa9d QbB Qd5.
Import list.
Import Parameters.
Import QiW QoV QV1 Qau QdA QG QbG Qe9 Qap QaK Qat QaE QlW.
Import QgP QgE QcP QaL QaG QaZ Qbe QdN Qbu QaU Qbn Qao Qw2 Qa9d Q89 QgI Qcc QbX Qbt Qaa QJm QaCt Qxe QB7 Qdg QEt Qbz Qw3 Qdm Qdj QbC QcUf Qab Qq5 QjM Qjc Qake Qa8 Qf9 QoL QvS QcUg Qeg Qgx Qbr Qyu QPW QacM Qc8 Qch Qai QcUh Qav Qa4 QU Qco8 QgS QHr QVP Qco9 QiT QcoB QcoC QmZ Qej Qer QdF Qh6 QcoH QGy QcUj QcoI QHp QxE Qd4q QcUl Qmh QcUe Quk QUr Qco7 Qfn QaX QWu QdxH.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem launch_credit input ctxt s0 k(sys x:T)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->range_payload_catalogs start lower ->setter_tables_from start(lower+1) ->YZp start lower ->reached QG.entry_call start Yai sys ->reached Yai sys Yce x ->lower<=clock x ->exists ev rec gas,gas<=30000000/\Qq5.root_credit x ev rec gas.
Proof.
intros D start U P Pack Setters Auth Top At0 Time.
set(budget:=30000000).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YL3 start lower M(Yae _ _ _ D)U P)as Sources.
pose proof(range_deploy_returns_sound input ctxt s0 k lower D U P Sources Pack)as Deploy.
pose proof(range_prefix_returns_sound input ctxt s0 k lower D U P Sources Pack)as Child.
assert(Warm:forall u ptr,reached QG.entry_call start YcP u ->lower<clock u ->Ya u(strlit "m")ptr ->exists bo arr pl rows n bs c protected,YNj start u bo arr pl rows n bs c protected).
{ intros u ptr R L _;destruct(Pack u R ltac:(lia))as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat. }
pose proof(YjWk input ctxt s0 k lower budget D U P Setters Auth)as Depth.
pose proof(YOk start sys Top _ _ At0)as At.
destruct(Ykyt sys x(Ykyu start sys(proj1 M)Top)At0)as(post&z&Before&Rp&Store&Same&w&Snap).
assert(Meter:YiSe budget start post).
{ refine(prepared_meter_tx input ctxt s0 k sys post lower budget D Top _ ltac:(lia)Rp).
intros proc msg Cut R N.
destruct(Yj1C start proc msg lower M Sources Warm Deploy Child Cut(YOk start sys Top _ _ R)N)as(Op& [Small|Sys]);split;try exact Op.
- unfold budget;lia.
- unfold Ybj;rewrite Sys;unfold budget;change(30000000<=30000000);lia. }
destruct(YjWl input ctxt s0 k lower post budget D U P ltac:(lia)ltac:(lia)Depth Meter)as(ev&rec&gas&Geo&Cap&Fund).
pose proof(YbOH z x ev rec w gas(YyX post z _ _ _ Same Fund)Geo Snap Store)as Launch.
exists ev,rec,gas;exact(conj Cap Launch).
Qed.
End QdxI.
Module QdxJ.
 
Import Qb2y Qck5 Qck7 QHN QM5 Q0z QcSP Qbq QaH Qtn QaR QMn.
Import HostMemory.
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
Import QaA Qgf Qb8R QbP Qar QY QT QU Qdz QbF QZ QaD QQ Qab QdB QJ Qac Qb9 Qwh Qb8g QcN Qb3q QiL Qb8S Qi5 Qaq QaQ Qae QaW Qcu.
Import alignment.
Import QcjU Qac.
Import lemmas.
Import QAX QSy QHN QM5 QtH QkZ QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqG QY QT Qag QbY Qky QU Qn3 QyM QcR QbF Qcc QZ Qap Qbg QiG QaF QfG QaU QQ QaK Qdj Qe2 Qwu Qb3C QzP Qab Qbl Qjz QBZ Qeg Qao QJ QaV Qbu Qah Qn1 QeJ Qic Qe9 Qaa QaR QN QG QdL Qae Qbf QEF QcCG Qchx Qci3 QCK Qod QuN Qse Qad.
Import HostMemory.
Import QcTn Qcia Qayc Qd6 Qaq QaW Qb9.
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
Import Qb1 QY QNT QNb QZ QaD QtH QkZ QMn QQe QN Qaq Qas QaQ Qae QaW Qcu QHN Qbo QaR Qwh QRh Qb0B Qb8H Qa9 QaH Qbq QM5 Q0z Qtn.
Import HostMemory.
Import Qbh QT.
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
Import Qb1 QY QNT QNb QZ QaD QtH QkZ QMn QQe QN Qaq Qas QaQ Qae QaW Qcu QHN Qbo QaR Qwh QRh Qb0B Qb8H Qa9 QaH Qbq QM5 Q0z Qtn.
Import HostMemory.
Import Qci4 QcjX QnQ QbN9 QQ Qaf Qaa QU QaP QbQ Qb8g QcjY Qb8e Qb3 Qoy Qb8E Qd6 QcTn Qayc Qa3 QSn Qbd QM5 Q0z QSy QZR QcjZ Qck7 Qck8 Qcjk QckN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition message_offsets:=[96].
 
Class MessageWords:Type:=kept_words:N ->word_lab 64 ->Prop.
Section Words.
Context {YiI:MessageWords}.
Definition words_kept(msg:word 64)(s:S):=forall i,List.In i message_offsets ->kept_words i(Yj s msg i).
Definition untouched_message(msg:word 64)(s:S)tx fence:=Ypb s tx fence/\words_kept msg s.
Lemma message_words_keep(s t:S)msg:
(forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i) ->words_kept msg s ->words_kept msg t.
Proof. intros K W i I;rewrite(K i I);exact(W i I). Qed.
Lemma message_offset_bound i:List.In i message_offsets ->24<=i/\i+8<=176.
Proof. unfold message_offsets;cbn;intros[<-|[]];lia. Qed.
Lemma message_words_low(s t:S)bs tx msg fence first owns hp:Y7 s bs tx msg fence first owns ->Yo s hp ->
(forall a,w2n a+8<=w2n hp ->w2n msg<=w2n a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H K i I;pose proof(message_offset_bound i I).
pose proof(YlQ s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma message_words_region(s t:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->
(forall a,YB fence(w2n first-w2n fence)a ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&Fm&Mf&Fh&_)K i I;pose proof(message_offset_bound i I).
unfold Yj;apply K;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma same_journal bs msg tx log fence first(owns:word 64->N->Prop) (Bound:w2n log+YJ<=w2n tx) (s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yei tx log s ->(untouched_message msg)s tx fence ->Yei tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee(St&Words).
destruct(Qcjk.same_journal bs msg tx log fence first owns Bound s t Gr Region Eq Dom Byte Fee St)as(F&U).
split;[exact F|split;[exact U|]].
apply(message_words_keep s t msg);[|exact Words].
intros;unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yo e hp ->Yo site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
(forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i) ->Yei tx log e ->(untouched_message msg)e tx fence ->Yei tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L W Fee(St&Words).
destruct(QSy.fee_links_outside_message e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yo e hp ->Yo site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->Yei tx log e ->(untouched_message msg)e tx fence ->Yei tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E G H I J K L M N O P Q Fee(St&Words).
destruct(QZR.fee_links_scratch e site bs tx log msg fence first hp top owns key low A B C D E G H I J K L M N O P Q Fee St)as(Fe&U).
refine(conj Fe(conj U(message_words_keep e site msg(message_words_low e site bs tx msg fence first owns hp G H _)Words))).
pose proof G as(_&_&_&_&_&_&_&BT&TF&FM&_).
intros a Fit High;apply O;lia.
Qed.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(Yz7 in_block) ->
(match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yj s(YKk in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yit7 s in_block row dst key owns ->owns tx 72 ->owns log YJ ->Yei tx log s ->(untouched_message msg)s tx fence ->Yei tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A B C D E F G H I J K L M N Fee(St&Words).
destruct(QcjZ.mark_fee_links s t bs tx msg fence first owns log in_block row dst key value ret A B C D E F G H I J K L M N Fee St)as(Fe&U).
pose proof(proj1(Yirm s t bs tx msg fence first owns in_block row dst key value ret A B D E F G H I))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a K))Words))).
Qed.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YJ ->List.In row tx_rows ->record_offset row<>32 ->Yj s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yb6(record_key_size row)owns key ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yei tx log s ->(untouched_message msg)s tx fence ->Yei tx log t/\(untouched_message msg)t tx fence.
Proof.
intros A R B C D E F G H I J K L M Fee(St&Words).
destruct(Qck7.mutable_set_rollback s t bs tx msg fence first owns log row dst key value ret A B C D E F G H I J K L M Fee St)as(Fe&U).
pose proof(proj1(Yirm s t bs tx msg fence first owns(Some false)row dst key value ret A E G H I J K M))as W.
exact(conj Fe(conj U(message_words_keep s t msg(message_words_region s t bs tx msg fence first owns A(fun a=>W fence _ a R))Words))).
Qed.
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns fence(w2n first-w2n fence) ->owns bs 80 ->owns tx 72 ->owns log YJ ->Ybt s log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yb6(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yei tx log s ->(untouched_message msg)s tx fence ->Yei tx log t/\(untouched_message msg)t tx fence.
Proof.
intros Ms OwnF OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybn s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(YitN s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YVB s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yax en).
{ refine(YMZ s en bs tx msg fence first h top owns log YJ 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Ypb en tx fence).
{ destruct St as(St&_);refine(Yit4 s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
assert(Words:words_kept msg en).
{ refine(message_words_keep s en msg(message_words_low s en bs tx msg fence first owns h R Ptr _) (proj2 St)).
intros a Fit High;apply Write;lia. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnF
OwnB OwnT Jown
Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je) (conj Se Words))as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YA9 fin t tx log End Jf))|].
change((untouched_message msg) (Yl t)tx fence);rewrite End.
exact Sf.
Qed.
Lemma fee_links_lookup(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->Yo e hp ->Yo site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n a+8<=w2n fence ->memory site a=memory e a) ->YisH e site bs tx msg owns ->w2n log+YJ<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->Yei tx log e ->(untouched_message msg)e tx fence ->Yei tx log site/\(untouched_message msg)site tx fence.
Proof.
intros A B C D E F G H I J K L Fee(St&Words).
assert(W:forall i,List.In i message_offsets ->Yj site msg i=Yj e msg i).
{ pose proof A as(h&old&fresh&warm&Ptr&_&_&_&_&_&Mf&Fh&_&_&Bl&Tr&Wa&Gr&_).
intros i In;pose proof(message_offset_bound i In).
unfold Yj;apply(J h old fresh warm Ptr Bl Tr Wa Gr);right;right;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(QckN.fee_links_lookup e site bs tx log msg fence first hp top owns A B C D E F G H I J K L Fee St)as(Fe&U).
exact(conj Fe(conj U(message_words_keep e site msg W Words))).
Qed.
 
Lemma message_words_field(s t:S)bs tx msg fence first owns hp off:Y7 s bs tx msg fence first owns ->Yo s hp ->off<=168 ->~List.In off message_offsets ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->forall i,List.In i message_offsets ->Yj t msg i=Yj s msg i.
Proof.
intros(h&_&_&_&Ptr&_&_&_&_&_&Mf&Fh&_)H Hi Ne K i I;pose proof(message_offset_bound i I).
pose proof(YlQ s h hp Ptr H)as Eq;subst h.
unfold Yj;apply K;[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia).
apply Ne;replace off with i by lia;exact I.
Qed.
End Words.
End QdxJ.
Module QdxK.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgg Qc6 Qbd QT QU Qb3n QcR QQ Qab QdB QdT QXE Qb8g QN QaQ Qam.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3Q Qcy QbP QT Qag Qav Qan Qaj QQ Qcz Qai Qaf QJ Qwh Qcn QaR QN QG Qb3P Qcu Qgc Qgn.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaA Qgf QbP Qar QY QT QFQ QFt QU QTJ QbF QZ QaD QQ Qab QdB QJ Qwh Qb8g QcN Qb3q Qi5 Qae QaW Qcu.
Import alignment.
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
Import QaA Qgf Qar QY QT QU QTJ QWn QbF QaD QQ Qab QdB QJ Qac Qah QCY Qcel QZi QcN QiL QKZ Qae Qbo QCI Qcu Qtn.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Import Qci0 QMI Qse QUv Qod QuN Qci QdG.
Import HostMemory.
Import QbLq Q1Y QcGe Qdz QbKy Qic Qai QdB QlS QqS Qar QG.
Import QHN QM5 Q0z QMn QSy QZR QcjZ Qci4 Qck8 Qck7 Qcjk QtA Qxn QgJ QcN QYv QcVe Qcel Qcem Qb3Q Q1W QdxJ Qu0 QclT QclU QMY QclV Qdu QdX Qaz QcGE.
Section Words.
Context {YiI:MessageWords}.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Definition fee_rows(msg tx log fence:word 64)(s:T):=Yei tx log s/\(untouched_message msg)s tx fence.
Definition with_count rn(s:T):T:=set_globals(globals s|+(journal_key,ValWord rn))s.
Lemma with_count_same rn(s:T):FLOOKUP(globals s)journal_key=Some(ValWord rn) ->with_count rn s=s.
Proof.
intro H;unfold with_count.
assert(E:globals s|+(journal_key,ValWord rn)=globals s).
{ apply fmap_ext;intro key;rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key))as[<-|N];[now rewrite H|reflexivity]. }
rewrite E;destruct s;reflexivity.
Qed.
Lemma with_count_key rn(s:T)key:key<>journal_key ->FLOOKUP(globals(with_count rn s))key=FLOOKUP(globals s)key.
Proof. intro N;unfold with_count;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide(journal_key=key));[congruence|reflexivity]. Qed.
Lemma with_count_heap_frame rn(s t:T)hp top:table_heap_frame s t hp top ->table_heap_frame(with_count rn s)(with_count rn t)hp top.
Proof.
intros[H E A Span B U D By W].
constructor;[| |exact A|exact Span| | |exact D|exact By|exact W].
all:unfold Yo in*;rewrite !with_count_key by(intro X;discriminate X);assumption.
Qed.
Lemma with_count_tables rn(s:T)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Y7(with_count rn s)bs tx msg fence first owns.
Proof.
intro G;pose proof G as(h&_&_&_&Ptr&Al&Max&_).
refine(Ytw s _ bs tx msg fence first owns h h G _).
constructor;[exact Ptr| |exact Al|exact(conj(N.le_refl _)Max)| | |reflexivity|reflexivity|reflexivity].
- unfold Yo;rewrite with_count_key by(intro X;discriminate X);exact Ptr.
- apply with_count_key;intro X;discriminate X.
- apply with_count_key;intro X;discriminate X.
Qed.
Lemma fee_rows_growth(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros G Own[H E A Span B U D By W]Below Count(Fee&St).
exact(fee_links_outside_message s t bs tx log msg fence first hp top owns G Own H E(proj1 Span)B U D By(fun a Bound _=>W a Bound)Below Count(message_words_low s t bs tx msg fence first owns hp G H(fun a Fit _=>W a Fit))Fee St).
Qed.
Lemma counted_growth rn(s t:T)bs tx log msg fence first owns hp top:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->table_heap_frame s t hp top ->w2n log+YJ<=w2n tx ->fee_rows msg tx log fence(with_count rn s) ->fee_rows msg tx log fence(with_count rn t).
Proof.
intros G Own F Below.
refine(fee_rows_growth _ _ bs tx log msg fence first owns hp top(with_count_tables rn s _ _ _ _ _ _ G)Own(with_count_heap_frame rn s t hp top F)Below _).
unfold with_count;cbn[set_globals globals];now rewrite !FLOOKUP_UPDATE.
Qed.
Lemma fee_rows_same(s t:T)bs tx log msg fence first owns:w2n log+YJ<=w2n tx ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->fee_rows msg tx log fence s ->fee_rows msg tx log fence t.
Proof.
intros Below G Own Eq D B(Fee&St).
exact(same_journal bs msg tx log fence first owns Below s t G Own Eq D B Fee St).
Qed.
 
Local Definition read_calls:=Eval vm_compute in call_closure 5000[](Qdu.callees getter).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check:List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\
Qag.keeps_key journal_key read_member getter=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows msg tx log fence en ->fee_rows msg tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yar _ _(proj1 read_count_check)(getter,en)(proj1 Me)(proj2 read_count_check)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YJ)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter nonce_getter_checked(fun s=>fee_rows msg tx log fence(with_count rn s))mid val _ _ _ Me Run Time(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)en key pl
D U P Nib Sponge Bl Arr Floor Origin Root(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(YbN getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)Inside)as(Kb&_).
rewrite(Qag.Yar _ _(proj1 read_count_check)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(YerH getter en call(or_intror(or_introl eq_refl)) (proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y20 getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y20 getter en call key k0(or_intror(or_introl eq_refl)) (proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaF dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region
ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yal _ _(proj1 read_count_check)_ _ _ _(proj1 Me)(proj2 read_count_check)At)as(Kb&_).
exact(Qag.Yar _ _(proj1 read_count_check)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YjW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YDL x z a v(proj1 Mx));[|exact Ev].
apply(YD1 input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yhw child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g YqG child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yar _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem commit_journal(en t:T)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->Ybt en log ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros base reg Map Key Q Base Room Before After IxLo FloorLo(J&Cap)Init Rows Run Fee.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Region:owns fence(w2n first-w2n fence))by(apply Base;left;right;split;reflexivity).
set(P:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((St&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YDo s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem].
- refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region Data Dom Byte W). }
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yl z)tx fence);now rewrite E|split].
- exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- exact(fee_rows_same s z bs tx log msg fence first owns After(proj1 R)Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)W). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym9 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
assert(Names:Ybt u log).
{ split;(rewrite Bind;[|cbn[transfer_table_bindings List.map List.In];tauto]);assumption. }
destruct(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base R Before After IxLo FloorLo(proj1 Names) (proj2 Names)C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|]].
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyK en u tx Code Visit Ts)as(tab&arg&val&_&Slot&Tab&K1&Value).
pose proof(Yx8 en u key Code Key Visit)as K0.
change(Ya u(strlit "key")key)in K0;unfold Ya in K0,K1;rewrite K0 in K1;injection K1 as<-.
exact(mutable_jset_rollback u v bs tx log msg fence first owns YvG tab key val value Mu Region
ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)ltac:(apply Base;left;left;left;right;right;right;left;right;auto)Names Before After
ltac:(unfold YvG,tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot ltac:(left;reflexivity)Q Tab K0 Value(proj1 R)Eval(proj1 W)(proj2 W)).
- pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(YZX en t P ret Map Run Lift Same Writers(conj Rows(conj Init Fee))).
Qed.
Local Lemma move_returns:YeH(strlit "get_account")=true/\
FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem move_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en t:T)ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb6 20 owns sender ->Yb6 20 owns recipient ->
(forall u,reached move en commit u ->Ybt u log) ->YbO bs tx log bo arr floor ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->fee_rows msg tx log fence en ->commit_rows t tx fence/\reg t/\fee_rows msg tx log fence t.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Sender Recipient QS QR Names Geo InitialRows Init Run Cut Fee.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct Geo as(BL&LB&BA&AT&AF).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;split;reflexivity).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
assert(Below:w2n log+YJ<=w2n tx)by lia.
set(Strong:=fun s:T=>commit_rows s tx fence/\reg s/\fee_rows msg tx log fence s).
set(R:=fun x:T=>exists y,mapped y/\Strong y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Strong x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& (_& (Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->Strong u ->table_heap_frame u v hp top ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Strong v).
{ intros u v h top Mu(Rows&Ru&Fu)Frame A I0 J.
split;[exact(YOz u v bs tx msg fence first _ h top(proj1 Ru)Area Frame Rows)|split].
- exact(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame A I0).
- exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1 Ru)Region Frame Below J Fu). }
assert(Extract:forall x,R x ->Strong x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|now rewrite G|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D0&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D0)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Rows&Reg&Fu).
pose proof(YaO _ _ _ _ At)as Tm;rewrite Run,Ex in Tm;cbn[snd]in Tm.
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct Kind as[->| ->].
- destruct(YRG en u sender recipient(proj1 M)At Sender Recipient)as[K|K];[exists sender|exists recipient];auto.
- destruct(YNd en u sender recipient(proj1 M)Sender Recipient At)as[K|K];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(path_mapped _ _ _ _ M At)as Mu.
apply(Intro v(YQ _ _ _ _ Ex Mu)).
destruct Kind as[->| ->].
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(transfer_read_updates input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u key pl
D U P Nib Sponge Bl Arr Floor O To(fun _ E=>False_ind _ E)Sub(fun _ E=>False_ind _ E)Addr Operand)as Updates.
destruct(transfer_read_frame getter pl input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O To Ex ltac:(lia)Room(fun _ E=>False_ind _ E)Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&New&_).
split;[exact Next|split;[exact New|]].
exact(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u v value key
D U P Nib Sponge Bl Arr Floor O To Room Sub BsKey KeyLog Below Addr Operand Reg Ex ltac:(lia)Fu).
- exact(commit_journal u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Mu Addr Operand Sub Room BL Below ltac:(lia)ltac:(lia) (Names u At)Reg Rows Ex Fu). }
apply(Extract t);refine(Yiuw en t R ret M(Intro en M(conj InitialRows(conj Init Fee)))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High W A I0 J;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame A I0 J)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj1 move_returns)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj2 move_returns)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Words.
End QdxK.
Module QdxL.
 
Import lemmas.
Import QAX QSy QHN QM5 QtH QkZ QaD QdxJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QqG QY QT Qag QbY Qky QU Qn3 QyM QcR QbF Qcc QZ Qap Qbg QiG QaF QfG QaU QQ QaK Qdj Qe2 Qwu Qb3C QzP Qab Qbl Qjz QBZ Qeg Qao QJ QaV Qbu Qah Qn1 QeJ Qic Qe9 Qaa QaR QN QG QdL Qae Qbf QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcCG Qchx Qci3 QCK Qod QuN Qse Qad.
Import HostMemory.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YJ<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\
Yei tx log s/\(untouched_message msg)s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)
(message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)
(fun a Fit Ne=>Keep a Ne ltac:(lia))) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->YdT ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(YaY,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site f args x body ls rt o y,YDt f=true ->YN site f args ->reached YaY en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yd0 YaY en depth_journal YaY).
{ refine(Yhiv en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed)))))
(fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbN YaY en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Words.
End QdxL.
Module QdxM.
 
Import QaD QRC QcjU QSy QtH QkZ QdxJ QdxL QLF QbJz Qb3G QbA8 QbF QiI Qbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3C Qn1 QeJ QfG QaR Qic QfJ Qaq Qga QBc QVq Qb3E QcR QdT Qb0I Qjn QbP Qg2 Qa2 Qae QbA Qa9 QJs QJx Qt4 Qb3F Qbe QbQW QT Qb8Z QCM QrE Qbt QaF Qbn QQ QOv Qab QJ Qah QdN QN Qi6 Qam.
Import extra.
Local Opaque evaluate Yh.
Local Lemma fee_globals {F} f:@Yo4 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qi6.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbV 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yo4 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QAX Qci3 Qchx QHU Qod QuN QaV.
Import HostMemory.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->YdT ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaI,en)=(r,z) ->Yaf r ->lower<=clock z ->
(forall gate,reached YaI en Yy8 gate ->P gate ->Yfpx gate ev msg) ->
(forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YxM f=true ->f<>strlit "memcpy" ->YN site f args ->reached YaI en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t
Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->off<>96 ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
(forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yj t ev 112=Yj s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C N96 Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep)Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yep1 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i
Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i
Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(Yu8 s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg
Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaI en root initial ->
(forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) ->
(forall q,extra q=true ->Yd0 root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yepy q)(fun q f=>outside_copy f&&mark q f)root=true ->Yd0 root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yepf root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(Ydq no_reads Yhb q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YKn _ _ _ _ _ Run Good)as ->.
destruct(YbRB _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRA en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3E.Y0F _ _ _ _ Run)as[v V].
destruct(YKz YWr Yob dispatch_writer_exclusion YaI FEMPTY dispatch_message_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yo;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbK s t _ _ _ _(Ybe s _ msg(n2w i)Named)V Run))a).
-- unfold Yj;apply(proj2(proj2(YbK s t _ _ _ _(Ybe s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YKn _ _ _ _ _ Run Good)as ->.
destruct(YbRH _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybl _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yo;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Yr6 s t _ _(ev+n2w i)%w scratchStart Ms(YdC s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3E.Y0F _ _ _ _ Run)as[v V].
destruct(YKz Y27 Yob dispatch_frame_nested YaI FEMPTY dispatch_frame_shapes
en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yj;apply(proj2(proj2(YbK s t _ _ _ _(YdC s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(Yn _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(YbV 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Y9l x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ylx h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRQ f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yo y hp)by(unfold Yo;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max)
(f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yg3 body(set_locals ls(dec_clock x))a(proj1 Mx)
(YbRP x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yg3 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx)
(YRB x _ _ _ _ _ ev _(proj1 Mx)Cur(YYc ev Rec)Fee Enter)
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbN YaI en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yd0 YaI en P Yy8).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yepd s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ylx _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yj;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
pose proof(YQ _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yy _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yah owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y6k s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ylx _ _)ltac:(lia)
(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfpv mid ev msg).
{ exact(Yfpy s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Ykt mid site x ->YMz site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Ykt(fun _=>false)YMz(or_introl Region)To Phase
ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(YdY last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yd0 YaI en P YaI).
{ refine(Check owns en YaI copy_leaf Y1h Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Words.
End QdxM.
Module QdxN.
 
Import QcjU QSy QtH QkZ QaD QdxJ QdxL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QAX Qci3 Qchx Qi0 Qga Qaa Qao Qak Qap QY Qbo Qbg.
Import HostMemory.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->Yge en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaI en site x ->YN site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbqN _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Ynd 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbUw x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y2X call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yo z hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YGC call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp
Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(Yu8 call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yj;apply Keep;right;lia.
Qed.
End Dispatch.
End Words.
End QdxN.
Module QdxO.
 
Import alignment.
Import QS4 QcjZ QcjU QM5 QHN QbJu QtH Qcm Qcq Qb3 QgJ QdxJ QdxL QbJz QBc Qcc QaF Qbl QrE QbJt QbK1 QLi QzP Qb3H QHU QRC Qb3J Qga Qt4 QEF QacH QbJy QR3 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qap Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJr QbJu Qgg Qyd Qb3 Qcm QaW Qbd QcK Qbq QaH QoX Qak Qbv Qag QbJv QbJs Qci5.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret:
(forall b len,base b len ->owns b len) ->List.In row(Yz7 side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yj s(YKk side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yit7 s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YkA transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(Ym8 transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YAl x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub
ltac:(unfold Yz7,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->mapped x ->
(field=Qgg.Ysw \/field=block_reads) ->
(exists key,Ya x(strlit "addr")key/\Yb6 20 owns key) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YAl x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub
ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaF dst key(n2w 1)v Sub
ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Words.
End QdxO.
Module QdxP.
 
Import QcjU QSy QtH QkZ QdxL Qcja QdxJ QdxO QbJz QBc Qcc QaF Qbl QrE QbJt QbK1 QLi QzP Qb3H QHU QRC Qb3J Qga Qt4 QEF QacH QbJy QR3 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qap Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd.
Import extra.
Import Qc6 QaQ Qas QbJr QbJu Qgg Qyd Qb3 Qcm QaW Qbd QcK Qbq QaH QoX Qak Qbv Qag QbJv QbJs Qci5.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u ->
(forall b len,base b len ->owns b len) ->YxM(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->reached YaI en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yaf o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(YfqH q _ args W Outer Here eq_refl). }
unfold YMz in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(YfqF q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(YfqE q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfpt mid u z q key ev p ls rt o lower P(fun _=>False)
(proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:Yys s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfpw mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses
s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YrX key top addresses Al Size)].
Qed.
End Storage.
End Words.
End QdxP.
Module QdxQ.
 
Import QcjU QSy QtH QkZ QaD QdxJ QdxL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Import QTE Qb3i QAX QcCR Qci3 Qchx QG Qap QY QZ Qbg QcR Qaa.
Import HostMemory.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\
(forall q g xs u p loc sh o t,Yeqv q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->YxM f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t
Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YxM in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yequ x z f args body ls rt r P lower Ytm account_leaf 5 M _ _ _ Non(Yeqw f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0S in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Y9L a A)as[tab ->].
destruct(YQG tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YkA tab)(strlit "htab_set")(Ym8 tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbN body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y1j(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y1i sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbI name _(Ybx name 5) (Yi guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbI _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YGC sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbI _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu8 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YSa input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Words.
End QdxQ.
Module QdxR.
 
Import QciC QcjU QcjV QcjW Qcjb Qcjc Qcja Qcjd Qcje QaD QdxJ QdxL QdxM QdxN QdxO QdxP QdxQ QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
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
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Section Words.
Context {YiI:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached Yay after YaY depth ->Yy depth=Yy after ->
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached YaY depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
End Tail.
End Words.
End QdxR.
Module QdxS.
 
Import QcjT QSy QcjU Qcjf QkZ QaD QdxJ QdxL QdxR Qcjg Qcji QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac QdX Qan Qcjh QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QciC Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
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
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Section Words.
Context {YiI:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start Yct call ->Yy call=Yy after ->
(exists depth,reached Yay after YaY depth/\Yy depth=Yy after/\reached YaY depth Yct call) ->YF call frame ->Yys after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YAG head Yml written 20 24 second ->YxJ head second upper 20 24 ->Data frame head ->YRL call head written ->reached Yct call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaX r ->lower<=clock last ->Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start Yay after ->YH frame ->YrP after msg bs ->YNu after msg stop ->Ydf after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YJ<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfpq depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yy call=Yy after)by exact Copy.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof(YbN YaY depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y6X=Some(ValWord msg)).
{ apply(YeI call frame 112 msg Active(Ycg call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YrP call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=Ydy raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yisy call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YQ _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Words.
End QdxS.
Module QdxT.
 
Import QHN QM5 QSy Qcjk QaD QkZ Qaz QdxJ Qcju Q2a QcCy QcD2 QcDe Qci QYO Qbu QgI QcD Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Import QTE Qb3i QAX QcCR Qci3 Qchx QG Qap QY QZ Qbg QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjt QCc QbKG Q7g QVw QM3.
Section Words.
Context {YiI:MessageWords}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya53:forallb(phrase_tree_check Ytm account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(msg bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YJ<=w2n tx/\
Yei tx log u/\(untouched_message msg)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yi guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall q g xs u p loc sh o t,Yeqv q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=YeN(fun q=>Ytm q||Ylr q) (phrase_tree_check Ytm account_leaf 8)b.
Lemma getter_plan:reader_plan(Yi guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YBj s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,Ytm q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y0S in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Y9L a A)as[tab ->].
destruct(YQG tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YQ _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YkA tab)(strlit "htab_set")(Ym8 tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root(YbN body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "acct_empty")=Some([],(Yi guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y1j(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y1i sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YWv sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbI name _(Ybx name 5) (Yi guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbI _ _(Ybx _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YGC sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YFm sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuJ sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yuv sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YSa input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbI _ _(Ybx _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu8 sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YSa input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yd0 body call Live body).
{ refine(YZR body call Live(fun q=>Ytm q||Ylr q) (phrase_tree_check Ytm account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaO _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(Ydq no_reads Yhb a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbN body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaO _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeqU body call Live lower Ytm account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Words.
End QdxT.
Module QdxU.
 
Import Qcjv QZR Qa2 QkZ QaD QHN QM5 Qaz QdxJ QdxT Qcju Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Section Words.
Context {YiI:MessageWords}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Ykx=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(o,t) ->Yaf o ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->Yip entry written second ->loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YbN _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YitH input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YP _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ykx)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YO1 _ _ _ _ Re)(Yae _ _ _ D)).
pose proof(Yuv entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yx(auth_row written a0))with written in L;lia. }
destruct(YflD entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(YZt o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(YfwQ entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbI _ _(Ybx _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Words.
End QdxU.
Module QdxV.
 
Import Qck2 QcjZ QHN QM5 Qb6 QcjU Qci4 QdxJ QdxL Qcju Q2a QcCy QcD2 QcDe QcDJ QcDK QcDL Qcjq QqS Qcjr Qck0 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Import QbJu Qc6 Qgg Qyd Qag Qck1.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r:
(forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YkA field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->(live call/\YcV call tx) ->Yei tx log call ->(untouched_message msg)call tx fence ->
(match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yb6 20 Kx key
end) ->(live z/\YcV z tx) /\Yei tx log z/\(untouched_message msg)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex
x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YAl x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(Yz7 side) ->
(match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yj call(YKk side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx ->
(match side with Some block=> (block=true ->row=YaF) /\Yb6(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->Yei tx log z/\(untouched_message msg)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yij call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval
_ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaF Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R
ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns
ltac:(unfold Yz7,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yj call ev 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yj call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yj call msg 152=Word tab);unfold Yj.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Words.
End QdxV.
Module QdxW.
 
Import Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW QdxJ QdxT QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation root:=(Yi guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynm root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
live owns s ->exists en fin,reached root s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
live larger en/\Yb6 32 larger hp/\(YcV s tx ->YcV en tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YlQ _ hq hp Hq H)as ->.
destruct(YitL s t hp clen _ _ _ ret Ms H Cap Clen(Yft1 start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ylx hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yal _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yz)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgrP s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span)
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl))
(Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YB].
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Words.
End QdxW.
Module QdxX.
 
Import Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW QdxJ QdxT QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Local Abbreviation root:=(Yi guestFn_set_code).
Import QckA QckB QiI Qbo QdxJ QdxW.
Section Words.
Context {YiI:MessageWords}.
Theorem reserved_set_code(start head s t:S) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yo s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
let larger:=fun b len=>owns b len \/(b=hp/\len=32)in
Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\YcV x tx in(forall en x y v dst desc,reached root s YiJ en ->reached YiJ en(Yi guestFn_jset)x ->Yb6 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yj x tx 48=Word dst ->Q x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->
(forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->YcV s tx ->(live owns t/\YcV t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yl y=Yl x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(YcV(Yl y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YitP en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E))
(fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(Yn _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm)
(proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own)
(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm))
(table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm)
(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm)
(fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl))))
(message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))Fee St). }
destruct(Same fin t(YQ _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(YdY t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Words.
End QdxX.
Module QdxY.
 
Import QaQ Qcjv QZR QSy Qck4 Qaz QgJ Qcjk QkZ Qck8 QaW QdxT.
Import QbIy SiteTracker QaU QbF QfJ.
Import QckC QckG QbEB QtK QcCo QcCj QpQ QdT QaV Qdz QaA Qar QiI QJ QdxJ QdxX QU QbP Qcjr QcD0 Q2a QcD2 Qcjq QqS Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Qck9 Q6C QHM QbiT QdB Qb3 Qne Qag Qax Qjn Q19 QG Qac.
Import lemmas.
Local Abbreviation root:=(Yi guestFn_set_code).
Import QckA QckB QiI Qbo QdxJ QdxW.
Section Words.
Context {YiI:MessageWords}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64)
(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct call ->reached Yct call YiA hs ->Ya hs(strlit "authority")key ->Yb6 20 owns key ->lreach YiA hs q u ->YN q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yaf o ->lower<=clock t ->YH child ->(forall a len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbO bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yj head msg 152=Word tab ->
(forall x,reached Yct call(Yi guestFn_jset)x ->Ybt x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) ->
(p=Yi guestFn_get_account \/p=Yi guestFn_modify_state_commit) ->reached Yct call p x ->Ya x(strlit "addr")key ->Yb6 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->YcV x tx ->(live R y/\YcV y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->YcV s tx ->(live owns t/\YcV t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(Yn _ _ _ _ _ _ Hs(Yac _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfX9 call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(Yhjk hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(YbN _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret
M Base(Yn _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Yki)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (Yn _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)_ _ _(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex
YiJ en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaO _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(Yn _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Words.
End QdxY.
Module QdxZ.
 
Import Qcjv Qck8 Qcjk QFt QFQ QaW QdxJ QdxT Q2a QckI QckJ QKZ Q7g Qn1 QTJ QZi QCI QWn QckF Qdz QbKy Qd6 QckE QcDp QcDo QcD7 QjH QcCi QgU QCc Qb8R QcDJ QcDK QcDL Qcjq QqS Qcjr Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci4 Qb3o QaW Qbd QcCU QcCW Qcjt QbKG QM3 Qic QYQ Qap QZ Qm3 Qb3 QdB Qci5 QfJ Qb6 QeJ QfG.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->Ybt en log ->mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbO bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yj head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(YcV en tx ->YcV t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(YcV en tx ->YcV x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YitS start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yo;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yj;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YDo s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yo;now rewrite Gl|].
apply(YU0 s z tx hp A Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(YZX en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YPy u v value Mu(Y8Q u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym9 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:Ybt u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YitT start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yx8 en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns YvG dst key val value
Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(Yeri en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value
Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YQ _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret
D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End Words.
End QdxZ.
Module Qdxa.
 
Import Qcjv QSy Qcjk QkZ QdxJ QdxT Qcju Q2a QcCy QRh Qbo QckL Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QaU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QJ QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG Qad Qae QbA Qa9 QZ QU QbX Qab Qaj QN QT QQ7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QrE Q9l Qbe Qah Qac QOv Qao QaV Qa2 Qag ProtectedGlobal Qb3h QxK QaM QdT Qb0I Qam.
Import Qcy Qbn Qgg Qyd.
Import QTE Qb3i QAX QcCR Qci3 Qchx QG Qap QY QZ Qbg QcR Qaa.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QCc QbKG Q7g QVw QM3.
Section Words.
Context {YiI:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second ->
(forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yi guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s ->
(forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yi guestFn_increment_nonce)s(Yi f)en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yi f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YBj ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yl v=Yl u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YitV s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YQ _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region
Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YGC sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top
Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(YlQ sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YFm sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(YuJ sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yuv sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(Yu8 sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region
Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End Qdxa.
Module Qdxb.
 
Import QckN Qcjv Qa2 QkZ QaD Qag QdxJ QdxT Qcju Q2a QcCy QRh QU Qcjs QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjr QbIy QcCj QcCJ Q1u Qd0.
Import Qcjo Qcia QcCx QnQ QvB Qag Qij Qci QaR QeJ Qa9 QiI.
Section Words.
Context {YiI:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns
q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Ygk head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in
evaluate(body,entry)=(o,t) ->Yaf o ->Yo head initial ->w2n initial<=w2n Yz ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written ->
(forall c,watch c ->w2n c+8<=w2n written \/w2n Yz<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in
live entry/\YcV entry tx ->cache_below entry written ->
(live t/\YcV t tx) /\cache_below t written/\
(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhjt head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhjr head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0
M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yi guestFn_htab_set)in Id;subst body.
destruct(YcNj _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YoX _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yuv entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yar _ _(proj1 ws_pointer_after_init)(Yi guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbI journal_key _(Ybx journal_key 10)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YisJ entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yj;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End Qdxb.
Module Qdxc.
 
Import Qcjv Qcjx QcjZ Qcjk QgJ Qaz QaW QaQ QdxJ QdxT QdxU Qcju Q2a QcD2 Qcjq QqS Qcjr QiI QbF QU Qao QckR QbiS QbIc QbEL Q18 QdB QaR Qas Qaj QQ Qbu Qbg Qad QcR Qap QN Qah QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav Qag QQ QG Qaf QJ Qao Qaa Qab Qae QaU QbMK QaS Qan Qbt QbJR Q18 QtK Qbn Qdj Qci.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdK QjC Qxk Qne Qax QhQ Qcjt QAX Qchv QuN QCK QcGe Qb8 QcI QhH QOe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QCc QM3 QHU QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs.
Import Q1u QckS QRu QbMH QaB QIw Qnq Qck0 QaA Qar Qyd Qc6 Qgg.
Section Words.
Context {YiI:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YlT x ->QJ.entry_call x(strlit "recover_authority")[Ysy]b ls rt ->let entry:=set_locals ls(dec_clock x)in
evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->YhA start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child in(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yj head msg 152=Word tab ->Yj head tab 72=Word(n2w 0) ->Yj head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yaf o ->live x/\YcV x tx ->exists key,rv=ValWord key/\
reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yj3 owns key)written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child owns(fun p len=>p=key/\len=24)t/\YcV t tx/\Yb6 20(Yj3 owns key)key/\
(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YN YlT(strlit "recover_authority")[Ysy])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yy y=Yy s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z YlT child[Ysy]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab
D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YQ _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YQ _ _ _ _ Run Mx).
destruct(Ydl u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(YfwI call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaD _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YQG warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YAl call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yj call child 168=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yj call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yj3 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(Yzp z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yj3 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex
sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YQ _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YBj fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z YlT[Ysy]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns
D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yj sub msg 152=Word tab).
{ unfold Yj;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v
Full ltac:(now left)I MsgSlot Mc Dst Key Val Body
ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I
ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qdxc.
Module Qdxd.
 
Import QZR QSy QHN QM5 QaD QkZ Qgc QdxJ Qcju Q2a QcCy QcD2 QcDe QcD0 Qcjq QqS Qcjr QOe QYQ Qa2 Qav Qaj QbMM Qe9 Qah Qno Qc7 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import QclT QcGE Qic Q1W Qaj Qb8 QdX Qai QG Qu0.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF Qu0.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1 Qu0.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Import QcGE QZi QbKy QcGF.
Import QAX QCK Qchv Qb9M Qb3O Qa6 Qga QbI0 QaF3 Qe2 Qdj Qap Qad QcGe Qb3o QdX Qcjw QbMM QbMN QbMG Q9E QRP QaR QeJ QL8 QZ Qic QfJ QYQ Qaq QY QRh QjH QbA Qa3 Qod QOh Qbs Qu0.
Import Qcjt QZ9 QHU QO0 QCc QM3 Qcjv QdxJ QdxT.
Section Words.
Context {YiI:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->opened_child_layout after child ->reached Yay after YaY depth ->Yy depth=Yy after ->reached YaY depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig child msg tab a)child addresses Ex in
live entry/\YcV entry tx ->(live t/\YcV t tx) /\
(owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yei tx log entry ->(untouched_message msg)entry tx fence ->Yei tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y2B entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yuv entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybc start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry w D Origin(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry pl D Origin(Yn _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y4N input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns
Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yhw after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yo in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbI key _(Ybx key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yar _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YjW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key YqG)(functions guestAst)=true/\
keeps_key journal_key YqG after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yar _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YE9 _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y24 depth entry _(YP _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ye0g input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhjv entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2)
(fun old fresh warm _ _ _ Gr a C=>YWM entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yeg t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhjx entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(YuJ entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read entry a D Origin(Yn _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y2P child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YUd entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhqq t tx hp top Rows Sp1))))|].
split.
*unfold Yj in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yj t msg j=Yj entry msg j).
{ intros j Hj;unfold Yj;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qdxd.
Module Qdxe.
 
Import QHN QM5 QSy Qcjk QaD QkZ Qaz.
Import QZR QdxJ Qcju Q2a QcCy QcD2 QcDe QcDR Qcjq QqS Qcjr Qag Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import Qchw QcGE Qic Q1W Qaj Qb8 QdX Qai QG.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaW Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qap Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qci9 Qcjt Qcjv QcCV QCc QM3 QRh QjH QVw QYQ Q7g QtK QOe QdxJ QdxT.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)ev addresses Ex u/\YcV u tx).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YlQ s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply YlR;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yo t hp)by(unfold Yo;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(Yhkf s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap)
(fun old fresh warm _ _ _ G a C=>YhjF s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhl0 s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(YuJ s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yuv s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\
(forall tab xs u p loc sh o t,reached body call(YkA tab)u ->YN(YkA tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached Yct origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key Ydm Yct=true)
(Yn _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjw en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog
_ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yki.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qdxe.
Module Qdxf.
 
Import QZR QSy QHN QM5 QaD QkZ Qgc QdxJ Qcju Q2a QcCy QRh QckW Qcjq QqS Qcjr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qgg Qyd Qb3R QdX Qan QgK Qcy QDD Qaz QTE QaF QbJw QacF QQN QHU Qi0 Qam Qga QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QbF Qap QO0 QGM Q6O QVw QtK QbQ Qjn Qjz Qbn QcY.
Import QOe QbKG QCc Q9n.
Import QCM Qbt Qag.
Import Qcjt QAX Qchx Qci3 QbQW Qbe Qi6.
Import HostMemory.
Section Words.
Context {YiI:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@Yo4 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qi6.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(YbV 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yo4 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yh(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yaj x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in
let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig frame msg tab a)frame addresses Ex in
mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->Yo4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\YcV call tx ->(live t/\YcV t tx) /\
(w2n log+YJ<=w2n tx ->Yei tx log call ->(untouched_message msg)call tx fence ->Yei tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yiy pl bo a \/Yig frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(Yitc x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab
M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeq1 x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yo t hp)by(unfold Yo;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yg3 body call a(proj1 M)(YRB x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter)
(_,_) (reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YFm call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yo in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48
Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(Yu8 call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own
Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(YYc frame Fr).
Qed.
End Words.
End Qdxf.
Module Qdxg.
 
Import Qcjv QSy Qcjk QkZ QdxJ QdxT Qcju Q2a QcCy QRh Qcjs QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import SourceSemantics Parameters.
Import QCc Q9n QbIZ QbIY QeJ Qn1 QfG Qjn QGM QbQ QZ Qae Qad Qbg.
Import QpQ SiteTracker QM3 Q7g.
Import QbKG QAX Qci3 Qchx Qap QbY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjr QbIy QcCj QcCJ Q1u Qd0 QiI.
Section Words.
Context {YiI:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")YiA=[] /\
allcalls(strlit "validate_authorization_checks")YiA=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop)
(written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\
(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\
Yip s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\YcV u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Ygk head ->lreach Ygk head YiA m ->evaluate(YiA,m)=(r,last) ->YaX r ->lower<=clock last ->
(forall q f xs u b ls rt o t,YJg f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach YiA m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YBj s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YJg f=true ->lreach YiA m q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(o,t) ->Yaf o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(YfF _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybom q=true ->lreach YiA m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Yac _ _ _ _ Lex)as Visit.
pose proof(Yfl9 start s q(proj1 M)(Yn _ _ _ _ _ _ Global(Yn _ _ _ _ _ _(Yac _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfl4 s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Yac _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yuv s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YPn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(Ylx _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(YuJ s mid written second hp _ Pair H Top(Ylx _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(YlQ s h0 hp H0 H)as Eq0;subst h0.
refine(YFm s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48
H Top(Ylx _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_
D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(Yu8 s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned
H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)
(Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yj;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yab hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach YiA m YT6 mid)by(exact(Yp0 _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEt YT6 mid Joint(fun _=>false)YitD Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yp0 _ _ _ _ _ _ At V)as Caller.
pose proof(Yac _ _ _ _ Caller)as VC.
pose proof(YbN _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaO _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(YitE f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia)
(Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YQ _ _ _ _ Pub Mm) (f_equal(@Yy _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(Yhje m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qdxg.
Module Qdxh.
 
Import QaD Qcjj Qcjx Qcjk QcjU QdxL QdxS QdxU QgJ Qck3 Qci4 QdxV Qcjn Qcju QckH Q2a QdxY QckK Qdz QdxZ QdT QckM QcCo QcCa Qdxa Qcjq QqS Qcjo QckO Qav Qdxb QckQ QcCt Qcjr QckP Qci QiI QcCJ Q1u QckT Qdxc Qck2 Qag Qa7 QcyJ Qyd Qdxd.
Import Qcjv QckV Qbv QDD QaA Qar QdxJ QdxT Qdxe Qu0 QhQ QckR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qb3C Qwu Qn3 QyM QqG QQB Qao QcR Qcc QbX QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import Qu0 QzP Qb3H QbJt QFj QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbJs QbJv Qb3R QgK Qcy QTE QaF QbJw QacF QHU QBc QJs QJx.
Import QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 QbJz QbJy QbK1 Qb3I QbF Qap.
Import QbKG QCc Q9n QCM.
Import QbKp QbIe QbIf Qas Qaq Q18 QbKE SiteTracker QM3 QbKF QL8 QHb.
Import QckX Qcjt QckY QdxJ Qdxf Qcjg QcyK QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac.
Import QdX Qan QcyI QgF QaR QaM Qai Qic QQN.
Import QLF Qt4 QYQ Qky QbJx QZg Qbg.
Import QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QckZ QRu QbIc QdB Qnq QcCL QbJ4 QeJ.
Import Qcka Qckc Qckd QbIy QcCn Qd0 SiteTracker QCc QO0 QpQ.
Import QdxJ Qdxg.
Section Words.
Context {YiI:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start Yct call ->Yy call=Yy after ->
(exists depth,reached Yay after YaY depth/\Yy depth=Yy after/\reached YaY depth Yct call) ->YF call frame ->Yys after msg tab ->Yj after frame 168=Word tab ->
~(exists env,Yj after msg 8=Word env/\Yj after env 152=Word(n2w 0)) ->Yo call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YAG head Yml written 20 24 second ->YxJ head second upper 20 24 ->Data frame head ->YRL call head written ->reached Yct call Ygk head ->evaluate(Ygk,head)=(r,last) ->YaX r ->lower<=clock last ->Yj call msg 8=Word te ->Yj call msg 0=Word ben ->Yj head te 144=Word auths ->Yj head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,Yig frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->YhA start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower Yay after msg packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start Yay after ->opened_child_layout after frame ->YrP after msg bs ->YNu after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->
(forall p x,reached Yay after p x ->Ybt x log) ->YcV after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yiy pl bo a \/auth_band start bs a) \/Yig frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbg.reached_byte_order _ _ _ _ Global),(Qbg.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yyd after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(Yfqa call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns
Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfqf written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Y9n head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yo in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yz<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y2P frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower Yay after msg packet Yay after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yj head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yj head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yj head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yj;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yz)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\YcV x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key)x/\YcV x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yj3 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YBj x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Ygk head YlT sc ->QJ.entry_call sc(strlit "recover_authority")[Ysy]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach YlT sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yaf o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in
P sc ->exists key,rv=ValWord key/\
Ext key t' /\Yb6 20(Yj3 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))as Rc.
pose proof(Yn _ _ _ _ _ _ Rc(Yac _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(Yn _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YBj x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(YitA after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Y9n head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(YdY y bs tx msg fence first(Yj3 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yj3 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop),
(forall b0 len,owns b0 len ->R b0 len) ->reached Yct call b entry ->mapped entry ->
(forall field x,reached b entry(YkA field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yb6 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(Yn _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(proj1 Mcall)
(eq_refl:keeps_key sk_key Ydm Yct=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Yb6 20 Kx key
end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(Yn _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YkA ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(Yn _ _ _ _ _ _ ToCall(Yn _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yj3 owns selected in YJg f=true ->List.In f loop_readers ->lreach Ygk head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in
evaluate(b,entry)=(o,y) ->Yaf o ->lower<=clock y ->
(f=strlit "get_code" \/exists key,Ya entry(YitZ f)key/\Yb6 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YkA field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Yb6 20 R key).
{ intros field x Vis Ne.
rewrite(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(Yita entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(Yn _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Ygk head YlT sc ->P sc ->lreach YlT sc q u ->YN q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yaf o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Yb6 20(Yj3 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yp0 _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lq))as Mu.
destruct(Yith sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YP6 Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key
ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(Yitk head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(Yitg head sc y o lower P(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix
ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(Yn _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix
ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y47 check[Ysy;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y
Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yj3 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key)
(Inc _ _ Own)Order Rec Outside m y o M(Yn _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yp0 _ _ _ _ _ _ Lex Path)as Lq.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(Yo4 f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiR _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(Yitf head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(Yhjo f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v,
(forall a len,R a len ->R0 a len) ->
(p=Yi guestFn_get_account \/p=Yi guestFn_modify_state_commit) ->reached Yct call p x ->Ya x(strlit "addr")key ->Yb6 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in
live x ->YcV x tx ->(live y0/\YcV y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(Yn _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YitX _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(Yn _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.Yae _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out
M Base0 Global(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(Yn _ _ _ _ _ _ ToDepth(Yn _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(Yhjk m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yi guestFn_increment_nonce)in Id;subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaO _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(Yn _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yo;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg
ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YiR _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qav.Yae _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R
q xs b rt out upper key watch frame owns M Base0(Yn _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name
ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\
journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Words.
End Qdxh.
Module Qdxi.
 
Import QcjU QZR QtH QkZ Qcjc QY4 QqS Qgc QgJ QdxJ QdxL QdxQ Qu0 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import QclT QcGE Qic Q1W Qaj Qb8 QdX Qai QG Qu0.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaW Qa9 Qaq Qas QaQ QU Qae Qtn Qb9 Qbq Qcj QbA.
Import QAX QCK Qci3 Q4x Qb3M Qa6 QcGe QTJ Qa3 Qap Qad QDD QOH QTE Qyd Qao Qbn Qcy Qb3i Qu0.
Section Words.
Context {YiI:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):=
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\
(forall tab xs u p loc sh o t,reached body call(YkA tab)u ->YN(YkA tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(Yn _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjw en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yo z h)by(unfold Yo;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog
_ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Yki.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qdxi.
Module Qdxj.
 
Import QcjU QZR QtH QkZ Qcjc QY4 QqS Qgc QgJ QdxJ QdxL QdxQ Qu0 Qe9 Qah Qno Qc7 Qao.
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
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Import QKZ QiI Qb6 QcI QlS Qn7 QhH Qij Qse Qod QuN QfM Qcn Qag Qdz QbKy QqS QcF.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Opaque evaluate Yh guestAst.
Import QclT QcGE Qic Q1W Qaj Qb8 QdX Qai QG Qu0.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF Qu0.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1 Qu0.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Import QcGE QZi QbKy QcGF.
Import QAX QCK Qchv Qb9M QeJ Qb3O Qa6 Qga QbI0 QaF3 Qe2 Qdj Qap Qad QcGe Qb3o QZ QdX.
Section Words.
Context {YiI:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YJ<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->opened_child_layout after ev ->reached Yay after YaY depth ->Yy depth=Yy after ->reached YaY depth YaI en ->reached YaI en after_block_read s ->
(forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yh)as C.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
pose proof(Yn _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YP _ _ C _ _ Hit)as Code.
destruct(Y2B s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybc(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(Yn _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower Yay after msg packet after_block_read s w D Origin(Yn _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yj in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Yki).
pose proof(Y4N input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns
Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YjW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yhw after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key YqG)(functions guestAst)=true/\
keeps_key journal_key YqG after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow)
(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yar _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeq9 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v
D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(YdY s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yhw after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yo in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w
Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))
(Yar _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YUd s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts))
(fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YOo t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YE9 _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y24 depth s _(YP _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf61 input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit
ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End Qdxj.
Module Qdxk.
 
Import QZg QcjU QcjV QcjW Qcjb Qcjc Qcja QcyN QcyO QaD QdxJ QdxL QdxM QdxN QdxO QdxP QdxQ Qdxi Qdxj.
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap Q9B Qjz QaK.
Import QdxJ QdxR.
Section Words.
Context {YiI:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Yay after ->wrapper_packet_origin start lower Yay after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after YaY depth ->Yy depth=Yy after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->owns fence(w2n first-w2n fence) ->
(forall en,reached YaY depth YaI en ->Yge en(frame+n2w 112)%w) ->YjKa start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->QdxR.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yj after frame 112=Word msg ->forall site f args x body ls rt o y,YDt f=true ->YN site f args ->reached YaY depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yaf o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(Yn _ _ _ _ _ _(YrR after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycg depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yal _ _(proj1 active_writer_table)YaY depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YDt in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd3i depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yj in*;rewrite Mem;exact NZ)ltac:(unfold Yj in*;rewrite Mem;exact Env)ltac:(unfold Yj in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yh(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbN YaY depth site x _ args YaI ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(Yn _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbN YaY depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore
input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower Yay after p sub Decls Begin Origin(Yn _ _ _ _ _ _ At Sub)
(path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbN YaI call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore
input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(Yn _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(Yn _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last Qgg.Ysw fn setloc out result CoverR Rec MapA(or_introl eq_refl)
(read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qgg.Ysw
Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YR guestAst _ s0 Decls))).
pose proof(Yn _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns
a last fn setloc out result CoverR Rec Map0(Yn _ _ _ _ _ _ Root Visit0)
(wrapper_path_key input ctxt s0 k lower Yay after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YfqD u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End Qdxk.
Module Qdxl.
 
Import Qcjg Qcji QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac QdX Qan Qcjh QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QciC Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz.
Import Qb4 Qdt QSR QbP.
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
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QdX Qan QcyI QgF QaR QaM Qai Qic QQN.
Import QLF Qt4 QYQ Qky QbJx QZg Qbg.
Import QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap QcyL QcyK QZg Qu0 QPE QckY Qdj QdxJ Qdxh.
Open Scope N_scope.
Import QPE Q9B QcyP QcyL Qcjj QcjU Qcjk QZg QcyK QaE Qat QM5 Q0z QHN QdxJ QdxL QdxS Qdxh Qdxk.
Section Words.
Context {YiI:MessageWords}.
 
Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->reached QG.entry_call start Yay p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->Yei tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc6(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Yki _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjKc start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,Yei tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->Yy s=Yy q ->memaddrs s=memaddrs q ->be s=be q ->Yei tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(YaL YI preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YBp p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(Yn _ _ _ _ _ _(YrR p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached YaY depth YaI en ->Yge en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycp _ _ _ U P)as(Up&Pp).
refine(Yug start p depth en cut child _ M(Qav.Yae _ _ _ D)Up Pp(Yn _ _ _ _ _ _ Root(YrR p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yyd p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End Qdxl.
Module Qdxm.
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG.
Import QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyM QcyQ Q9A Qclp QdxJ Qdxl QdxK.
Import Qaf QkT QgI QRP QdT Qj4 Q2D QaM QdxC.
Section Words.
Context {YiI:MessageWords}.
 
Theorem YlyY input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->YbY start cut ->reached QG.entry_call start Yay p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached Yay p Yce x ->evaluate(Yq0,z)=(None,x) ->Yy z=Yy s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 ->
(YF x child ->forall m,Yj u child 112=panSem.Word m ->~YiC u m ->Yfvy u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)start v/\
fee_rows msg tx log fence v/\YF x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(YaE _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjKd input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YQ _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YgM s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycp _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YTk(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YlyT input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(Yn _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgM x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YlyR Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site)
(conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yi guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yar _ _ Cl(Yi guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qdxm.
Module Qdxn.
 
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG.
Import QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyM QcyQ Q9A Qclp Qdxl QdxK.
Import Qaf QkT QgI QRP QdT QdxJ Qd2Z Qd2I Qd2d Qd2e Qu0.
 
Import Qj4 Q2D QaM QdxC.
Section Words.
Context {YiI:MessageWords}.
 
Theorem YlyZ input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->YbY start cut ->reached QG.entry_call start Yay p ->YAR start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAQ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached Yay p Yce x ->evaluate(Yq0,z)=(None,x) ->Yy z=Yy s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->forall u z0 r,reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->cut<=clock z0 ->
(YF x child ->forall m,Yj u child 112=panSem.Word m ->~YiC u m ->Yfvy u) ->forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start v/\
fee_rows msg tx log fence v/\YF x child/\Yj x child 112=panSem.Word msg.
Proof.
intros D start U P Seeds Rp Orders Open KeptP Prep PX Store Same Snap Txs u9 z0 r Site SameU Body Finished Cut Raw site0 v0 args0 At1 Here1.
set(Live:=Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
assert(Tx:clock z0<=clock x).
{ pose proof(YaE _ _ _ _ Site)as T1;pose proof(evaluate_clock _ _ _ _ Body)as T2;lia. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&_).
destruct(YjOO input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child
D U P Nib SpPl PlBs Protect Geo BsKey KeyLog Room Span Rp Open Prep Ts)as((LiveS&Fields&FeeN&_&Active) &_&Cells&_).
assert(FeeS:fee_rows msg tx log fence s).
{ split;[exact(proj1 FeeN)|split;[exact(proj2 FeeN)|]].
apply(message_words_keep p s msg);[|exact KeptP].
intros i I;apply Cells;unfold message_offsets in I;cbn in I;intuition lia. }
destruct Open as(Origin&Names&_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjKd input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;apply Protect;left;exact I0).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by exact Protect.
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YJ<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Yce x)by exact(Yn _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YQ _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YgM s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
enough(Both:Live v0/\Rows v0).
{ exact(conj(proj1 Both)(conj(proj2 Both)(conj ActiveX(eq_trans Slot(proj1(proj2 Fields)))))). }
destruct(Ycp _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
rename u9 into u.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x u SameU LiveX)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals x);exact ActiveX. }
assert(SlotU:Yj u child 112=Yj s child 112).
{ exact(eq_trans(f_equal(fun q=>Yj q child 112)SameU)Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
s x u hp child LiveS HF SameU SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
u child cut(path_mapped _ _ _ _ Mx Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(Yn _ _ _ _ _ _ PX Site)as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k u cut D eq_refl U P(Yn _ _ _ _ _ _ RX Site)O(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Mx Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
assert(Emit:forall rn,YTk(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(YlyT input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(Yn _ _ _ _ _ _ RX Site)SameU Body Finished ltac:(lia) (Raw ActiveX)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YgM x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(YlyR Step u z0 v0 r cut site0 args0 _(path_mapped _ _ _ _ Mx Site)
(conj LiveU(FrameRows x u SameU LiveX FeeX))Body Cut _ _ At1 Here1).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yo;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yi guestFn_move_ether)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yi guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient
D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ RX Site)Visit)Room Cover BsKey KeyLog
Sn Rc QS QR(fun q R=>Names _ q(Yn _ _ _ _ _ _ FromP(Yn _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YP _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yar _ _ Cl(Yi guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End Qdxn.
Module Qdxo.
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0 Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE Qk6 QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import Q9B QZg Qad QaL Qiz Qak QaG QbG QaD QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI Qczh Qd2b Qd2I Qd2Z Qd2d Qd2e Qd2l Qd2k QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0 Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE Qk6 QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import Q9B QZg Qad QaL Qiz Qak QaG QbG QaD QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF Qh6.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0 Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE Qk6 QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import Q9B QZg QMY Qad QaL Qiz Qak QaG QbG QaD Qse QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qdg QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI Qa4 Qfe Qdm Qfn QCb Qdj Qe2 QdL QaK Qah QaX QdAS QdBp Qd5p QuC Qcb.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qbl Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF QoD Qbo QuE Qdo.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee QeH QY QT QU Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ QZ Qap Qbg QaF Qaj Qvc Qm5 QjX QQ Qab QBm Qai QJ Qac QDh Qaa Qm3 QN QkC QdC QG Qae Qbf Qad Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN Qb6 QJj Qaf Qgw QAn Qmv QNi Qa2 Qmy Qao Qjq Qj0 Qak.
Import QaL QaG SiteTracker QqA QvA QCd QFa Qau Qj4 QbS.
Import QyW QRT QSc QjK Qli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax Qdu QdG Qaf Qao QJ QN Qam QHO Qa6h Qa6q Qa2j QaAI Qgd Qbj Qbw QdWZ Qj8 QaU QacO Qbu Qah.
Import IRBackCapBuilderShift QG5 Qd5p Q2D QdBr Qd2b Qd2Z QPE Qmi Qbe QkT Qci.
Import QdW8 QdWa QdxC QdxJ QdxK QduZ QdxG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
 
Theorem Ylya(en:T):code en=Yh ->
(forall c x args,reached prologue en c x ->YN c(strlit "run_precompile")args ->frame_values x) ->pairs_ok prologue en.
Proof.
intros C Values.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YN1)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl);exact(Values c x args At Here)].
Qed.
 
Theorem Ylyb input ctxt s0 k(x u z0 p:T)r msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(0+1) ->YC QG.entry_call start(0+1) ->YbY start(0+1) ->YjXh start(1+1) ->2+1<=clock z0 ->Y9C start x p msg \/Yaou start x p msg ->reached Yce x prologue u ->Yl u=Yl x ->evaluate(prologue,u)=(r,z0) ->r<>Some panSem.Error ->
(forall child m,YF x child ->Yj u child 112=panSem.Word m ->~YiC u m ->Yfvy u) ->w2n msg+176<=scratchStart/\
forall site v args,reached prologue u site v ->YN site(strlit "run_precompile")args ->exists child,YF x child/\Yj x child 112=panSem.Word msg/\Yj v msg 96=Yj p msg 96.
Proof.
intros D start U P Seeds Ret2 Late Cases Pro Same Run NoErr Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YaE _ _ _ _ Pro)as Tu.
pose proof(evaluate_clock _ _ _ _ Run)as Tz.
destruct(Ycp _ _ _ U P)as(U2&P2).
set(W:=(fun i v=>v=Yj p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
destruct Cases as[Launch|Launch].
- assert(Seeds2:YbY start(1+1))by(intros high H;apply Seeds;lia).
destruct Ret2 as(Systems&Txs&Rest&_).
destruct(YjOK input ctxt s0 k 1 x p msg D U2 P2 Systems Txs Rest ltac:(lia)Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(YjOP start(1+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
split.
{ pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qdxn.YlyZ W input ctxt s0 k(1+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x f
D U2 P2 Seeds2 Rp Orders OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia)
(fun Ac=>fun m Hm=>Above f m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists f;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
- destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same0&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc&Mc&Enter&Route).
pose proof(YaE _ _ _ _ PX)as Tpx.
destruct(Yjx3 input ctxt s0 k 1 p msg child D U2 P2 Ret2 ltac:(lia))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS).
{ exists o,ls,rt,t,w,lw,sc,els.
exact(conj Ro(conj Ent(conj Open(conj Ep(conj Mo(conj Mw(conj Men(conj Gen(conj WP(conj EP(conj Rc(conj Enter Route)))))))))))). }
split.
{ pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Max;lia. }
intros site v args At Here.
destruct(@Qdxm.YlyY W input ctxt s0 k 1 bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x child
D U P Seeds Rp OpenS K Prep PX Store Same0 Snap Txs0 u z0 r Pro Same Run NoErr ltac:(lia)
(fun Ac=>fun m Hm=>Above child m Ac Hm)site v args At Here)as(_& (_&_&Words) &A&C112).
exists child;split;[exact A|split;[exact C112|]].
unfold words_kept,kept_words,W in Words;exact(Words 96 ltac:(unfold message_offsets;cbn;auto)).
Qed.
End Qdxo.
Module Qdxp.
 
Import QdX Qan QcyI QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QZg Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcyK QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation initial_dispatch_sites:=(QcyK.initial_dispatch_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Theorem Ylyc input ctxt s0 k(after last:S)rv frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->opened_child_layout after frame ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YE bs)(Yc6(YE bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yj after frame 112=Word msg ->Ydf after frame msg ->YrP after msg bs ->YNu after msg stop ->w2n stop<=scratchStart ->evaluate(Yay,after)=(rv,last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yj depth frame 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Facts:YrP en msg bs/\Yj en frame 168=Word w/\Yys en msg w).
{ refine(Yfq7 depth en frame msg bs w Md Cur Cells Rec DepthLink _
ltac:(unfold Yj;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yj in*;rewrite Mem;auto.
- unfold Yys,Yj in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(Yfpq depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbN YaY depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(Yn _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaO _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yj depth msg 8=Word te/\Yj depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd3i depth x frame msg te q(proj1 Md)Cur(Ycg depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns
after c Rec Region M(f_equal snd Copy) (YbD _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock)
(conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qdxp.
Module Qdxq.
 
Import Qcjg Qcji QOe QO0 QGM Q6O QVw QtK QbQ Qjn Qbn QcY Qac QdX Qan Qcjh QgF QaR QaM Qai Qic QQN QLF Qt4 QYQ Qky QbJx QciC Qbg QzP QLi QR3 QEF QDD QS4 Qgg QdB Qci8 Qyd Qci9 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse Qci2 Qdz Qb4 Qdt QSR QbP.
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
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap QdX Qan QcyI QgF QaR QaM Qai Qic QQN Qu0 QYQ Qky QbJx QZg Qbg Q00 Qyd QY4 QaA Qar Qaz QMY Qdz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap QcyL QcyK QZg Qu0 QPE QckY Qdj QXi Qcm7 QczM.
Open Scope N_scope.
Import QPE Q9B QcyP QcyL Qcjj QcjU Qcjk QZg QcyK QaE Qat QM5 Q0z QHN QXi Qcm7 Qcz0 Qcz7 QczM QczP QczQ QczR.
 
Section Reads.
Context {reads:ReadPieces}.
 
Theorem Ylyd input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p depth finish last:S)rv child raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->reached QG.entry_call start Yay p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(Yay,p)=(rv,last) ->cut<=clock last ->reached preparation p YaY depth ->Yy depth=Yy p ->evaluate(YaY,depth)=(Ydy raised v,finish) ->cut<=clock finish ->depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)finish.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time To Entry Body T.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yc6(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Yki _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child
D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack
PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(Qdxp.Ylyc start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p last rv child
D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target
Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as(Sa&Sb).
assert(Sites:YjKa start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child).
{ split.
- intros d Hit;exact(Sa d(Yn _ _ _ _ _ _(YrR p)Hit)).
- intros d en Hit;exact(Sb d en(Yn _ _ _ _ _ _(YrR p)Hit)). }
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child
M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
pose proof(Yn _ _ _ _ _ _(YrR p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Order:forall en,reached YaY depth YaI en ->Yge en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycp _ _ _ U P)as(Up&Pp).
refine(Yug start p depth en cut child _ M(Qav.Yae _ _ _ D)Up Pp(Yn _ _ _ _ _ _ Root(YrR p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Body);pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _(YrR p)To));lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yyd p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body ltac:(destruct raised;simpl;auto)ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child
D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
exact End.
Qed.
End Reads.
End Qdxq.
