From Candidate Require Import ProofBatch0140 ProofBatch0046 ProofBatch0021 ProofBatch0095 ProofBatch0059 ProofBatch0006 ProofBatch0023 ProofBatch0037 ProofBatch0034 ProofBatch0078 ProofBatch0001 ProofBatch0024 ProofBatch0000 ProofBatch0039 ProofBatch0012 ProofBatch0007 ProofBatch0052 ProofBatch0132 ProofBatch0061 ProofBatch0013 ProofBatch0119 ProofBatch0125 ProofBatch0069 ProofBatch0067 ProofBatch0068 ProofBatch0054 ProofBatch0029 ProofBatch0011 ProofBatch0002 ProofBatch0003 ProofBatch0045 ProofBatch0040 ProofBatch0053 ProofBatch0032 ProofBatch0047 ProofBatch0070 ProofBatch0041 ProofBatch0038 ProofBatch0114 ProofBatch0074 ProofBatch0075 ProofBatch0036 ProofBatch0051 ProofBatch0057 ProofBatch0139 ProofBatch0076 ProofBatch0060 ProofBatch0025 ProofBatch0044 ProofBatch0026 ProofBatch0035 ProofBatch0020 ProofBatch0028 ProofBatch0014 ProofBatch0082 ProofBatch0005 ProofBatch0065 ProofBatch0050 ProofBatch0073 ProofBatch0056 ProofBatch0010 ProofBatch0081 ProofBatch0018 ProofBatch0055 ProofBatch0137 ProofBatch0096 ProofBatch0080 ProofBatch0077 ProofBatch0062 ProofBatch0089 ProofBatch0102 ProofBatch0088 ProofBatch0085 ProofBatch0098 ProofBatch0063 ProofBatch0092 ProofBatch0049 ProofBatch0131 ProofBatch0127 ProofBatch0124 ProofBatch0118 ProofBatch0097 ProofBatch0104 ProofBatch0129 ProofBatch0116 ProofBatch0130 ProofBatch0133 ProofBatch0138 ProofBatch0134 ProofBatch0106 ProofBatch0087 ProofBatch0120 ProofBatch0091 ProofBatch0135 ProofBatch0126 ProofBatch0117 ProofBatch0022 ProofBatch0072 ProofBatch0090 ProofBatch0093 ProofBatch0083 ProofBatch0111 ProofBatch0115 ProofBatch0103 ProofBatch0058 ProofBatch0019 ProofBatch0105 ProofBatch0128 ProofBatch0123 ProofBatch0112 ProofBatch0079 ProofBatch0042 ProofBatch0004 ProofBatch0094 ProofBatch0084 ProofBatch0121 ProofBatch0066 ProofBatch0100 ProofBatch0122 ProofBatch0086 ProofBatch0136 ProofBatch0064 ProofBatch0109 ProofBatch0071 ProofBatch0043 ProofBatch0110 ProofBatch0107 ProofBatch0101 ProofBatch0099 ProofBatch0009.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Stdlib Require FunctionalExtensionality PropExtensionality.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qcrl.
Import QcrK QcrJ.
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
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A QcrL Qcm Qb2 Qfx Q44 QMu QMt Qqt QPm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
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
Import QcrN Qu3 QcrQ QCN QcrP Q4F QHh Qzw QtE QcJN QAV QB0 QR0 QQP QGm QZO Qcrk QSE Qv1 QCR QZu QZt QaR QaA.
Import FunctionalExtensionality PropExtensionality.
Import QcI Qas Qic QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition region:=word 64->N->Prop.
Definition protected_regions(base:region)(extras:list region):region:=fun b len=>base b len \/exists X,List.In X extras/\X b len.
 
Definition YjGx(bs pl log msg a:word 64):Prop:=w2n pl<=w2n a/\(w2n a+8<=w2n bs \/w2n bs+80<=w2n a) /\~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg.
 
Definition message_writers(start:S)lower(bo arr pl rows n bs c tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64):Prop:=forall(extras:list region)(watch:word 64->Prop),let owns:=protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)extras in(forall a,watch a ->(exists b len,owns b len/\YB b len a) /\YjGx bs pl log msg a) ->
(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\
YjG3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\
YjG4 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
 
Definition YjGy(start:S)(bs pl log tx a:word 64):Prop:=
(w2n pl<=w2n a \/(QuA.YdN start a/\w2n a+16<=w2n pl)) /\
(w2n a+8<=w2n bs \/w2n log+YJ<=w2n a) /\~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n tx.
 
Definition YjGz(site:S)(a:word 64):Prop:=forall world item,YaC site world item ->forall b len,YZ item b len ->YV a 8 b len.
 
Definition message_site(start site:S)lower(msg:word 64):Prop:=reached QG.entry_call start YcP site/\lower+1<=clock site/\
exists ls,QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One/\
Ya(set_locals ls(dec_clock site))(strlit "msg")msg.
 
Definition writer_piece(start site:S)(base:word 64->N->Prop)(bs log tx b:word 64)(len:N):Prop:=
(24<=len/\((w2n log+YJ<=w2n b/\w2n b+len<=w2n tx) \/(QuA.YdN start b/\w2n b+len<=w2n bs))) /\
(exists b0 len0,base b0 len0/\w2n b0<=w2n b/\w2n b+len<=w2n b0+len0) /\
forall world item,YaC site world item ->forall c k,YZ item c k ->YV b len c k.
Definition writer_watch(start site:S)(base:word 64->N->Prop)(bs log tx:word 64)(watch:word 64->Prop):=forall a,watch a ->exists b len,writer_piece start site base bs log tx b len/\YB b len a.
Definition YjH0(start site:S)lower(bo arr pl rows n bs c tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64):Prop:=message_site start site lower msg ->forall(extras:list region)(watch:word 64->Prop),let owns:=protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)extras in
writer_watch start site owns bs log tx watch ->
(forall a,watch a ->(exists b len,owns b len/\YB b len a) /\YjGy start bs pl log tx a/\YjGz site a) ->
(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\
YjG3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\
YjG4 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
Lemma region_same(one two:region):(forall b len,one b len<->two b len) ->one=two.
Proof.
intro H;apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;exact(H b len).
Qed.
 
 
 
Theorem YjH1 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first(owns:region)(watch:word 64->Prop):YjH0 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first ->message_site start site lower msg ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->writer_watch start site owns bs log tx watch ->
(forall a,watch a ->(exists b len,owns b len/\YB b len a) /\YjGy start bs pl log tx a/\YjGz site a) ->
(sourceBase<=w2n ptr ->YjG1 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\
YjG3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\
YjG4 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
Proof.
intros W At Cover Regions Quiet.
assert(E:protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)[owns]=owns).
{ apply region_same;intros b len;split;[intros[O|(X& [<-|[]] &O)];auto|intro O;right;exists owns;split;[now left|exact O]]. }
pose proof(W At[owns]watch)as H;cbv zeta in H;rewrite E in H;exact(H Regions Quiet).
Qed.
 
Theorem YjH2 start lower site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:w2n pl+64<=w2n bs ->w2n raw+24<=w2n tx ->w2n stable+24<=w2n tx ->
(forall a v,held a v ->w2n a+8<=w2n tx) ->YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->message_site start site lower msg ->(forall a,Y3B pl bo raw stable held a ->YjGz site a) ->writer_watch start site owns bs log tx(Y3B pl bo raw stable held) ->YjH0 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first ->YjG6 start lower bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held.
Proof.
intros PlBs Rtx Stx Htx(_&_& (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&_) &_&_&Order)At Away Regions W.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_&_&_&HeldAt).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
refine(YjH1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W At Cover Regions _).
intros a Wa.
assert(Fits:w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ refine(YjG5 bo arr pl rows n bs raw stable tx log buf floor msg fence first owns held Geo KeyTx KeyBo PlBs _ Cover Rec _ _ a Wa).
- lia.
- intros l[-> | ->];[assert(In:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto.
- intros p v H;split;[exact(HeldAt p v H)|exact(HeldTop p v H)]. }
destruct Fits as(F1&F2&F3&F4&F5).
split;[exact F2|split;[|exact(Away a Wa)]];split;[left;exact F1|].
enough(GoalBand: (w2n a+8<=w2n bs \/w2n log+YJ<=w2n a) /\w2n a+8<=w2n tx)by exact(conj(proj1 GoalBand)(conj F3(conj F4(proj2 GoalBand)))).
destruct Geo as(G1&G2&G3&G4&G5).
assert(Bmsg:w2n msg<dimword 64)by apply w2n_lt.
assert(BoOff:forall off,off<=72 ->w2n(bo+n2w off)%w=w2n bo+off)by(intros off O;apply Yq;lia).
assert(PlOff:forall off,off<=56 ->w2n(pl+n2w off)%w=w2n pl+off)by(intros off O;apply Yq;lia).
assert(Head:forall l,l=raw \/l=stable ->header_word l a ->w2n log+YJ<=w2n a/\w2n a+8<=w2n tx).
{ intros l Which(off&O& ->).
assert(L:w2n bo+88<=w2n l/\w2n l+24<=w2n msg).
{ destruct Which as[-> | ->];[assert(In:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto. }
assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yq;lia).
rewrite E;destruct Which as[->| ->];lia. }
destruct Wa as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];[rewrite PlOff by lia|rewrite PlOff by lia|rewrite BoOff by lia|rewrite BoOff by lia];lia.
- subst a;rewrite BoOff by lia;lia.
- subst a;rewrite BoOff by lia;lia.
- subst a;rewrite BoOff by lia;lia.
- destruct(Head raw(or_introl eq_refl)E);lia.
- destruct(Head stable(or_intror eq_refl)E);lia.
- pose proof(Htx a v E);destruct(HeldAt a v E)as(b&len&_& (C1&_) &L1&_);lia.
Qed.
 
End Qcrl.
Module Qcrm.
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
 
Theorem regions_at_environment input ctxt s0 k first en m e lower bs pl rows n bo arr c rcs(V:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->Yj first bo 32=Word rcs ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+52<=w2n bo ->YkJ bo arr pl rows n bs(fun x=>x=c)en ->Yj en bo 24=Yj first bo 24 ->Yo0 en bs bo arr ->
(exists u,Yo en u/\forall b len,V b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n u) ->Yuq en bs(fun items=>forall r,List.In r items ->Yaw V r) ->exists tx log buf,Yo en tx/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
Ycy bs pl rows n bo arr tx log buf V e/\
forall b len a,V b len ->YB b len a ->memory e a=memory en a.
Proof.
intros D start U P At Fresh Path Time Mf Output Rcs Low Sponge Bo Arr Code CodeBo Inv Word Rows(u&Hu&Room0)VRows.
assert(Room:forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n u)by(intros b len O;destruct(Room0 b len O)as(R1&R2&R3);change(2701132496<=w2n bs)in Sponge;split;[lia|split;assumption]).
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
ltac:(intros b len[[[(_&O)|O]|(-> &_)]|(-> &_)];[exact O|pose proof(proj1(Room0 b len O));lia|lia|lia])ltac:(intro Lo;left;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(Le&WordsE).
exists ts,log,buf.
pose proof Le as(Ge&BoundE&_).
pose proof Ge as(he&_&_&He&_&LimE&_&_&_&TsE&_).
split;[exact HenTs|split;[exact TsE|]].
assert(Lve:Ycy bs pl rows n bo arr ts log buf V e)by exact(YjGQ e bs pl rows n bo arr ts log buf reg V InV Le).
split;[exact Lve|].
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
pose proof(proj1(proj2 Lalloc)key Heap)as BoundA.
pose proof(w2n_lt ts)as Small.
assert(SpLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjGO start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
assert(Keep:forall b len a,reg b len ->YB b len a ->w2n bo<=w2n a ->w2n(YE bs)+52<=w2n a ->
(w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n ts ->w2n a+8<=w2n key ->memory e a=memory m a).
{ intros b len a O A L1 L2 L3 L4 L5.
rewrite(WordsE b len a O A ltac:(lia) (or_introl L1)L2),(Recover a ltac:(lia)L5);exact(WordsA a L3 ltac:(lia)). }
intros b len a O A.
destruct(Room0 b len O)as(R1&_&_);pose proof(Early b len O)as R3;pose proof(BoundA b len ltac:(left;right;exact O))as(_&_&R4);destruct A as(A1&A2).
rewrite(Keep b len a(InV b len O)(conj A1 A2)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
destruct(YtW start en m lower M B Site U P Te Fresh)as(top&Htop&_&_&_&_&FreshWords).
assert(top=ts)by(unfold Yo in Htop,HenTs;rewrite HenTs in Htop;now injection Htop);subst top.
apply FreshWords;unfold sourceBase in SpLow;lia.
Qed.
 
Theorem YjH3 input ctxt s0 k lower b en site bo arr pl rows n bs c rcs(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n c+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->w2n(YE bs)+52<=w2n bo ->mapped b ->YnC start b bo arr ->Yj b bo 32=Word rcs ->reached QG.entry_call start Yai en ->Yga b bo arr pl rows n bs c en ->reached Yai en YcP site ->
(exists e,Y4S start site e(lower+1)) ->
(exists u,Yo en u/\forall b len,X b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n u) ->Yuq en bs(fun items=>forall r,List.In r items ->Yaw X r) ->exists tx,Yo en tx/\FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
Yuq site bs(fun items=>forall r,List.In r items ->Yaw X r) /\
forall b len a,X b len ->YB b len a ->memory site a=memory en a.
Proof.
intros D start U P Sponge Bo Arr Low Code CodeBo Mb Seed Rcs At(_&Inv&Word24&RowsEn)Hit(e&Route)Room Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yai pre YcP site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjGY start en pre site M At PreAt Hit PreSite)as<-.
destruct(regions_at_environment input ctxt s0 k b en mid e lower bs pl rows n bo arr c rcs X
D U P At Fresh ToE ltac:(lia)Mb Seed Rcs Low Sponge Bo Arr Code CodeBo Inv Word24 RowsEn Room Rows)as(tx&log&buf&Hen&TsE&Layout&Words).
destruct Frame as((eh&top&Eh&Top&Span) &_&Dom&Byte&Keys).
destruct Room as(u&Hu&Room).
assert(u=tx)by(unfold Yo in Hu,Hen;rewrite Hu in Hen;now injection Hen);subst u.
pose proof Layout as(_&Bound&_).
exists tx;split;[exact Hen|split;[rewrite(Keys(strlit "ts")(or_introl eq_refl));exact TsE|split]].
- exact(YjGK e site bs pl rows n bo arr tx log buf X eh Layout Eh Dom Byte(fun a A B=>Keep eh a Eh(N.le_trans _ _ _ Sponge A)B)).
- intros b0 len a O A.
destruct(Room b0 len O)as(R1&_&_);destruct(Bound eh Eh b0 len O)as(_&_&R3);pose proof A as(A1&A2).
rewrite(Keep eh a Eh ltac:(lia)ltac:(lia));exact(Words b0 len a O A).
Qed.
End Qcrm.
Module Qcrn.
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
Import QPw Q5o Q5y Q5m Q5a Q3b QCE Q4U QCm QSt Q0n Q5n Q1s Q4R QUI QAt Q5b Q2s QdN Qbu Qbn QaU Qbe Qbt QLH Q3J QGn Q5W Q6k QLG Q3N Qzw QpT QED QdJ Qbi Qts QB0 QvU Q6w Q5x QvP Qcb Q39 QcI QTf QRk QQO Q4o QDp QOm QbG QUu QM4 Qwu QPb QSx QXF QSv QCR Qjk Qdt Qny QqA QMn Qod Q2u QTV Qjn QRx Qmi QSS QP9 QQs QHh QYd QIz QFE Qtn QGe QAp Q4D QZt QJq Q4b QZu QT0 QSE Q0A QcrL Qcm Qb2 Qfx Q44 QMu QMt Qqt QPm QGm Qur QJp QN6 Q5M Qff QfA Qb7 Qlg Qbs Qdw QZN QCN QcrM QcFR QcEY Qcj Qdc QFl QLK Qa4 Qea QlH QHN QST QHr QuR QtJ QjR QdQ Qc2 Qud Qmr Qvi Qxt QMX QIL.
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
Import QcrN Qu3 QcrQ QCN QcrP Q4F QHh Qzw QtE QcJN QAV QB0 QR0 QQP QGm QZO Qcrk QSE Qv1 QCR QZu QZt QaR QaA.
Import FunctionalExtensionality PropExtensionality.
Import QboD QA6 QsL Qcrl Q0A Qcri Qcrm Qcrj QcrM QcrL QGm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjH4:forallb(Qag.entry_ok(Yag false)Yhr)(functions guestAst)=true/\True.
Proof. split;[vm_compute;reflexivity|exact I]. Qed.
Lemma YjH5:keeps_key(strlit "bal_accounts")Yhr Yai=true/\keeps_key(strlit "bal_accounts")Yhr Ybf=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjH6:keeps_key(Yag false)Yhr Yai=true/\keeps_key(Yag false)Yhr Ybf=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Lemma YjH7 start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held(X:word 64->N->Prop):YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->Yuq site bs(fun items=>forall r,List.In r items ->Yaw X r) ->
(forall b len,X b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(fun b len=>owns b len \/X b len) (fun p v=>held p v \/(exists b len,X b len/\YB b len p) /\v=memory site p).
Proof.
intros(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) &
(Tables&Cold&Stor&ScanSeed&Warm&Rest) &Links& (Sl1&Sl2&Sl3&Sl4&Sl5&Sl6&Sl7&HeldV) &Order)Rows Size.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&O1&O2&O3&O4&O5&HeldAt).
pose proof Geo as(G1&G2&G3&G4&G5).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_&_&Bs&Ts&_).
split;[exact Layout|split;[|split;[|split;[|split;[exact Links|split]]]]].
- exact(conj Sender(conj SenderCell(conj SenderAl(or_introl SenderOwn)))).
- split;[intros b len In;left;exact(Cover b len In)|split;[left;exact Rec|split;[|split;[exact RawTop|split;[exact StTop|]]]]].
+intros b len In;destruct(Vs b len In);split;[now left|assumption].
+intros p v[Hv|((b&len&In& (_&A2)) &_)];[exact(HeldTop p v Hv)|destruct(Size b len In);lia].
- split;[|exact(conj Cold(conj Stor(conj ScanSeed(conj Warm Rest))))].
refine(YjGG(set_locals ls(dec_clock site))bs tx msg fence first owns X Tables Warm _ Rows _).
+exact(proj1(proj1 Links bs tx Bs Ts)).
+intros b len In;destruct(Size b len In)as(X1&X2&X3);split;[lia|split;assumption].
- split;[exact Sl1|split;[exact Sl2|split;[exact Sl3|split;[exact Sl4|split;[exact Sl5|split;[exact Sl6|split;[exact Sl7|]]]]]]].
intros p v[Hv|(_& ->)];[exact(HeldV p v Hv)|reflexivity].
- refine(conj MsgP(conj Geo(conj KeyBo(conj KeyTx(conj O1(conj O2(conj O3(conj O4(conj O5 _))))))))).
intros p v[Hv|((b&len&In&A) &_)].
+destruct(HeldAt p v Hv)as(b&len&O&R);exists b,len;split;[now left|exact R].
+destruct(Size b len In);exists b,len;split;[now right|split;[exact A|lia]].
Qed.
 
Theorem YjH8 input ctxt s0 k lower out0 en caller cut b env fee site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held hp hdir parts records zones index:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yai en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yai en Yeu caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->YnC start b bo arr ->Yj b bo 32=Word rcs ->
(forall pub count,reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached Yai en YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->YdW start caller bs arr ->YLB start site(lower+1)bs ->YIe site ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->YLY start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->YjG6 start lower bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->let V:=YiH raw rdata rcap stable sdata scap in
let X:=YjGo en hdir parts records zones index in
Yo en hp ->w2n hp<=w2n packet ->YcM en hp hdir parts records zones ->
(forall b len,V b len ->Ycx parts records zones b len) ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx index)) ->YaB en hp index ->Yaw V index ->
(forall b len,X b len ->owns b len) ->
(forall b len a,X b len ->YB b len a ->held a(memory site a)) ->
(forall b len a,X b len ->YB b len a ->memory site a=memory en a) ->YjGq ret bs arr tx msg V ->Yivm start caller bo arr pl rows n bs/\QEv.Yivj start caller bo arr pl rows n bs/\
memory caller(bo+n2w 32)%w=Word rcs/\
(forall a,YgR pl bo a ->memory caller a=memory site a).
Proof.
intros D start U P Seeds Digit Nib Sponge PlBs Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache(env0&pl0&rs0&n0&bo0&arr0&tx0&log0&buf0&Via&TsS&JS&Packet)FeeLinks Env Fee Fd(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) &
(Tables&Cold&Stor&ScanSeed&Warm&SenderReg&Empty&Dest&Safe) & (Links&Inv&Names&BufG) &Slots&Order)
(Joint&Create&Sources)V X Hen HpP Den Prot NmE ReadyE IxV XOwn XHeld XSite CacheR.
set(watch:=Y3B pl bo raw stable held)in*.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Under)Site)as RootS.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_&_&_&HeldAt).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
assert(tx0=tx)by(pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Q&_);change(FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx))in Q;rewrite TsS in Q;now injection Q).
assert(log0=log)by(pose proof(proj1 Names)as Q;change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Q;rewrite JS in Q;now injection Q).
subst tx0 log0.
assert(Owner:Yzm site tx log).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BsS&_).
destruct Geo as(G1&G2&G3&G4&G5);exact(proj2(FeeLinks bs tx log BsS TsS JS ltac:(lia)ltac:(lia))). }
assert(Fits:forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YB b len a) /\
~(w2n log<=w2n a<w2n log+YJ) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ refine(YjG5 bo arr pl rows n bs raw stable tx log buf floor msg fence first owns held Geo KeyTx KeyBo PlBs _ Cover Rec _ _).
- lia.
- intros l[-> | ->];[assert(In:YiH raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:YiH raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto.
- intros p v H;split;[exact(HeldAt p v H)|exact(HeldTop p v H)]. }
destruct(wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)key msg ptr tx log buf dir floor fence first owns watch
D U P Seeds Digit Nib Sponge ltac:(lia)ltac:(destruct Geo as(_&_&G3&_);lia)Links env0 Via Owner(ex_intro _ pl0(ex_intro _ rs0(ex_intro _ n0(ex_intro _ bo0(ex_intro _ arr0(ex_intro _ buf0 Packet))))))Sender SenderCell SenderAl SenderOwn Cover Fits RootS Enter Body Tr
Layout(conj Names Geo)Tables Cold Stor ScanSeed Warm SenderReg Empty Dest Safe Joint Create Sources)as(Pr&Pl&Cl).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Out Under)).
assert(Msite:mapped(set_locals ls(dec_clock site)))by exact(path_mapped _ _ _ _ M0 RootS).
assert(Mem:forall a,watch a ->memory ret a=memory site a).
{ pose proof Layout as(LMsg&LIn&LPtr&LKind&_&_&_&_&LBefore).
destruct(YAW _ ret _(proj1 Msite)Body)as(o&E&PkS&_);injection E as<-.
destruct(Yiln start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first owns watch
M0 RootS Enter Body Tr LMsg LIn LPtr LKind PkS Cover Tables LBefore(fun a W=>ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia))Pr Pl Cl(Ycc site(set_locals ls(dec_clock site))eq_refl Links))as(_&_&_&_&Keep).
intros a W;exact(Keep a W ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia)). }
assert(RcsAt:memory caller(bo+n2w 32)%w=Word rcs).
{ pose proof Slots as(_&_&Cell0&_);rewrite Eq;change(memory ret(bo+n2w 32)%w=Word rcs).
rewrite(Mem(bo+n2w 32)%w ltac:(unfold watch,Y3B;right;left;reflexivity));exact Cell0. }
cut(Yivm start caller bo arr pl rows n bs/\QEv.Yivj start caller bo arr pl rows n bs);
[intros(Q1&Q2);refine(conj Q1(conj Q2(conj RcsAt _)));intros a W;rewrite Eq;exact(Mem a(or_introl W))|].
refine(loop_geometry_from_message input ctxt s0 k lower out0 en caller cut b env key fee site ls ret packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held
D U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache _ _(or_intror(conj SenderAl SenderOwn))Env Fee Fd).
- split;[exact Layout|split;[exact Cover|split;[exact Rec|split;[exact Tables|split;[|split;[exact(conj Pr(conj Pl Cl))|split;[exact(conj Links(conj Inv(conj Names BufG)))|split;[exact Slots|split;[exact Order|]]]]]]]]].
+intros a W;pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia.
+intros stop0 OwnR RegR CatR.
pose proof OwnR as(top&_&_&_&Top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(proj2(proj2(Fit packet _(or_intror(conj eq_refl eq_refl)))))as TopP.
refine(YjGr en ret hp top bs pl rows n bo arr c tx msg fence first _ hdir parts records zones index V
Men _ _ Hen Top ltac:(lia)_ _ Den Prot NmE ReadyE IxV _(fun b0 len In=>proj2(Vs b0 len In)) (fun b0 len In=>or_introl(proj1(Vs b0 len In)))
(or_introl Rec) (fun b0 len In=>or_introl(XOwn b0 len In))OwnR CatR CacheR).
*rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs site=memaddrs en);rewrite(proj2(path_mapped _ _ _ _ M0 RootS)),(proj2 Men);reflexivity.
*rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body))));exact(reached_byte_order _ _ _ _ Site).
*rewrite(Yar _ _(proj1 accounts_key_preserved)(Ybf,set_locals ls(dec_clock site))(proj1 Msite)(proj2 YjH5)_ _ Body).
exact(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _(proj1 Men)(proj1 YjH5)Site)).
*rewrite(Yar _ _(proj1 YjH4)(Ybf,set_locals ls(dec_clock site))(proj1 Msite)(proj2 YjH6)_ _ Body).
exact(proj2(Yal _ _(proj1 YjH4)_ _ _ _(proj1 Men)(proj1 YjH6)Site)).
*intros b0 len a In A;rewrite(Mem a);[exact(XSite b0 len a In A)|].
unfold watch,Y3B;do 6 right;exists(memory site a);exact(XHeld b0 len a In A).
- rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact Sender.
Qed.
End Qcrn.
Module Qcro.
 
Import Base.
Import words.
Import Qas.
 
Class CachePin:Type:=cache_pin:word 64->table_instance->Prop.
End Qcro.
Module Qcrp.
 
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
Import Parameters.
Import words.
Import SourceSemantics.
Import alignment.
Import QcHF QcI QhH Qbn8 Qbd Qkg Qag Qav Q2B Qan QIZ Qcm Qaj QaM QaD QQ Qdu Qa9 Qai Qaf Qc2 QJ Qb8 Q39 QN Qaq Qas QG Qaz QdQ QjR Qae QaW Qcj Qad QcF QFl Qar Qb1 QvP Qcro.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qdu.callees Qc2.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Local Opaque evaluate guestAst Yh.
Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=exists hp world item old,Yo pre hp/\(cache_pin world item/\Yba start world) /\
YbX pre hp world item/\Ycf pre world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YV log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(YaR pre bs)(block_rows++[YaF])old/\
YdQ pre hp(YnZ world item)old.
Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Qc2.fresh_tx_call pre ->lower<=clock pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->prior_cache start pre bs bo arr log ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,(cache_pin world item/\Yba start world) /\
YbX m tx world item/\Ycf m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YV log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycy bs pl rows n bo arr tx log buf(YnZ world item)m.
Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp&world&item&old&H& (Pin&Work) &Cache&Place&Gap&Bl&Group).
destruct(YtW start pre m lower M Base At U P Time Fresh)as(tx0&Ptr&T& (_&Dom&Byte&Words)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Active as(_&_&_&_&_&_&Bt&_&_&T0&_).
rewrite T in T0;injection T0 as<-.
destruct(YNM start pre m M Base At Fresh)as(addr&stop&Lo&Next&T1&Q&Al&Span&Tables).
rewrite T in T1;injection T1 as<-.
pose proof Work as(Low&_).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(Yk3 pre hp world item Min Cache)as Fit.
pose proof(Yar _ _(proj1 YiLz)(Qc2.fresh_tx_call,pre)
(YP _ _(proj1 M)_ _ At)(proj2 YiLz)_ m Fresh)as Gl.
exists world,item;split;[exact(conj Pin Work)|split;[|split;[|split;[exact Gap|]]]].
- refine(Yiz pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L&_&Top);unfold YB in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+intros h Hh b len R;destruct(Fit _ _ R)as(L&Size&Top).
unfold Yo in Hh;rewrite Q in Hh;injection Hh as<-;lia.
+intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))).
}
pose proof(YczW pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_&_&Wtop).
destruct(YcnF m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YczQ pre m hp stop _ old fresh Group(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(YuK m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))).
}
assert(Ef:fs=fresh).
{ refine(YuK m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))).
}
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Pin.
End Qcrp.
Module Qcrq.
 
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
Import HostMemory.
Import QaA QgN QcI QhH Qbn8 Qcf Qar Qaw4 Qkg Qag QFg Q2B Qan Qbp QaD Q6u QaN QQ Qdu QFl QHm QmQ QnD Qaf QJ QLK Qod QcRz Qc0 Qa4 QN Qaq Qas QG QN3 Qaz Qae QFE QcF QTf Qcro.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition warm_cut:=before_mark Ym6 Yeb.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdu.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Local Opaque evaluate guestAst Yh.
Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=exists world item,(cache_pin world item/\w2n YG<=w2n world) /\YbX e tx world item/\
Ycf e world bs/\
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YV log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
Ycy bs pl rows n bo arr tx log buf(YnZ world item)e.
End Pin.
End Qcrq.
Module Qcrr.
 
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
Import HostMemory.
Import SourceSemantics.
Import QcI QhH QY Qan QaD QFl Qbs QTf Qaq Qas Qaz Qae QcF QcS0 Qcro Qcrq.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:cache_pin world item ->w2n YG<=w2n world ->YbX s tx world item ->Ycf s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YV log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->Ycy bs pl rows n bo arr tx log buf regions s ->
(forall c k,YZ item c k ->w2n(YE bs)+64<=w2n c ->regions c k) ->admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Cache Placed Gap(Active&_&Apart)High.
exists world,item;refine(conj(conj Pin Low)(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(Yk3 s tx world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L&Size&End).
destruct Active as(top&_&_&Ptr&_&_&_&Bound&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L&_).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)].
}
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_&Away).
assert(Prefix:YV(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg].
}
unfold YV in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End Pin.
End Qcrr.
Module Qcrs.
 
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
Import HostMemory.
Import SourceSemantics.
Import QcI QhH QY Qan QaD QFl Qbs QTf Qaq Qas Qaz Qae QcF QcS0 Qn7 QmQ QcS1 Qcro Qcrq Qcrr.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:cache_pin world item ->w2n YG<=w2n world ->w2n bs<=w2n log ->YbX s tx world item ->Ycf s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YV log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->Ycy bs pl rows n bo arr tx log buf(YiLw bs world item base)t ->
(forall b len a,YiLw bs world item base b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a) ->admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YB;lia|lia].
}
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Pin Low _ _ Gap Layout _).
- refine(Yiz s t tx tx world item Cache(N.le_refl _)Name Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
+apply Older;unfold YB in Cell;lia.
+destruct(Gap b len Seg)as([Early|Late] &Sep&_).
*pose proof(YtY _ _ _ Ready _ _ Seg).
apply Older;unfold YB in Cell;lia.
*apply(Keep b len a);[right;right;auto|exact Cell|unfold YV in Sep;unfold YB in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Pin.
End Qcrs.
Module Qcrt.
 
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
Import panLang.
Import extra.
Import QcI Qbn8 QbT Qez QT Qag QU Q2B Qan QdD QQ Qcz Qdu QFl Q8x Q61 QTm QFo Qai QmQ Qaf QJ Qb8 Qah QTf QcS1 Qaa QN QG Qaz QcS2 Qcro Qcrq Qcrs.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Yba start world) /\
admission_cache s bs pl rows n bo arr tx log buf.
Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj(conj Pin Low)(conj _(conj _(conj Gap _)))).
- refine(Yiz s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+now rewrite Gl.
+intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.
Local Definition read_cut:=Yi guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qdu.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Opaque evaluate guestAst Yh.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out read_cut s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->query_owned base key ->Ya s(strlit "addr")key ->Ycy bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_&_&w&K&Bound).
pose proof Nib as AtNib.
rewrite(Yk5 input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaH=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
set(regions:=YiLw bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b/\w2n YG<=w2n b).
{ pose proof Cache as(_&_&_&Room&Ready).
intros b len[B|[(-> &_)|(Seg&_)]];[specialize(High b len B);lia|lia|].
pose proof(YtY _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
pose proof(Yn _ _ _ _ _ _ Out Here)as At.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ At)as Cs.
pose proof(Yar _ _(proj1 YiLy)(read_cut,s)Cs(proj2 YiLy)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P(YiLx s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)Scan Query Name Run Time)as(Lt&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Pin Low Log Cache Place Gap Gl Dom Byte Lt(fun b len a R W _=>Keep b len a R W)).
Qed.
End Pin.
End Qcrt.
Module Qcru.
 
Import QhH Qan QhQ.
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
Import Parameters.
Import QcJG QcHF Qkg QSq Qav QFg Qjn QcEZ Qaj QaM QaN QQ Q5D QcEa QYj Qab Qai QnD Qc2 QJ Qaa QN QG QN3 Qc1 Qae Qam Qbf Qvh Qcu QcJb QcS2 QTf QcI Qn7 QcF QmQ Qb8 QaD Qah Qb1 Qar Qaz QY QRc QFl Qaq Qas Qbg Q39 Qcro Qcrt.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y4R start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,(cache_pin world item/\Yba start world) /\
YbX m tx world item/\Ycf m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YV log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycy bs pl rows n bo arr tx log buf(YnZ world item)m) ->caller_path(Yfd "price")YfS p(Ydg false)m ->caller_path YeE Yeb e YfS p ->lower<=clock p ->Yax p ->forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')as(world&item& (Pin&Work) &Cache&Place&GapC&Layout).
destruct Index as(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap).
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3h start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YVn start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
rewrite J' in Journal;injection Journal as<-;rewrite B' in Name;injection Name as<-.
pose proof Group' as(_&_&_&_&_&_&_&_&_&T' &_).
pose proof Group as(h&_&_&H&_&_&_&TxFit&_&T&_).
rewrite T' in T;injection T as<-.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words&Move).
pose proof Work as(Sponge&_& (digits&HpD&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in HpD,Hw;rewrite HpD in Hw;injection Hw as<-;exact Dig.
}
destruct(Yhxn input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)as(Gl&Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0&_&_&H0&_&_&_&TxKey&_).
unfold Yo in H0;rewrite Hp in H0;injection H0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbD _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)).
}
pose proof Cache as(Bind& (_&Slot) &_&Room&Ready).
pose proof Place as(loCache&hiCache&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as<-;exact Work.
- exists world,item;split;[exact(conj Pin Sponge)|split;[|split;[|split]]].
+refine(Yiz m p tx' tx' world item Cache(N.le_refl _)Gl Dom Byte _).
pose proof(Yk3 m tx' world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Sponge)Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_&_&Top).
destruct S as[(-> & ->)|Seg];unfold YB in W.
*apply Older;lia.
*pose proof(YtY _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+exists loCache,hiCache;split;[exact Min|].
apply(Yrr m p world bs loCache hiCache(Yx item)Forest Eq Room).
intros x L U0;apply Older;lia.
+intros b len Seg;destruct(GapC b len Seg)as(L&J&_&Sides);exact(conj L(conj J Sides)).
+destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia)ltac:(lia)
(Move _ Layout)C)as(_&_& (Active&Size&Apart) &_).
split;[exact Active|split].
*intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
*intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Pin.
End Qcru.
Module Qcrv.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQK Qgf QcQL QbI QbT QjF Qez QT QU QcEe Qan Qbg Qaj QOL QaN QQ QFl Q61 Q3D QRc Qb2R QFo Qab Qai QJ QaV Qac QcS2 Qfc Qaa QN Qb2T QG Qaz Qam Qbf Qvh Qcu.
Import panLang.
Import extra.
Import QcSG Qcro Qcrt.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation check:= (Yi guestFn_check_transaction).
Local Abbreviation acct:= (Yi guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8F s tx h ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yax s ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya next(strlit "sender")key/\YC9 next tx key/\
Ycy bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yax next/\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.QcQL.YenA as(Prefix&Pure).
destruct(YgK _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjU _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemj input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite ProofBatch0124.QcQL.YeAV in Sub,Seen.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y8F en tx h).
{ apply(Yen6 s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty].
}
pose proof(YhmC input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yax en).
{ apply(Ycc seen en eq_refl).
exact(YHr s seen Data(YbD _ _ _ _ Seen)
(Qbg.reached_byte_order _ _ _ _ Seen)Links).
}
destruct(YiIV input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Ycc mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data(YbD _ _ _ _ Seen)(Qbg.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out(Yn _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc).
}
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Pin.
End Qcrv.
Module Qcrw.
 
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
Import panLang.
Import extra.
Import QgJ QuX QbT Qez Qob QT Qag Q2B Q7B QQ Qdu QFl Q9X Qb2c Q3D QRc QrH QmQ Qaf QJ QcS1 QcS2 Qaa QN Qaq QhQ QG Qaz Qae QcSH Qcro Qcrs Qcrt.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition suffix_cut:=Q9X.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qdu.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Local Opaque evaluate guestAst Yh.
Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let base:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out suffix_cut s ->w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ycy bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=YiLw bs world item base).
set(saved:=YiLw bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YB b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yas out(Yi guestFn_get_code)u ->mapped u ->Ycy bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(Yo7 input ctxt s0 k out _ u D Out Here)as(block&Name&Key).
destruct L as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yvg input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_&Later)]];[contradiction| |];unfold YB in W;lia.
}
assert(Price:forall u v r,reached suffix_cut s YrI u ->evaluate(YrI,u)=(Some(panSem.Return r),v) ->Ycy bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(YfLe input ctxt s0 k u v world r D Digits(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_&_&_&Room&Ready).
destruct R as[Bad|[(-> &_)|(Seg&_)]];[contradiction|unfold YB in W;lia|].
pose proof(YtY _ _ _ Ready _ _ Seg);unfold YB in W;lia.
}
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply QgJ.active_key_region|exact H])ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run(conj(YiLx s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active&Ext&Apart) &_&Keep).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _(Yn _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yar _ _(proj1 YiMU)(suffix_cut,s)Cs(proj2 YiMU)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Pin Low Log Cache Place Gap Gl Dom Byte _(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End Pin.
End Qcrw.
Module Qcrx.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QcS6 QbT Qkg Qez QT QU QFg Qan QaM QaN QFl Q9D Q3D QRc Qb2R QFo Qai Qaf QJ Qac QcSG QcS2 QcSH Qaa QN QG QN3 Qaz Qam Qcu.
Import panLang.
Import extra.
Import QcSI Qcro Qcrt Qcrv Qcrw.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation check:= (Yi guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path YeE Yeb e YfS p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8F p tx h ->Ycy bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yax p ->exists bound,child_run YfS p YsR bound/\caller_path YeE Yeb e YsR bound/\
Yax bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YPw YeE Yeb e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsR eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yh)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yaj p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9D.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9D.Yena p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)).
}
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Ycc p en eq_refl Links))as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live&FirstCache).
pose proof Empty as(_&Htx&_).
destruct(YiMB input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[exact(Ycc last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yl z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End Pin.
End Qcrx.
Module Qcry.
 
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQK Qgf QcQL QbI QbT Qkg QSq Qez QY QT QU QcQ QFg Qan Qbg Qaj QaM QaN QQ QFl Qb2e Q61 Q3D QRc Qb2f QTe QuU QFo Qab Qai QJ QcS2 Qaa QN QG QN3 Qaz Qam Qvh Qcu.
Import panLang.
Import extra.
Import QcSJ Qcro Qcrt.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation mark:=(Yfd "acct").
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YsR p ->caller_path YeE Yeb e YsR p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->Ycy bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yax p ->exists bound,reached YsR p Ypl bound/\
caller_path YeE Yeb e Ypl bound/\
Ya bound(strlit "sender")key/\Ycy bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yax bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->YhJ tx storage p ->YhJ tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb2f.shape_checks as(First&Pure&Slots&Shape).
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
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto].
}
rewrite(proj1 Ms)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEv input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YHr p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIV input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce(Ycc s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Ycc z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:YhJ tx storage en).
{ change(YhJ tx storage s);unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty.
}
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End Pin.
End Qcry.
Module Qcrz.
 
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
Import panLang.
Import extra.
Import QTl Qcf QbT Qez QY Qag QU QFg Q2B Qan Qbp Qaj Q7B QaD QdD QaN QQ Qcz Qdu QFl Q3D QRc Qb2f QTe QTm QFo Qai QmQ Qaf QJ Qb8 QTf QHN QcS1 QcSE Qaa QN Qaq QhQ QG Qaz Qae Qam QcSF Qcro Qcrq Qcrs.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition edit_cut:=before_mark YeE Ypl.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qdu.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Local Opaque evaluate guestAst Yh.
Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let base:=YmS(Ype bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS price ->reached YfS price Ypl s ->caller_path YeE Yeb e Ypl s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YiMQ start lower ->Ycy bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YhJ tx storage s ->Yei tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Yba start world) ->admission_cache s bs pl rows n bo arr tx log buf ->admission_cache e bs pl rows n bo arr tx log buf/\Yei tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work(world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &nib&K&Nib).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=YiLw bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> &_)|(Seg&_)]];try lia.
pose proof(YtY _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price Site)))as Cs.
destruct(YiMI input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(Yk5 input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcC start))YaH=Some(ValWord w))in W;rewrite K in W;injection W as<-;specialize(Cover b len O);lia)ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(YfLe input ctxt s0 k u v world rv D Digits(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YB in InX;lia)ltac:(lia)EndJ
ltac:(intros balance u v r R JU Arg((Active&Ext&Apart) &Su&Ru)Run Time LogEnd Words;refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len[[_ Hi]|[-> ->]];lia|split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(YiLx s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)as((Le&_) &Result&Keep).
split;[|exact Result].
destruct(Yz0 _ _ _ _ _ Path)as(last&Run&Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Pin Low ltac:(lia)Cache Place Gap(YiMT s e Cs Path)_ _ Le Keep).
- rewrite<-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite<-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Pin.
End Qcrz.
Module Qcs0.
 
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
Import Parameters.
Import Qb1 QcS9 QcHF Qgo QbT QeH Qar Qkg Qag QU Qav QFg QcEZ QaT Qaj QaM Qa7 Qbi QaN QQ Q8J QcEa Q3D QRc QcE4 Qb2R QrH Qai QcEg QnD Qaf Qc2 QJ QTf QHN QcSD QcSF QcSE QcS2 QcSI QcSJ Qaa QN QbXD QG Qam Qcu QcSK Qcro Qcrt Qcrx Qcry Qcrz.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yh.
Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y4R start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfd "price")YfS p(Ydg false)m ->caller_path YeE Yeb e YfS p ->Yax p ->YiMQ start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf) ->exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf/\Yei tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3h start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YVn start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen9 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(YhmE input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)as(bound&Edge0&_&Links&PriceCache).
assert(E:bound0=bound)by exact(YiMD p bound0 bound(YP _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupCache&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfS p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YP _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yny Yai=true)FromPre));exact Bo.
}
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)FromPre));exact Journal.
}
destruct(YW0 start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root YfS p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=YmS(Ype bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Yvg input ctxt s0 k out _ q bs scratch D Ro(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(YiMP pre m q bs tx log PreCode Fresh(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work&Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)as(Result&Live).
exists tx,log,buf;split.
- destruct Result as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&_&Te&_) &_);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite<- (YiMT q e(YP _ _(YP _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End Pin.
End Qcs0.
Module Qcs1.
 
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
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QcHF QcI QhH Qbd Qkg QY QnF Qav Qan Qaj QaM QQ QtE Qa9 QrH Qai Qbs Qb8 QvP QN Qaq Qas QG Qae QcJN QcF QoY QT QbT Qca Q2X QJ QeT Qcro Qcrp.
 
Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas init ->reached Yas init p pre ->YbR pre bo arr pl rows n bs cell ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
(forall world item,Yba start world ->(exists hp,Yo pre hp/\YbX pre hp world item) ->cache_pin world item) ->YdW start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J Pins(hp&world&item&H&Work&Cache&Place&Gap).
pose proof(Pins world item Work(ex_intro _ hp(conj H Cache)))as Pin.
destruct Cat as((B&_) & (idx&Journal) &Indexed&top&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&Code&_).
destruct Journal as(_&key&log0&_&_&_&K&J0&_&_&Before&End&After&_).
rewrite J in J0;injection J0 as<-.
destruct Indexed as(hp0&log0&buf&old&r0&H0&J0&_&_&_&_&Bl&Group&_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Yvg input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj(conj Pin Work)(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YV;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low&_).
pose proof(Yk3 pre hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L&_).
assert(Prefix:YV(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YDn,Ybq;right;right;right;right;right;auto|exact Sg].
}
unfold YV in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.
End Pin.
End Qcs1.
Module Qcs2.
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
Import QcHF QcSb QgT QeT QRI QLK Q2u Qb8 QcF QcI Qn7 QcSZ QcSV QRk QtE QfR Qij.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example transaction_heap_mark:forallb(YaG QVE.Yvl QcG.writer_family)(functions guestAst)=true/\
forallb(YaG QVE.Yvl Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YjH9 input ctxt s0 k lower en site e bo arr pl rows n bs c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->reached Yai en YcP site ->YDv start site e lower ->YbR en bo arr pl rows n bs c ->YdW start en bs arr ->YcG en bs ->forall world item,YaC site world item ->YaC en world item.
Proof.
intros D start U P Root Hit((pr&md&PreAt&FreshS&_&ToSite&Te&_&Warming&KeepW) &pre&m&first&bs1&pl1&rows1&n1&bo1&arr1&ws&cells&Path)Cat Cache Link.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof Path as(RootP&Fresh&Route&Cut&Mf&Prior&Receipt&Encoded&Sponge&Ex&Cells& (Out&Cats) &Ptr&Gap).
pose proof Ex as(cell&InC).
assert(PreSite:reached Yai pr YcP site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact FreshS]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjGY start en pr site M Root PreAt Hit PreSite)as<-.
destruct Warming as((eh&top&Eh&Tsc&Span0) &WarmPath&DomW&ByteW&KeysW).
pose proof(cut_path_reaches _ _ _ _ _ Route)as ToE.
assert(PreAgain:reached Yai pre YcP site).
{ eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(Yn _ _ _ _ _ _ ToE WarmPath). }
pose proof(YjGY start en pre site M Root RootP Hit PreAgain)as<-.
assert(FreshSame:m=md)by(rewrite Fresh in FreshS;now injection FreshS).
subst md.
pose proof(YaE _ _ _ _ ToE)as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tp.
assert(At:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock en)by lia.
pose proof(proj1(proj1(Cats cell InC)))as G.
pose proof(proj1(proj1 Cat))as G1.
rewrite G1 in G;injection G as<-.
assert(arr1=arr).
{ pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&_&_&_&_&_&_&_&_& (B1&_&_&F1) &_).
pose proof(proj1(proj2(Cats cell InC)))as(i2&h2&k2&l2&w2&t2&_&_&_&_&_&_&_&_& (B2&_&_&F2) &_).
rewrite B1 in B2;injection B2 as<-.
destruct(F1 56 arr(or_introl eq_refl))as(_&_&C1);destruct(F2 56 arr1(or_introl eq_refl))as(_&_&C2).
rewrite C1 in C2;now injection C2. }
subst arr1.
destruct(YSy _ _ start en lower ProofBatch0120.QcJN.transaction_output_observer M Base U P Root Time)as(other&init&BoEn&Init&Ptr0&To).
pose proof(Yhs7 start en m e first lower bs pl1 rows1 n1 bo1 arr ws cells M Base U P Path Link)as LiveIndex.
destruct(YiMy input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells D U P Path LiveIndex)as(p&Head&Tail&Tpr&Live).
pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&Hh&AlH&_&_&_&_&_&_& (_&_& (q&Hq&Rq) &_) &_).
assert(Low0:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(AlEn:forall hp,Yo en hp ->aligned 3 hp).
{ intros hp Hp.
destruct(YB1 QVE.Yvl(proj1 transaction_heap_mark) (proj2 transaction_heap_mark)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start en Yai M Base ltac:(vm_compute;reflexivity)Root)as(q1&Hq1&_&_&Al).
pose proof(eq_trans(eq_sym Hp)Hq1)as E;injection E as<-;exact Al. }
set(pin:=(fun w it=>YaC en w it):Qcro.CachePin).
assert(Pinned:forall world item,Yba start world ->
(exists hp,Yo en hp/\YbX en hp world item) ->YaC en world item).
{ intros world item(Lw&_) (hp&Hp&Wc);exists hp.
split;[exact Hp|split;[exact(AlEn hp Hp)|split;[|split;[|exact Wc]]]].
- pose proof(eq_trans(eq_sym Hp)Hq)as E;injection E as<-;exact(proj2 Rq).
- exact(N.le_trans _ _ _ Low0 Lw). }
pose proof(@Qcru.fresh_cache_price_at pin input ctxt s0 k e lower en m first bs pl1 rows1 n1 bo1 arr ws cells p D U P Path(fun tx log buf J Name Active=>@Qcrp.prior_cache_allocate pin start en m lower bs pl1 rows1 n1 bo1 arr tx log buf M Base U P At Time Fresh(@Qcs1.catalog_entry_prior pin input ctxt s0 k init _ en bs bo1 arr pl1 rows1 n1 cell log D Init To(Cats cell InC)J Pinned Cache)Active)Head Tail Tpr Live)as Price.
destruct(@Qcs0.admission_to_environment_cache pin input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells p
D U P Path Head Tail Live(YiMq input ctxt s0 k lower D U P YiMw)Price)as(tx&log&buf&Ts&J& (_&world&item& (LivePre&LowW) &CacheE&_&_&Lay) &_).
pose proof Lay as(Active&_).
pose proof Active as(he&os&fs&He&_&Lim&_&TxH&_).
pose proof(eq_trans(eq_sym He)Eh)as Eq0;injection Eq0 as<-.
assert(Me:mapped e)by exact(path_mapped _ _ _ _(YQ _ _ _ _ Fresh(path_mapped _ _ _ _ M At))ToE).
assert(World:FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))by exact(proj2(Yal(strlit "ws")_(proj1 ws_pointer_after_init)QFg.Yeb _ _ _(proj1 Me)
(ltac:(vm_compute;reflexivity):keeps_key(strlit "ws")Ydm QFg.Yeb=true)WarmPath)).
pose proof LivePre as(_&_&_&_&Lo&_).
assert(CacheS:YbX site top world item).
{ refine(Yiz e site tx top world item CacheE ltac:(lia)World DomW ByteW _).
intros b len a Rg In;pose proof(Yk3 e tx world item Lo CacheE b len Rg)as(F1&F2&F3).
pose proof CacheE as(_&_&_&WT&Ready).
assert(Sp:w2n world<=w2n b).
{ destruct Rg as[(-> & ->)|Seg];[lia|pose proof(Yde e tx item b len Ready Seg);lia]. }
unfold YB in In;apply(KeepW he);[exact Eh|lia|lia]. }
intros w' item' (hs&Hs&_&_&_&Wc').
pose proof(eq_trans(eq_sym Tsc)Hs)as E;injection E as<-.
pose proof CacheS as(N1& (_&S1) &_&_&R1);pose proof Wc' as(N2& (_&S2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite S1 in S2;injection S2 as Addr.
pose proof(Ya8 site top top item item'(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)as<-.
exact LivePre.
Qed.
End Qcs2.
Module Qcs3.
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
Import QcHF QcSb QgT QeT QRI QLK Q2u Qb8 QcF QcI Qn7 QcSZ QcSV QRk QtE QfR Qij Qcs2 Qcrk QGm Qcrl QSE Qv1 Qcrn QCN QzA QZO Qzs Qcap QnM Qls QwC QrD Qmm QJi QfJ QdW Qep Qq7 QbXG QbWe Qcri QBT QaX Qb5k.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YjHA input ctxt s0 k lower en bo env:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->w2n(env+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U Pv En Cut Bo Env.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YSy _ _ start en lower ProofBatch0120.QcJN.transaction_output_observer M Base U Pv En Cut)as(bo' &out0&BoEn&Out&_&Under).
destruct(YIm start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQo input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdJ _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YXx start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXN input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
pose proof(Yn _ _ _ _ _ _ ToInit ToEn)as ToEntry.
pose proof(proj2(Yal _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yny YkM=true)ToEntry))as E1.
pose proof(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yny YkM=true)ToEntry))as E2.
rewrite E1,BeB,Be in Env;injection Env as<-;rewrite E2,BoB in Bo;injection Bo as<-;exact Room.
Qed.
 
Theorem YjHB input ctxt s0 k lower en b pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yai en ->lower<=clock en ->exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yai en.
Proof.
intros D start U P At Pl En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YIm start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQo input ctxt s0 k initial lower D M(Yae _ _ _ D)U P Init ltac:(lia))as(b1&Rb&Route&_).
change(reached QG.entry_call start YaV b1)in Rb.
pose proof(YfH start b b1(proj1 M)At Rb)as<-.
destruct beacon_payload_route as(Way&Slot).
destruct(YeG _ _ _ _ start b Way(proj1 M)At)as(out&Visit&Path).
pose proof(YM0 _ _ _ _ _ _ _ Way Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
pose proof(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Path)(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Route)ToEn))as To.
exists out;split;[exact Visit|split;[pose proof(YaE _ _ _ _ To);lia|split;[unfold Ya in*;rewrite<-Keep;exact Pl|exact To]]].
Qed.
 
Lemma YjHC(start en:S) (bs arr pl w:word 64)q(a:word 64):YdW start en bs arr ->YaC en w q ->w2n pl+64<=w2n w ->
(w2n a+8<=w2n pl+64 \/(w2n bs<=w2n a/\w2n a+8<=w2n arr+128) \/
(exists b len,YB b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\
forall c k,YZ q c k ->w2n arr+128<=w2n c ->YV b len c k) /\w2n bs<=w2n a) ->forall c k,YZ q c k ->YV a 8 c k.
Proof.
intros(hp&w1&q1&Hp&_&Wc&_&Gap) (h&Hh&_&_&_&Wq)PlW Place c k Sg.
assert(h=hp)by(unfold Yo in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
assert(E:q1=q/\w1=w).
{ pose proof Wc as(N1& (_&A1) &_&_&R1);pose proof Wq as(N2& (_&A2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
split;[exact(Ya8 en hp hp q1 q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)|reflexivity]. }
destruct E as(-> & ->).
pose proof Wq as(_&_&_&Tab&Ready).
pose proof(proj1(Yde en hp q c k Ready Sg))as Lo.
destruct Place as[A|[(A&B)|((b&len& (I1&I2) &_&Out) &A)]].
- unfold YV;lia.
- destruct(Gap c k Sg)as[X|(X&_)];unfold YV;lia.
- destruct(Gap c k Sg)as[X|(X&_)];[unfold YV;lia|].
pose proof(Out c k Sg X);unfold YV in*;lia.
Qed.
 
Theorem YjHD(s:S)hp dir parts records zones index:YcM s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx index)) ->YaB s hp index ->Yih s(YcS(YhZ s)) ->forall b len,YjGo s dir parts(Yte s hp dir)zones index b len ->YhZ s b len.
Proof.
intros Den Nm Ready Seed b len(h&H&Pc).
pose proof(proj1 Den)as H0;pose proof(proj1(proj2 Den))as Name.
assert(h=hp)by(unfold Yo in H,H0;rewrite H in H0;now injection H0);subst h.
destruct(Seed hp dir H Name)as(h&ps&rs&zs&Alt&Read&Idx&_).
pose proof(proj1 Alt)as H1.
assert(h=hp)by(unfold Yo in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sg];[exact(proj2(Read _ _(YG6 _ _ _ _ _ _ _ _ _ _ Alt Pc)))|exact(proj2(Idx index Nm Ready _ _ Sg))].
Qed.
 
Theorem YjHE input ctxt s0 k lower en site e env fee hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yai en) ->reached QG.entry_call start Yai en ->reached Yai en YcP site ->lower+1<=clock site ->YDv start site e(lower+1) ->YcG en bs ->YJE start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->Yo en hp ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->w2n bs<=w2n(env+n2w 32)%w ->
(forall b len,X b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n hp/\YhZ en b len) ->forall a,Y3B pl bo raw stable(fun p v=>fee_kept env fee p v \/(exists b len,X b len/\YB b len p) /\v=memory site p)a ->YjGz site a.
Proof.
intros D start U P(out&Out&Tout&Pl&Under)At Hit Ts Admit Link Ready Hp PlBs BsBo BoArr Bo Env EnvLow Xout a Wa world q LvS c0 k0 Sg.
pose proof Ready as(Cache&h&_&Vat&_).
pose proof(proj1 Vat)as Hh.
assert(h=hp)by(unfold Yo in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
pose proof(proj1(proj2 Vat))as Cat.
assert(U1:YD QG.entry_call start(lower+1))by(intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag s sc fr A T;exact(P tag s sc fr A ltac:(lia))).
pose proof(YjH9 input ctxt s0 k(lower+1)en site e bo arr pl rows n bs c D U1 P1 At Hit Admit Cat Cache Link world q LvS)as Lv.
pose proof(Yigi input ctxt s0 k lower out pl Yai en world q D U P Out Tout Pl Under Lv)as PlW.
assert(Ten:lower<=clock en)by(pose proof(YaE _ _ _ _ Hit);lia).
pose proof(YjHA input ctxt s0 k lower en bo env D U P At Ten Bo Env)as EnvHi.
refine(YjHC start en bs arr pl world q a Cache Lv PlW _ c0 k0 Sg).
pose proof Vat as(_&_&_&_&_&_&_&_& (VLow&_) &Clear).
pose proof Lv as(h&Hl&_&_&_&Wc).
assert(h=hp)by(unfold Yo in Hl,Hp;rewrite Hl in Hp;now injection Hp);subst h.
pose proof(w2n_lt arr)as Aarr;pose proof(w2n_lt bs)as Abs.
assert(BoCase:forall off,off<=72 ->a=(bo+n2w off)%w ->w2n bs<=w2n a/\w2n a+8<=w2n arr+128)by(intros off O ->;rewrite Yq by lia;lia).
assert(PlCase:forall off,off<=56 ->a=(pl+n2w off)%w ->w2n a+8<=w2n pl+64)by(intros off O ->;rewrite Yq by lia;lia).
pose proof(fun b len=>YjE2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len Vat)as Fit.
assert(Head:forall l,YiH raw rdata rcap stable sdata scap l 24 ->header_word l a ->
(exists b len,YB b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\
forall c1 k1,YZ q c1 k1 ->w2n arr+128<=w2n c1 ->YV b len c1 k1) /\w2n bs<=w2n a).
{ intros l In(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In);pose proof(w2n_lt hp).
assert(B:off<=16)by lia.
assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yq;lia).
split;[|rewrite E;lia].
exists l,24;split;[unfold YB;rewrite E;lia|split;[left;lia|]].
intros c1 k1 S1 Hi;exact(Clear world q Wc c1 k1 S1 Hi l 24 In). }
destruct Wa as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[E|[E|[E|[E|[]]]]];symmetry in E;[left;exact(PlCase 48 ltac:(lia)E)|left;exact(PlCase 56 ltac:(lia)E)|right;left;exact(BoCase 56 ltac:(lia)E)|right;left;exact(BoCase 64 ltac:(lia)E)].
- right;left;exact(BoCase 32 ltac:(lia)E).
- right;left;exact(BoCase 40 ltac:(lia)E).
- right;left;exact(BoCase 72 ltac:(lia)E).
- right;right;exact(Head raw ltac:(left;auto)E).
- right;right;exact(Head stable ltac:(right;right;left;auto)E).
- destruct E as[(-> &_)|((b&len&In&Wi) &_)].
+right;left;lia.
+destruct(Xout b len In)as(X1&X2&X3);right;right;split.
*exists b,len;split;[exact Wi|split;[left;lia|intros c1 k1 S1 _;exact(X3 world q Lv c1 k1 S1)]].
*unfold YB in Wi;lia.
Qed.
End Qcs3.
Module Qcs4.
Import Qls Q8A QzL QHB Qqw.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcI Qbli Qmd Qax FrameIterationWork Qba Qco QbL QcG QcM Qbx Qa1 QaK Qfl QfE Qao QJ QcTr Qpf QaS Qe9 Qaa QN.
Import Qab QeE Qag QbP Qcg QfO Qiu QdW Qae Qaq QQ Qac Qad QrJ Qaf QkB Qm0 Qas Qnp QcZ0 QYw Qid Qbak Qb4L Qqz QdY Qar QmY Qpq QFP QZ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q80.
Import Qca3 QTH.
Lemma YjHF(s t:S)dir hp top parts records zones index ws item(tx:word 64):YQY s dir tx(dimword 64) ->YqI s dir(w2n tx)parts records zones index ->YlM s dir ->YaC s ws item ->YaC t ws item ->mapped s ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall b len,Yen s hp dir parts records zones b len \/YZ index b len ->forall a,YB b len a ->memory t a=memory s a) ->YlM t dir/\Yo5 t dir tx/\
(forall area,YdK s dir area ->YdK t dir area).
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
destruct(YicE s t dir hp top parts records zones index ws item tx Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep)as(L&Scan).
refine(conj L(conj Scan _));intros area Reads;destruct Frozen as(h&Dir&_&Name&Ready).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yo in H,T;rewrite H in T;now injection T).
subst h;exact(Yipq s t dir area hp top parts records zones index Reads Dir Name Ready M Pt Grow Dom Byte A I Keep).
Qed.
Lemma YjHG(x mid ep fin tailfin before:S)bs pl rows n bo arr tx log buf msg fence first
frames dir packet ws item:mapped x ->YfG bs pl rows n bo arr tx log buf msg fence first x frames ->Y37 bs arr tx msg fence first dir x ->YlM x dir ->YQY x dir tx(dimword 64) ->YaC x ws item ->YaC before ws item ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->Yka mid ep ->YIL mid ep log ->evaluate(Yo9,ep)=(None,fin) ->Yl tailfin=Yl fin ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YlM before dir/\Yo5 before dir tx/\
(forall area,YdK x dir area ->YdK before dir area).
Proof.
intros M(_&_&_&address&lo&prior&Lower&Rx&Floor&Gap)
(hp&parts&records&zones&index&H&Max&Frozen&Group&Span)Layout Zone Old New F Epi(_&_&_&Mono)Pass Root Back Bound End Dom Byte Write Keys.
pose proof Frozen as(h&Dir&Limit&Name&Ready).
pose proof(proj1 Dir)as Ph;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite F).
pose proof(YQ _ _ _ _ Epi Mid)as Me.
assert(RootKey:forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals ep)k).
{ intros k I;rewrite Keys by exact I;rewrite(f_equal(@globals 64 HostMemory.HostMemory)Back:globals tailfin=globals fin).
refine(Yar k(fun _=>false)_(Yo9,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)Yo9=true).
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
assert(Hmid:Yo mid hp)by(change(Yo(Yl mid)hp);rewrite F;exact H).
destruct(Mono(w2n hp)(ex_intro _ hp(conj Hmid(conj(N.le_refl _)Max))))as(top&Pt&Grow&_).
assert(Ptr:Yo before top).
{ unfold Yo;rewrite RootKey by(right;right;left;reflexivity);exact Pt. }
destruct(evaluate_invariants _ _ _ _ Epi)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Root)as(D2&_&B2&_).
refine(YjHF x before dir hp top parts records zones index ws item tx Zone Frozen Layout Old New M H Ptr Grow _ _ _ _ _).
- rewrite Dom,(f_equal(@memaddrs 64 HostMemory.HostMemory)Back:memaddrs tailfin=memaddrs fin),D2,D1;exact(f_equal(@memaddrs 64 HostMemory.HostMemory)F).
- rewrite Byte,(f_equal(@be 64 HostMemory.HostMemory)Back:be tailfin=be fin),B2,B1;exact(f_equal(@be 64 HostMemory.HostMemory)F).
- rewrite RootKey by(right;right;right;left;reflexivity).
rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)F:globals mid=globals x).
exact(Yar(strlit "bal_accounts")Yhr ltac:(vm_compute;reflexivity)(epilogue_call,mid)(proj1 Mid)ltac:(vm_compute;reflexivity)_ _ Epi).
- rewrite RootKey by(right;right;right;right;left;reflexivity).
rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)F:globals mid=globals x).
exact(Yar(Yag false)Yhr ltac:(vm_compute;reflexivity)(epilogue_call,mid)(proj1 Mid)ltac:(vm_compute;reflexivity)_ _ Epi).
- intros b len J a Cell.
pose proof(proj2(Span b len J))as Small.
rewrite Write by(intros i I ->;unfold YB in Cell;rewrite Yq in Cell by lia;lia).
rewrite(f_equal(@memory 64 HostMemory.HostMemory)Back:memory tailfin=memory fin),(YOc ep fin Root).
assert(Through:YIL x ep log).
{ intros p k extra Min Size Fit G.
destruct(Pass p k extra Min Size ltac:(intros h P;apply Fit;change(Yo(Yl x)h);rewrite<-F;exact P)
(Yeta x mid log p k extra F G))as(Next&Keep).
split;[exact Next|intros c I;exact(eq_trans(Keep c I)(f_equal(fun z=>memory z c)F))]. }
refine(proj1(YgXf x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior _ b len Rx Group J Through _)a Cell).
intros u q Pu R Registered c k Seg.
pose proof(proj1(YIN x u q c k R Seg)).
pose proof(Floor _ Registered);left;lia.
Qed.
End Qcs4.
Module Qcs5.
Import Qls Q8A Qea QcZp Qpq Q5U Qdo QcY7 Qxq QzL QHB QuM Qqw.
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
Import QaA Qgf QcI Qb4L QfM Qb6 Qqz QbpG Qar Qdz QSK QxL Qba Qaj QcM QaD Qbx Qa1 QQ QaK Qcg Qab QJ Qac Qfm Qb8k Qiu Qie QcZ8 Qid QcZ9 Qpq QN QG Qae Qcu Q80.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qca3 Qnp QYw QFP.
Import HostMemory.
Import Qca4 QTH Qcs4.
Definition YjHH(x tailfin:state 64 HostMemory.HostMemory)bs arr tx msg fence first ws item:=forall dir before packet,Y37 bs arr tx msg fence first dir x ->YlM x dir ->YQY x dir tx(dimword 64) ->YaC before ws item ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YlM before dir/\Yo5 before dir tx/\
(forall area,YdK x dir area ->YdK before dir area).
Theorem YjHI input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor(Live:state 64 HostMemory.HostMemory->Prop)last tailfin ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YbO bs tx log bo arr floor ->
(lower<=clock head ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head)) ->YiRx start head lower bs tx msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Yax x) ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->lower<=clock last ->Yl tailfin=Yl last ->Ykw tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
exists x ws item,Qbx.driver_prefix head x/\Yam Yap x=true/\
clock last<clock x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJL x tailfin tx/\Yb1 tailfin tx) /\YaC x ws item/\YaC tailfin ws item/\
Yiey x tailfin tailfin bs pl rows n bo arr tx log buf msg fence first/\
YjHH x tailfin bs arr tx msg fence first ws item.
Proof.
intros D start Site Bounds Seed Packets Steps Ready Run Cut Back.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
destruct(Yh4W head last ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Hist&Links).
pose proof Bounds as(Before&B1&B2&B3&_).
pose proof(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before ltac:(lia)Seed Packets Steps x Hist On ltac:(lia))as Chains.
destruct(Packets x Hist On ltac:(lia))as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
pose proof(Chains ev rec tail(conj E(conj Cur Spill)))as Store.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(Mm:mapped mid)by(change(mapped(Yl mid));now rewrite Frame).
destruct(Yif1 mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mm Bounds(Ycc x mid Frame Links)
(Yh5 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Epi)as(EpLinks&Owner&Move&Protect&Groups&ws&item&Old&New).
destruct(Yicl ep fin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YQ _ _ _ _ Epi Mm)Root(eq_trans Back End)Owner)as(Final&Save&w&q&Prev&Done).
destruct(live_cache_unique ep ws item w q New Prev)as(-> & ->).
assert(Pass:Yb8 x tailfin bs tx msg fence first).
{ exact(YeO x mid tailfin _ _ _ _ _(Ya4 x mid _ _ _ _ _ Frame)
(YeO mid ep tailfin _ _ _ _ _ Move Save)). }
assert(Accounts:account_snapshot x tailfin bs tx).
{ exact(Ych x mid tailfin bs tx(YdX x x mid bs tx Frame(Yjd x bs tx))
(YiaG mid ep fin tailfin bs pl rows n bo arr tx log buf msg fence first _(Yh5 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Epi Groups Root(eq_trans Back End))). }
assert(OldSegment:YJL x tailfin tx).
{ intros base len a Lo Size Fits Inside.
pose proof(YieL mid ep bs pl rows n bo arr tx log buf msg fence first _ floor
Mm(Ycc x mid Frame Links)Bounds(Yh5 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Epi base len Lo Size Fits a Inside)as Keep.
change(memory(Yl tailfin)a=memory(Yl x)a).
rewrite Back,End,<-Frame;change(memory fin a=memory mid a);now rewrite(YOc ep fin Root). }
assert(TxFields:Yb1 tailfin tx).
{ pose proof Owner as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_)).
refine(YhK ep tailfin tx(proj1(EpLinks bs tx Bs Ts))_).
intros spec In;unfold QY.Yj.
assert(EqMem:memory tailfin=memory ep).
{ change(memory(Yl tailfin)=memory ep);rewrite Back,End;exact(YOc ep fin Root). }
now rewrite EqMem. }
split;[exact Final|exists x,ws,item;refine(conj Pr(conj On(conj Lt(conj(conj Pass(conj Accounts(conj OldSegment TxFields)))(conj _(conj Done _))))))].
- change(YaC(Yl x)ws item);now rewrite<-Frame.
- split.
{ pose proof Final as(_&_&_&_&_& (_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_)).
intros low(addr&LiveFloor).
exact(Yif0 mid ep fin tailfin bs pl rows n bo arr tx log buf msg fence first _ floor ws item
Mm(Ycc x mid Frame Links)Bounds Epi Groups(Yh5 bs pl rows n bo arr tx log buf msg fence first x mid _ Frame Store)Root(eq_trans Back End)Bs Ts Old Done low(ex_intro _ addr(YVa x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame LiveFloor))). }
intros dir before packet Reads Layout Zone.
assert(Cx:YaC x ws item)by(change(YaC(Yl x)ws item);now rewrite<-Frame).
intro NewCache;exact(YjHG x mid ep fin tailfin before bs pl rows n bo arr tx log buf msg fence first _ dir packet ws item Mx Store Reads Layout Zone Cx NewCache Frame Epi Protect Groups Root(eq_trans Back End)).
Qed.
End Qcs5.
Module Qcs6.
Import Qea Q5U Qdo QuM.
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
Import QaA QcI Q8N QbT Qar QT QU Qca QkD Qba QaF QaD Qbx Qa1 QaK Qcg Qai Qeg QJ QaV Qac QtZ Qfm QeT QcTZ Qca4 Qiu Qq0 Qie Qca7 Qca8 Qb4 Qe9 Qct Qaa QN Qb52 QG Qaz Qcu Qb6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qca9 QTH Qcs4 Qcs5.
Theorem YjHJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yne head ->Y4c head ->YIA head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->YiRx start head lower bs tx msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Yax x) ->evaluate(driver,head)=(Some(panSem.Return result),last) ->Yl tailfin=Yl last ->Ykw tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
exists x ws item,Qbx.driver_prefix head x/\Yam Yap x=true/\
clock last<clock x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJL x tailfin tx/\Yb1 tailfin tx) /\YaC x ws item/\YaC tailfin ws item/\
Yiey x tailfin tailfin bs pl rows n bo arr tx log buf msg fence first/\
YjHH x tailfin bs arr tx msg fence first ws item.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
destruct(Yif7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(_&Init).
destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(YjHI input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(w2n tx)Live last tailfin result
D(Yn _ _ _ _ _ _ Sys Path) (conj Before(conj JEnd(conj Gap(conj Arr Arr))))Init Packets Steps Ready Drive ltac:(lia)End).
Qed.
End Qcs6.
Module Qcs7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QcI Qn7 Qfo QY QbF QZ Qbp9 QFP Qfm QaR Qaq Qas Qae QfM.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
 
Theorem YjHK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet(stop:word 64):let base:=YS bs pl rows n bo arr tx log builder fence first in
Y7 s bs tx msg fence first(Yah base packet stop) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall ws item,YaC s ws item ->forall b len,YZ item b len ->YV b len packet 96) ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->Ykw t bs pl rows n bo arr tx log builder msg fence first/\
(forall w q,YaC t w q ->YaC s w q).
Proof.
intros base RT Packet End D Byte Keep Keys World Gap(ws&item&G&Placed&Live&Tables).
pose proof RT as(h&old&fresh&warm&_&_&_&Bl&Tr&Msg&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
specialize(Gap ws item Live).
enough(Both:YaC t ws item/\Ykw t bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(proj2 Both)|].
intros w q Q;destruct(live_cache_unique t ws item w q(proj1 Both)Q)as(-> & ->);exact Live. }
destruct Live as(hp&H&A&Cap&Low&Cache).
pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Final:YaC t ws item).
{ exists hp;split;[unfold Yo;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(Yiz s t hp hp ws item Cache(N.le_refl _)World D Byte _)))).
intros b len a Reg[L R];apply Keep;intros i I E;subst a.
rewrite Yq in L,R by lia.
destruct Reg as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);unfold YV in Gap;lia]. }
split;[exact Final|].
exists ws,item;split;[exact G|split].
- exists lo,hi;split;[exact Min|].
apply(Yrr s t ws bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Keep;intros i I E;subst a;rewrite Yq in R by lia;lia.
- split;[exact Final|].
pose proof(YM6 s bs tx msg fence first base(fun b len=>b=packet/\len=w2n stop-w2n packet)_ RT Tables)as Both.
pose proof(Yh4D s t bs tx msg fence first _ packet(w2n stop-w2n packet)Both(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto))
(Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
exact(Yej t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
End Qcs7.
Module Qcs8.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA QaB QfM QbpA Qar QY QT Qa2 QU Qca Qbc Qe6 Qav QbF Qba Qaj QaM Qbx Qa1 QQ QiV QcH QaK QmJ Qbr Qab Qai Qav6 QFP QbB Qaf QbnR QJ QaV QJ6 Qo9 Qac Qfm QeT Qcs7 QcSn QgG Qe9 Qaa QaR QN Qaq Qas QG Qaz QxS QbN Qbo QVO Qauw Qaut Qbq1 QaS QcI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YjHL {F}(s t:state 64 F)msg ptr packet:mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybf s Ycj en/\evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros M Msg Region Cell Low Run.
destruct(Yh5V s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeFn post last packet a(ValWord packet)(YP _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yl t)=memaddrs(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yl t)=be(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k Yrf ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbI k _(Ybx k 5)YkN(Check k K)post last _(YP _ _(proj1 M)_ _ ResultAt)Result). }
exists en,mid,frame,stop.
exact(conj At(conj Body(conj Message(conj Layout(conj Room(conj Span96(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT))))))))).
Qed.
Theorem YjHM input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists after tailfin child before packet msg(stop:word 64),reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after/\
evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")packet/\Ya after(strlit "msg")msg/\
w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaJ(w2n packet+96)(globals after) /\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(YiNL input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(wrapper&last&msg&fence&first&Site&Wrap&Exit&TimeW&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YIt start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8T input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YjHL entry returned msg ptr out Mw eq_refl Region Cell Low R)as(en&mid&frame&stop&E&Body&Name&Prefix&Room&Len&Dom&Byte&Keep&KeysR).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(Yn _ _ _ _ _ _ In E)as Visit.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
assert(U1:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E0 B;exact(U p x f args b ls sh C0 S A E0 ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
destruct Prefix as[Heap Top Align Span Bs Ts _ _ _].
destruct(YeGQ input ctxt s0 k lower en mid frame msg stop D U1 P1(Yn _ _ _ _ _ _ At Visit)Name Sized Top Align ltac:(lia)Body ltac:(lia))as(after&last0&Opened&Ret&_&Mid&_& (_&MA) &_&_&_&_&Fr&_).
exists after,last0,frame,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),out,msg,stop.
split;[exact(Yn _ _ _ _ _ _ Visit Opened)|split;[exact Ret|split;[exact I|split;[apply YaS|]]]].
refine(conj MA(conj Room(conj Len _))).
split;[exists stop;split;[exact(table_heap_after _ _ _ _ Fr)|lia]|].
split;[|split;[|split]].
- change(memaddrs returned=memaddrs(Yl last0));rewrite<-Mid;exact Dom.
- change(be returned=be(Yl last0));rewrite<-Mid;exact Byte.
- intros a Away;change(memory returned a=memory(Yl last0)a);rewrite<-Mid;exact(Keep a Away).
- intros key K;change(FLOOKUP(globals returned)key=FLOOKUP(globals(Yl last0))key);rewrite<-Mid;exact(KeysR key K).
Qed.
Theorem YjHN input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg(head:state 64 HostMemory.HostMemory)tx log buf fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) ->Ya after(strlit "msg")msg ->Ykw tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(exists x ws item,Qbx.driver_prefix head x/\Yam Yap x=true/\
lower<clock x/\YaC x ws item/\YaC tailfin ws item) ->exists before packet,reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
YaJ(w2n packet+96)(globals after) /\
memaddrs before=memaddrs tailfin/\be before=be tailfin/\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k Yrf ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) /\
(forall stop:word 64,w2n packet+96<=w2n stop ->Y7 tailfin bs tx msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,YaC x ws item ->forall b len,YZ item b len ->YV b len packet 96) ->Ykw before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YaC tailfin w q)).
Proof.
intros D start At U P Cut Run Cat Cache Lo A T Msg Owner(x&ws&item&Pr&On&Lt&Old&New).
destruct(YjHM input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(a&t&c&before&packet&m&top&A2&T2&B&O&Name&Room&Len&Init&Dom&Byte&Keep&Keys).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(a=after)by exact(YNi sys a after(proj1 Ms)
(Yn _ _ _ _ _ _ A2(Yqy a))(Yn _ _ _ _ _ _ A(Yqy after))).
subst a;rewrite T in T2;injection T2 as Ec Et;subst t.
unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
exists before,packet;refine(conj B(conj O(conj Room(conj Init(conj Dom(conj Byte(conj Keep(conj Keys _)))))))).
intros stop Size RT Clear.
refine(YjHK tailfin before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
RT Room Size Dom Byte Keep Keys(Yh4G sys after tailfin before child Ms A T B)_ Owner).
intros w q Q;destruct(live_cache_unique tailfin ws item w q New Q)as(-> & ->).
exact(Clear x Pr On Lt _ _ Old).
Qed.
End Qcs8.
Module Qcs9.
Import Qls Q8A Qea Q5U Qdo Qpf QcZz QzW QzL QHB QBH QuM Qqw Qnp QYw.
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
Import QaA Q8N QbT Qar QT QU Qca QkD QbF Qba QaF Qaj Qbx Qa1 QQ QaK Qab Qai Qeg Qaf QJ QaV Qfm QeT QrJ Qcs8 QcTr Qca9 Qiu Qca7 Qb4 Qe9 Qct Qaa QaR QN QG Qaz QbN Qcu Qfo Qb6 QlS QcYy Qan Qie Qr4 Qaq QfM QcI Qas Qca3 QcaB QcF Qae Q80.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QTH Qcs4 Qcs5 Qcs6.
Theorem YjHO input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall h w q,Yo sys h ->YbX sys h w q ->YiK bs buf q) ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yne head ->Y4c head ->YIA head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->YiRx start head lower bs tx msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Yax x) ->exists before packet tailfin x,reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
Qbx.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\
live_history Live head x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJL x tailfin tx/\Yb1 tailfin tx) /\
(forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->Yibu start head lower bs pl rows n bo arr tx log buf msg fence first ->Ykw before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YmP bs arr tx packet q/\YiK bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpP tx prev q) /\
Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\
YqS tailfin before tx packet/\
Yiey x tailfin before bs pl rows n bo arr tx log buf msg fence first/\
(forall dir,Y37 bs arr tx msg fence first dir x ->YlM x dir ->YQY x dir tx(dimword 64) ->YlM before dir/\Yo5 before dir tx/\
(forall area,YdK x dir area ->YdK before dir area))).
Proof.
intros D start Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr(Min&Ord)Packets Steps Ready.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
destruct(Yif4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tailfin&last&result&Child&Drive&End) &_&Identity&_).
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(YaO _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
destruct(YjHJ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End)as(Owner&x&ws&item&Pr&On&Lt&Pass&Old&New&Iterator&Transfer).
assert(Enough:lower<clock x)by lia.
destruct(YjHN input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg head tx log buf fence first
D Sys U P Cut Run Prior Cache Lo Tail Child Msg Owner(ex_intro _ x(ex_intro _ ws(ex_intro _ item(conj Pr(conj On(conj Enough(conj Old New))))))))as(b&packet&B&O&Fit&Alloc&Dom&Byte&Write&Keys&Publish).
exists b,packet,tailfin,x;refine(conj B(conj O(conj Fit(conj Child _)))).
refine(conj Pr(conj On(conj Enough(conj(proj1(Ready x Pr On Enough))(conj Pass _))))).
intros stop owns Size RT Region Remain.
pose proof Group as(_&_&_&_&_&_&_&BT&TF&FM&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yif7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Init).
assert(Heads:forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->lower<clock y ->Yro start bs pl rows n bo arr tx log buf msg fence first y).
{ intros y Py Oy Ly.
destruct(Ready y Py Oy Ly)as(Hist&_).
pose proof(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Init Packets Steps y Hist Oy ltac:(lia))as Chains.
destruct(Packets y Hist Oy ltac:(lia))as(Full&Stack&Own&Order).
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(Yibv input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first
D Site U P Front Before After Heads Remain)as Carry.
pose proof(Yibq after head lower packet(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Tail))Alloc(Yn _ _ _ _ _ _ At Head)Carry)as Grow.
destruct Owner as(w0&q0&_&_&_&Tables).
pose proof(Yij tailfin bs tx msg fence first _ _ Tables(proj1 Pass _ RT))as Both.
assert(CacheHeads:forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->lower<clock y ->exists w q,YaC y w q).
{ intros y Py Oy Ly.
destruct(Heads y Py Oy Ly)as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_&_&_&Chains).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Chains ev rec tail(conj E(conj Cur Spill)))as((w&q&_&_&C&_) &_).
exists w,q;exact C.
}
assert(Bands:forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->lower<clock y ->forall w q,YaC y w q ->YmP bs arr tx packet q/\YiK bs buf q).
{ refine(YifA start sys head lower bs arr tx packet buf(path_mapped _ _ _ _ M Site)Min Ord BufStart BufEnd ltac:(lia)Cache BufGap Identity CacheHeads Grow). }
assert(Clear:forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->lower<clock y ->forall w q,YaC y w q ->forall c k,YZ q c k ->YV c k packet 96).
{ intros y Py Oy Ly w q Q c sz Seg.
pose proof(proj1(Bands y Py Oy Ly w q Q)c sz Seg);unfold YV;lia. }
assert(Rt:Y7 tailfin bs tx msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)).
{ refine(Yej tailfin bs tx msg fence first _ _ Both _).
intros p n0[J|(-> & ->)];[left;now left|right;exact Region]. }
destruct(Publish stop Size Rt Clear)as(Own&Back).
split;[exact Own|split].
- intros w q Q;destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
exact(Bands x Pr On Enough ws item Old).
- split.
{ intros v prev w q PriorCache Q.
destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
destruct Identity as(v0&prev0&Seed&HeadSeed).
destruct(live_cache_unique sys v prev v0 prev0 PriorCache Seed)as(-> & ->).
exact(Yiep head lower tx packet prev(path_mapped _ _ _ _ M Site)ltac:(lia) (ex_intro _ v HeadSeed)CacheHeads Grow x Pr On Enough ws item Old). }
split;[exact(conj Rt(conj Dom(conj Byte(conj Write Keys))))|].
split.
{ refine(Yiet tailfin b bs tx msg fence first _ packet(w2n stop-w2n packet)Rt(or_intror(conj eq_refl eq_refl))ltac:(lia)Fit ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys). }
split;[exact(Yiez x tailfin b _ _ _ _ _ _ _ _ _ _ _ _ Iterator Back)|].
intros dir Reads Layout Zone.
destruct Own as(w&q&_&_&LiveB&_).
destruct(live_cache_unique tailfin ws item w q New(Back w q LiveB))as(-> & ->).
exact(Transfer dir b packet Reads Layout Zone LiveB ltac:(lia)ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys).
Qed.
End Qcs9.
Module QcsA.
Import Qlp Qls Q8A Qea Q5U Qdo Qpf QcZz QzW QzL QHB QBH QuM Qqw Qnp QYw.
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
Import QaA Qb6 Q8N QbT Qar QT QU Qdz Qca QkD Qan Qba Qaj Qbx Qa1 QQ QaK Qai Qeg QJ Qfm QeT Qca9 QcaA QcYz Qsy Qov Qjk Qiu QeX Qq0 QtS QcVK QtC Qj3 Qb4 Qe9 Qct Qaa QaI QaR QN QG Qaz QbN Qcu Qfr Qra QbK QaF Qac Qid Qms QaD Qab QuZ Qm4 QrJ Qie Qr4 QcI Qca3 QcaB QcF Qae Q80.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qrw QTH Qcs4 Qcs5 Qcs6 Qcs9.
Theorem YjHP input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns(Live Extra:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall h w q,Yo sys h ->YbX sys h w q ->YiK bs buf q) ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yne head ->Y4c head ->YIA head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->Yj5 head lower Live ->Yi5 head msg owns ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->YqA start lower ->YZL start lower ->YiLZ head lower bs tx msg fence first Live ->Ygo start(high+1) ->YvU start high ->
((forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a lower ->YfM sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5D head(clock last-1)) ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) /\
exists before packet tailfin x,reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\
evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
Qbx.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\
live_history Live head x/\Live x/\Extra x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YJL x tailfin tx/\Yb1 tailfin tx) /\
(forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->Ykw before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YmP bs arr tx packet q/\YiK bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpP tx prev q) /\
Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\
YqS tailfin before tx packet/\
Yiey x tailfin before bs pl rows n bo arr tx log buf msg fence first/\
(forall dir,Y37 bs arr tx msg fence first dir x ->YlM x dir ->YQY x dir tx(dimword 64) ->YlM before dir/\Yo5 before dir tx/\
(forall area,YdK x dir area ->YdK before dir area))).
Proof.
intros D start lower Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean Prefix.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yif7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
set(floor:=w2n tx).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&directory&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbO bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr Arr)))). }
destruct(YifB input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live
D Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&_&Steps).
pose proof(proj2(Yiby start head lower bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Writers))as Move.
assert(Storage:forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Same&Hist).
pose proof(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x Hist On Time)as Chains.
destruct(proj1(proj2(Heads x Hist On Time)))as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Same(Chains ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history Live head last ->lower<clock last ->Y5D head(clock last-1)).
{ refine(Yic0 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D M Site U P Front Before After Fuel Buff Writers _).
intros x Pr On Time Hist.
destruct(Packets x Hist On ltac:(lia))as(Full&Stack&Own&Order).
pose proof(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x Hist On ltac:(lia))as Chains.
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Every:forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x).
{ intros x H O T;exact(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D Site Before After Entry Packets Steps x H O T). }
split;[exact Every|].
specialize(Prefix Every Storage).
assert(Stored:forall a,YdE Live head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Eq&Hist);apply Storage;exists x.
split;[exact Pr|split;[exact On|split;[unfold lower in*;lia|exact(conj Eq Hist)]]]. }
specialize(Prefix(fun sel=>Yic1 head lower bs pl rows n bo arr tx log buf msg fence first Live sel(path_mapped _ _ _ _ M Site)Stored Moves)Moves).
assert(Ready:forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Yax x).
{ intros x P0 On Lt;destruct(Prefix x P0 On Lt)as(H&L&_);exact(conj H(proj2(proj2(Tables x L)))). }
destruct(YjHO input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first Live
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Packets Steps Ready)as(b&packet&tailfin&x&B&O&Fit&Child&Pr&On&Lt&H&Pass&Publish).
exists b,packet,tailfin,x.
refine(conj B(conj O(conj Fit(conj Child(conj Pr(conj On(conj Lt(conj H(conj(proj1(proj2(Prefix x Pr On Lt)))(conj(proj2(proj2(Prefix x Pr On Lt)))(conj Pass _))))))))))).
intros stop finalRegions Size RT Region;exact(Publish stop finalRegions Size RT Region(Move(fun u Pre Enabled Time=>proj1(Prefix u Pre Enabled Time)))).
Qed.
End QcsA.
Module QcsB.
Import QTH QrC QcZw Qcal Q6Q Qqb Qkq Qvf Qr6 QaV QuS QrS Qb9 Qcam Qls Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QHB QBH QuM Q5E QeE Qqw Qnp.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qb6 Qfo Q8N QbT Qar Qb5 QT QU Qdz Qca QkD Qan Qba QaF Qaj Qbx Qa1 QQ QaK Qcg Qab Qai Qcr Qeg QJ Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qb4 Qe9 Qct Qaa QaR QN QhQ QG Qa8 Qaz QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid.
Import QWA FrameIterationWork.
Import QcTb Qu6 QfO Qad Qcbe Qcbb Qcbc Qcbd QdW Qas Qlz QYw QmA QdB Qcbg Qcc4 Qm4 QYl QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq Qcv QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Qae Q80.
Open Scope N_scope.
Import QnM Qmm QcTZ Qls Qca7.
Local Opaque evaluate Yh guestAst.
Import QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI.
Import Q75 QiL QiG Qms QFP QZ QaR Qac Qae QQ.
Import Qcgw Qcgx Qch6 Qch9 Qkm Qsj QnM QchA QTH Qcs4 Qcs5 Qcs6 Qcs9 QcsA Qcgu.
Theorem YjHQ input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):let bytes:=w2n stop-w2n reservation in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
let Live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbY start high ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->Yi5 head msg owns ->
(Yne(Yc0 head) ->YoC head bs msg(Yc0 head)) ->
(forall ev,YF head ev ->Ybg head ev msg) ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym2 owns head ->Yih sys(YcS(YhZ sys)) ->
(forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q) ->
(forall q,target_clear sys bs tx arr q ->forall b len,YZ q b len ->owns b len) ->
(forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yax x) /\Ycl x in
WideLive head ->Ye4 dir(w2n arr+128) (w2n tx)wide head ->YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YE bs)+64<=w2n log ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
Qbx.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\
live_history Live head x/\YlM x dir/\
Y37 bs arr tx msg fence first dir x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YJL x tailfin tx/\Yb1 tailfin tx) /\Live x/\
Ywy sys head x bs tx arr) /\
Ykw before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YmP bs arr tx reservation q/\YiK bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpP tx prev q) /\
w2n msg+176<=w2n reservation/\
Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\
YqS tailfin before tx reservation/\
Ys9(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\
Yby before msg/\
Ymf before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\
YlM before dir/\Yo5 before dir tx/\
(forall area,Yih sys(YcS area) ->YdK x dir area) /\
(forall area,Yih sys(YcS area) ->YdK before dir area).
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycp _ _ _ U0 P0)as(U&P).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yijm input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first
D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low)
(Yn _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yif7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbO bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Ygl start driver head).
{ exists out;exact(conj Out(Yn _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yih sys(YcS bound) ->YdK head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yipr head dir bound tx(proj1(YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head
ltac:(intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdK head dir(YcS(YhZ sys)tx) /\(forall m,Ya after(strlit "msg")m ->Yby head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(YhZ sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YiP3 head dir tx _ Area)as Seed.
destruct(Yif4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yo sys hp ->YbX sys hp w q ->YiK bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yo in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhdN sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(Yic2 head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QdW.Yen head hp dir parts records zones b len \/Qas.YZ index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Ye4 dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yic4 head(w2n tx)owns).
pose proof(YhdL sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yic6 head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yic5 head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yb6 20 base q ->Yb6 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yi5 head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Ym2 owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YO2 input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
YqJ).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXW input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygl start Qcv.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHI input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YigX bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head high Mhead Own Room Bound Geo Setters)as Pending.
 
assert(ReadParts:forall cut,high<=cut ->Yj5 head cut Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a(cut+1) ->YfM sel a) ->
(forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu) /\
Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YD QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycp _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbY start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
YqJ).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu).
{ intros a Here Names.
refine(YHI input ctxt s0 k cut Ybu a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->YXV Qcv.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qav.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0K bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Ye4 dir(w2n arr+128) (w2n tx)owns a).
{ exact(YOA a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(Yidm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Yipp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(Yiea bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>YigZ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YiqQ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(Qav.Yae _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YB in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YBg Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(YigV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YBg Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ylz _ _ _ _ O)))))))x Hist On ltac:(lia)in
conj(YOA x dir(w2n arr+128) (w2n tx)sel owns Incl Read)
(ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YTH _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(YibA bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)))as Step.
destruct(Yib8 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a lower ->YfM sel a) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->Ywy sys head x bs tx arr) /\
YicB Live head dir(w2n tx)high(w2n arr+128)sel/\
(forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->Ye4 dir(w2n arr+128) (w2n tx)sel x) /\
Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya8 head ht tx item originItem(YaQ _ _ _ Ri)
(YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:Yib6 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YnB _ _ _ _ pre a Same(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiVp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(Yib7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q2o.Yij4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(Yze pre a dir _ Frame(Y5f _ _ _ _ _(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yij5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiVq input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:Yj5 head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yej x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) /\Ywy sys head x bs tx arr/\YQY x dir tx(dimword 64) /\YlM x dir/\Y37 bs arr tx msg fence first dir x/\
(forall bound,Yih sys(YcS bound) ->YdK x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a lower ->YfM sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5D head(clock last-1)) ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:YfM sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yo in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YicD Live head dir tx high(w2n arr+128)sel Mhead Selected(YicC head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(Yicj Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdE Live head a high)by(exists a;exact(conj(YTH Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yips Live head dir bound(w2n tx)high(w2n arr+128)sel
Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yej x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjHP input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YGo sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yej y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(Yib2 input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yiiz bs pl rows n bo arr tx log buf msg fence first head lower Live start
Mhead Actions Heads Every)as NonLog.
pose proof(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter
ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi)))
(fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yiir bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yiip bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YiiH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head lower Mhead Readers)as Steps.
pose proof(YenA Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ych head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaO _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0U bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&_).
pose proof(YiqR final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YQ _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:Yby before msg).
{ assert(Continue:Yipv head msg high).
{ refine(Yiq0 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Ylz _ _ _(high+1)Past0)).
- refine(YiqL bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun z OriginZ=>StorageExit z(Ylz _ _ _ high OriginZ))
(N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yipy final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
SourcePub End0 Room Size _).
refine(Yipx head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live
Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yih sys(YcS area) ->YdK before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound AtBuilder)))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yij0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L)
(fun addr Seed0=>YiiQ bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(YiiS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z)
(YiiV bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiY bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L))))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiic bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiif bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiik bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z)
(Yiin bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z)
(Yiix bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables
Heads Every(fun _ z=>z)
(Yiiy bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End QcsB.
Module QcsC.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i Q2G Qaz.
Import QchM QchR Qls Qmm Q5U QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QcN Qb9 Qcj.
Import Qcha Qche Qca0 QzL QHB QWZ QfO QiG Qb7e QEd.
Import Qchh Qchi Qchg Qchf Qchj Qce0 Qbp3 QchU Qc8R Qsj QSb Q8A QchZ Qa3 QeJ Qb6 QEI Q6D Q1x QwC Qchk Qtz QcoT QcoU QcoV.
Theorem YjHR(sys x tailfin before b last prior:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first
hp oldDir prev oldPacket registry regions records zones oldX:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let P:=YnV last hp oldDir registry regions oldX in
Ybs x bs pl rows n bo arr tx log buf cell dir floor msg fence first(YBV sys bs tx arr owns)packet(w2n stop-w2n packet) ->Yb8 x tailfin bs tx msg fence first ->Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yl b=Yl before ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yo sys tx ->Y8A sys bs arr prev last hp oldDir prior oldPacket registry regions records zones oldX ->Yix1 last sys hp oldDir bs arr buf records zones oldX ->YZa sys bs tx arr P ->YLI sys b ->Yby b msg ->Ymf b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->YirF b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(YBE P).
Proof.
intros owns P Reg Pass Pub Frame Low Key KFront Front Room Size Ptr Saved Sources Clear Origin Warm Packet.
destruct(YirL sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P
Reg Pass Pub Frame Room Size ltac:(lia)ltac:(lia)Clear)as(R&Q).
refine(conj Warm(conj(conj R Packet)_)).
pose proof(Sources)as(ps&Buf&Cover&_&_&_&_&Back&_).
pose proof(Saved)as(_&_&_&Group&Accounts&_&_&_&_&Grow&_).
specialize(Grow tx Ptr).
assert(Old:forall c len,oldX c len ->88<=w2n c/\w2n c+len<=w2n tx/\YBE P c len).
{ intros c len Part.
destruct(proj1 Group)as(_&Sep&_);destruct(Sep c len Part)as(A&_&E&_).
split;[exact A|split;[lia|]].
intros d k J;destruct(Y8C oldX prior last hp registry regions oldPacket oldDir Group Accounts d k J)as(_&_&_&Away).
exact(Away c len Part). }
destruct(Old buf 64 Buf)as(BLow&BEnd&BSafe).
pose proof R as(top&_&_&_&Top&_&_&_&TF&FM&_).
exists(available P packet top).
refine(YirK b bs tx msg fence first owns P packet top buf arr hp(w2n stop-w2n packet)R Q(or_intror(conj eq_refl eq_refl))ltac:(lia)Top Low Key KFront Front Room BLow BEnd BSafe(proj1 Clear)_).
intros t ac T Ready Name c len Seg.
destruct(YCa last sys b Back Origin t ac T Ready Name)as(h0&H0&A&G).
destruct(Old c len(Cover h0 ac H0 A(or_intror G)c len Seg))as(L&E&Avoid).
destruct(Packet)as(y&parts&rs&zs&os&fs&index&Y&_&_&_&_&_&_&Nm&_&_&I&_&_&_&_&_&_&_&Away).
rewrite Nm in Name;injection Name as Eq.
assert(index=ac)by exact(Ya8 b y t index ac(YaQ b y index I)
(YaQ b t ac Ready)Eq).
subst index.
destruct A as(BL&BW&Wide&Live).
destruct(Yhi last h0 _ _ _ _ Live BL Wide c len Seg)as(_&W&_).
specialize(Away c len Seg);unfold Yo in T;rewrite Top in T;injection T as<-.
refine(conj L(conj W(conj _(conj _ Avoid)))).
-
destruct R as(y0&_&_&_&Hp&_&_&_&_&_&M&End&_).
unfold Yo in Hp;rewrite Top in Hp;injection Hp as<-;lia.
- unfold YV in*;lia.
Qed.
End QcsC.
Module QcsD.
Import QcTv Q15 QcU1 Qaq Qsj Qkm Qas QcTl QcU2 Qdo.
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
Import Qtx Qgf QcQJ Qahn Qb2 QbT QbP Qar Qob QCi QT QK5 QU Qca Qbz Qav QKB Qan Qaj Qex QcTe QGu QQw QaZ QQ Qdm QrH Qab Qai QnD Qc2 QJ QiH Qqt QcU1 Qfc QQC Qwr Qaa QN QG QTK Qav2 QjR Qave QOD QPv Qae Qbf Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import QcHE QgT.
Theorem later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv wrapper0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->YcG sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yhl wrapper0 ->Yax wrapper0/\
exists tx,Yo sys tx/\FLOOKUP(globals wrapper0)(strlit "ts")=Some(ValWord tx) /\
account_snapshot sys wrapper0 bs tx/\(forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys wrapper0).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeG2 start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yx0,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yx0 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRF true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YtW start sys mid lower M Base FreshSite U P Tsys Fresh)as(base&H&Ts&_&Dfresh&Bfresh&Older).
pose proof Group as(_&_&_&_&_&_&BsEnd&_&_&Ts0&_).
rewrite Ts0 in Ts;injection Ts as<-.
assert(Bound:forall hp,Yo sys hp ->w2n bs+80<=w2n hp).
{ intros hp Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;lia. }
assert(Links:Yax mid).
{ apply(Yhs6 start sys mid lower M Base FreshSite U P Tsys Fresh);intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as<-.
split;[lia|exact(conj(Bound h1 Hh)SysLinks)]. }
destruct(YeHD input ctxt s0 k b sys ext_body ent pl target lower D Beacon Pl At Origin Tsys U P Visit)as(nib0&N0&Nlow&Sponge&_).
pose proof(YiPA start sys target M Base At Origin)as AlT.
destruct(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge&Ce).
pose proof(YiQV input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as Post.
pose proof(YiQX input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as ReadSnap.
pose proof(YeGF bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(Yn _ _ _ _ _ _ Site Visit)
(conj Ge Ce)ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as Done.
destruct(YHl bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
destruct(Yd7m YGu Yll Yhl ready last rv
returning_system_constructor_path Tail)as(wrapper&final&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Next From)as W.
assert(wrapper0=wrapper)by exact(Yef9 sys wrapper0 wrapper(proj1 Ms)Hit W);subst wrapper0.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bg&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Next Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M Base Full Hn)as Aln.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQw.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup&_).
split.
2:{ exists tx;split;[exact H|split].
- destruct WGroup as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- assert(Low:88<=w2n bs)by(pose proof(proj1 S)as(_&L1&L2&_);lia).
split.
2:{ intros q Clear c len x Seg Cell.
destruct(YeYN start sys mid M Base FreshSite Fresh)as(owner0&Tx0&Fields).
rewrite Ts0 in Tx0;injection Tx0 as<-.
pose proof(YiPn sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)as Seed.
pose proof(target_ext_code sys q input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0
D Out(Yn _ _ _ _ _ _ Site Visit) (YiQT ent bs pl rows n bo arr tx log buf target Ge Lo Near)Ce ltac:(lia)N0 ltac:(lia)ltac:(lia)Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(YdX sys mid ent bs tx eq_refl Seed)Fields Call PostTime c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg)as(Gap&_&End).
unfold YB in Cell.
exact(eq_trans(Keep x ltac:(lia))(eq_trans Same(Older x ltac:(lia)ltac:(lia)))). }
refine(Ych sys mid wrapper bs tx(YiPn sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)_).
refine(Ych mid ready wrapper bs tx(YdX mid post ready bs tx eq_refl(Ych mid ent post bs tx(YdX mid mid ent bs tx eq_refl(Yjd mid bs tx))ReadSnap))_).
exact(YiPo ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp
Tables Ptr Low Dom Byte(fun a _=>Keep a)). }
refine(Y52 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hp next Ptr Hn ltac:(lia)Dom Byte _(Ycc post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yo in Ptr,E;rewrite Ptr in E;injection E as<-;exact(Keep a0 F).
Qed.
End QcsD.
Module QcsE.
Import Qsj Qkm Qas QcTl Qdo.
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
Import Qgf QcQJ Qb2 QbT Qar QT QU Qca Qe6 Qav Qaj Qex QQ QcH QaK Qab Qai QbB QJ Qo9 Qqt Qls QcTK QwC QcTC Qfc Qaa QN QG QTK QxS Qae QavX Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import QcHE QgT QcsD.
Theorem later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->YcG sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Ycj process ->Yax process/\
exists tx,Yo sys tx/\FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) /\
account_snapshot sys process bs tx/\(forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys process).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YhbV sys bo arr pl rows n bs cell S)as SeedArea.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YiOV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv YPL SeedArea
D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
destruct(later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv call
D Beacon Pl SysLinks Out Site U P Cut Run S CellFit CallSite)as(Links&tx0&TxBase&TxName&Snap&Carry).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YIt start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeS _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Yfh val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YiO1 wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet(YPL owner)Mw Message Region Field Lo G(YXk call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&HF&Tables&Scan).
assert(en=process)by exact(YeH3 sys en process(proj1(path_mapped _ _ _ _ M At))
(Yn _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct HF as[H T A Span _ _ Dom Byte Older].
split.
2:{ pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as<-.
exists tx0;split;[exact TxBase|split].
- destruct Tables as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
change(Yo wrapper h0)in P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ych sys call process bs tx0 Snap _).
exact(YiPo call process bs pl rows n bo arr tx0 log(BuilderKeyBuffer buf)hp
G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y52 wrapper process bs pl rows n bo arr owner log(BuilderKeyBuffer buf)G Tables hp top H T(proj1 Span)Dom Byte _(Ycc call wrapper eq_refl Links)).
intros h a P0 L K;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QcsE.
Module QcsF.
Import Qsj Qkm Qas QcTl Qdo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQJ Qb2 QbT Qar QT QU Qca Qex Qai Qav6 Qaf QbnR QJ Qqt Qcb Qe9 Qaa QN QG QTK QcYk Qae QVO Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation builder:=Qar.BuilderKeyBuffer.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QcHE QgT QcZ2 QcsD QcsE.
Theorem later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv after:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->YcG sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay after ->Yax after/\
(forall tx,Yo sys tx ->FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\account_snapshot sys after bs tx/\(forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys after)).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YibM input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
destruct(later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process
D Beacon Pl SysLinks Out Site U P Cut Run S CellFit Body)as(Links&tx0&TxBase&TxName&Snap&Carry).
destruct(Ycp _ _ _ U P)as(Un&Pn).
destruct(YeGR input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D Un Pn(Yn _ _ _ _ _ _ Root Body)Name Empty G Process Tmid)as(other&z&Tail&_&_&_&_&_&_&_&_&Group&hp&Frame&_).
assert(other=after).
{ apply(YNi sys other after(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Root)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body Tail)(Yqy other)).
- exact(Yn _ _ _ _ _ _ Hit(Yqy after)). }
subst other.
destruct Frame as[H T A Span _ _ Dom Byte Older].
split.
2:{ intros tr Htr;unfold Yo in Htr,TxBase;rewrite TxBase in Htr;injection Htr as<-.
pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as Eq;subst tx0.
split;[destruct Group as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg|].
split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
unfold Yo in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ych sys process after bs tx Snap _).
exact(YiPo process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp
G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y52 process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)G Group hp hp H T(proj1 Span)Dom Byte _ Links).
intros h a P0 L K;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QcsF.
Module QcsG.
Import QcU4 Qsj Qkm Qdo QDd QBa Ql7 Qas Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qgf QcQL Qb2 QbT Qar QY QT QU Qca Qav QbF QZ QlP Qaj Qex QcTe QQw QD9 QQ QaK Qyp Qab Qai Qga Qav7 Qaf QbnR QJ QaV Qaw1 Qac Qah Qqt QcZ2 QcZ3 Qe9 Qaa QN Qi0 QG QTK Qave Qav8 QcYk Qbf QVO Qcu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QcHE QgT Qcgl QcsD QcsE QcsF.
Theorem later_ready_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry ready:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->Ya b(strlit "pl")pl ->YcG sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay entry ->reached Yay entry prepared ready ->Yax ready/\(forall owner,Yo sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Yb9(YZ q)sys ready)).
Proof.
intros D start Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit Rdy.
destruct(later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry
D Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit)as(Live&StartRows).
pose proof(YibM input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros x len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args cal ls sh C0 S0 A E B Arenas;exact(U p x f args cal ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeGT input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as Code.
assert(after=entry).
{ apply(YNi sys after entry Code).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Body TailAt)(Yqy after)).
- exact(Yn _ _ _ _ _ _ Hit(Yqy entry)). }
subst entry.
pose proof(Yn _ _ _ _ _ _ Hit Rdy)as Scope.
assert(Success:evaluate(preparation,after)=(None,ready)).
{ apply(YeHm sys after ready Code);
[exact(Yn _ _ _ _ _ _ Hit(Yqy after))|exact Scope]. }
assert(Keep:forall finish,YBS false after finish tailfin(ValWord child) ->memaddrs finish=memaddrs after ->be finish=be after ->Yax finish ->
(forall owner,Yo sys owner ->target_step sys after finish bs owner arr) ->Yax ready/\(forall owner,Yo sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Yb9(YZ q)sys ready))).
{ intros finish(z&Z&Eq&_)Dom Byte Links Rows.
assert(z=ready)by exact(YdbV sys z ready Code(Yn _ _ _ _ _ _ Hit Z)Scope);subst z.
split.
2:{ intros owner Ptr.
split.
2:{ intros q Clear pbase len x Seg Inside.
rewrite(f_equal fst Eq:memory ready=memory finish).
destruct(StartRows owner Ptr)as(_&Seed&BeforeTargets).
exact(eq_trans(proj2(Rows owner Ptr)Seed q Clear pbase len x Seg Inside)(BeforeTargets q Clear pbase len x Seg Inside)). }
exact(Ych sys after ready bs owner(proj1(proj2(StartRows owner Ptr)))
(Ych after finish ready bs owner(proj1(Rows owner Ptr))
(unchanged_account_snapshot finish ready bs owner(f_equal fst Eq)
(eq_trans(YbD _ _ _ _ Rdy)(eq_sym Dom))
(eq_trans(QQw.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))))). }
exact(YHr finish ready Eq(eq_trans(YbD _ _ _ _ Rdy)(eq_sym Dom))
(eq_trans(QQw.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))Links). }
destruct(YeGU after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ exact(Keep after Skip eq_refl eq_refl Live(fun owner _=>conj(Yjd after bs owner)(fun _ _ _ _ _ _ _ _=>eq_refl))). }
destruct raised;[pose proof(RaisedReturn eq_refl);congruence|].
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yge dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaO _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yug start after depth dispatch lower child _ M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yts child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
assert(Data:Yy dispatch=Yy after).
{ change(Yy(Yl dispatch)=Yy after);rewrite DispatchFrame;exact DepthData. }
pose proof(YbD _ _ _ _ Dispatch)as Dom.
pose proof(QQw.reached_byte_order _ _ _ _ Dispatch)as Byte.
destruct(evaluate_invariants _ _ _ _ Eval)as(DomEnd&_&ByteEnd&_).
enough(DispatchResult:Yax ended/\target_step sys dispatch ended bs tx arr).
{ apply(Keep finish Journal).
- change(memaddrs(Yl finish)=memaddrs after);rewrite End;exact(eq_trans DomEnd Dom).
- change(be(Yl finish)=be after);rewrite End;exact(eq_trans ByteEnd Byte).
- exact(Ycc ended finish End(proj1 DispatchResult)).
- intros owner Ptr.
pose proof(proj1(StartRows owner Ptr))as TsAfter.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in TsAfter;injection TsAfter as<-.
refine(target_step_frame sys after ended finish bs tx arr End(target_step_trans sys after dispatch ended bs tx arr _(proj2 DispatchResult))).
split;[exact(unchanged_account_snapshot after dispatch bs tx(f_equal fst Data)Dom Byte)|].
intros _ q _ b0 len x _ _;exact(f_equal(fun m=>m x)(f_equal fst Data:memory dispatch=memory after)). }
refine(history_dispatch_links input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime _(YHr after dispatch Data Dom Byte Live)).
intros ptr Read;unfold Yj in Read,TargetAtChild;rewrite(f_equal fst Data:memory dispatch=memory after),TargetAtChild in Read;injection Read as<-.
destruct(YeHD input ctxt s0 k b sys YaI dispatch pl target lower D Beacon Local Root Target
ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P AtDispatch)as(nib&Nib&NLo&Sp&_).
split;[exact(YiPA start sys target M(Yae _ _ _ D)Root Target)|].
split;[exact Sp|intros n0 N0;rewrite Nib in N0;injection N0 as<-;exact NLo].
Qed.
End QcsG.
Module QcsH.
Import Q6v Q2t Qcge QMH QfO QAM QDu Q8p Qsj Qaz QbA QMV QO2 Qdo QZ QX2 Q9y QBa Q9x QSh QDd Qa3 QAx QgV Qu6 QIk QaR.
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
Import QaA QcI Qpp Qxf QbT QbP QeE Qar QA8 QgV QT QU QrI QbF QsD Qan QIM QgT QfG Qx2 QCs Qyz Qd6 Qa6 QmA Qcz Qai Qpr QJ Qb8 Qac Qqw Qfm Qr4 QQt QPo QzL QGx QQl QuM QMP QzW QAx QBH QHg Qpf QLZ QjH QN Qaq Qas QG Qaz Qvx Qyc QzK QyD Qu4 QsT QwU QfJ QsS Qck QbN QEI Qae Qea QdX QE4 Q9z Q5l QUt QU8 Q3E Qij Qag Qaf Qaa Qaj QQ Qa9 QY Qvv Qkm QaQ Qbd Q9G QCJ QeT.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcgf QchB QchC QchE QchD Qdh QwL QjH Qyc QzK Qvx Qq7.
Import QK0 QchF.
Import Qr7 Qag QeE QA6 Q6c Qbf Qac.
Import Q99 Q3i Q2G Qaz.
Import QchM QchR QzW Qoh.
Import QchS QchV QchA.
Import QchW QchX QchY QcN Qb9 Qcj.
Import Qcha Qche Qca0 QzL QHB QWZ QfO QiG Qb7e QEd.
Import Qchh Qchi Qchg Qchf Qchj Qce0 Qbp3 QchU Qc8R Qsj QSb Q8A QchZ Qa3 QeJ Qb6 Q6D Q1x QwC.
Import Qpf Qib Qca Qqw Qvv QgF QEI QO2 Q5E QX2 Q5U Qchl QnM Qls Qmm.
Theorem YjHS(sys before b:S)p bs pl rows n bo arr tx world prev dir:code sys=Yh ->reached body sys p before ->Yl b=Yl before ->Yo sys tx ->YHA sys bs pl rows n bo arr ->YaC sys world prev ->FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->Yih sys(YcS(YhZ sys)) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)<=w2n arr+128 ->Ywy sys sys before bs tx arr ->YLI sys b.
Proof.
intros C At Frame Ptr(h&log&buf&items&ix&H&_&_&_&_&_&Rows&Group&_&_&Name&_&Floor&Ready&Away&_)Cache DirName Seed Low Key Words.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Clear:target_clear sys bs tx arr ix).
{ assert(Span:forall d m,YZ ix d m ->w2n arr+128<=w2n d/\24<=m/\w2n d+m<=w2n tx).
{ intros d m J;destruct(YIN sys tx ix d m(YaQ sys tx ix Ready)J)as(A&W&E);lia. }
split;[intros d m J;specialize(Span d m J);lia|].
split.
- intros c k d m(-> & ->)J;left;unfold Yc6;specialize(Span d m J);lia.
- split.
+exists world,prev;split;[exact Cache|].
intros c k d m I J.
destruct(Seed tx dir Ptr DirName)as(top&ps&rs&zs& (Top&_) &_&IndexReads&_).
unfold Yo in Top;rewrite Ptr in Top;injection Top as<-.
destruct(proj2(IndexReads ix Name Ready d m J)world prev Cache c k I);[now right|now left].
+intros u Snap hp old O Fresh r I c k d m Part J.
destruct(N.lt_ge_cases(w2n c)(w2n tx))as[Early|Late].
*destruct(Y6U sys u bs tx tx items Rows(fun v In=>proj1(proj1 Group v In))Snap hp old O Fresh r I c k Part Early)as(v&In&E).
exact(Away c k d m(or_intror(or_intror(ex_intro _ v(conj In E))))J).
*right;specialize(Span d m J);lia. }
intros top ac Top A N.
destruct system_account_index_name as(Closed&Check).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before),
(proj2(Yal _ _ Closed _ _ _ _ C Check At)),Name in N;injection N as Same.
assert(Word:forall i,i<=80 ->Yj b(Yx ix)i=Yj sys(Yx ix)i).
{ intros i Bound;unfold Yj.
assert(Seg:YZ ix(Yx ix)88)by(left;auto).
pose proof(proj2(Yde sys tx ix _ _ Ready Seg))as End.
rewrite(f_equal(fun z=>memory z((Yx ix+n2w i)%w))Frame:memory b((Yx ix+n2w i)%w)=memory before((Yx ix+n2w i)%w)).
apply(Words ix Clear _ _ Seg Floor).
unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia. }
assert(Eq:YBW b(Yx ix)=ix).
{ rewrite<-(YqV sys tx ix(YaQ sys tx ix Ready))at 2.
unfold YBW,YN9;now rewrite !Word by lia. }
rewrite Same,(YqV b top ac(YaQ b top ac A))in Eq;subst ac.
exists tx;auto.
Qed.
End QcsH.
Module QcsI.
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
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Import Qcgk.
Local Example directory_checks:keeps_key(strlit "bal_accounts")Yhr YaV=true/\
keeps_key YbC Yhr YaV=true/\
keeps_key(strlit "bal_accounts")Yhr body=true/\
keeps_key(Yag true)Yhr YaV=true/\
forallb(Qag.entry_ok(Yag true)Yhr)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Lemma Y7N input ctxt s0 k beacon sys lower p head dir buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV beacon ->reached YaV beacon body sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys p head ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n dir<=w2n buf/\
(forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord ix) ->w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
destruct(YczG input ctxt s0 k sys lower D Root Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&Site&Frame&_&_&_&_&_&_&tab&key&hp&_&_&_&_&Key&Init).
cbn[initialized_builder_tables YvS builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
assert(b=beacon)by exact(YfH start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yl first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yl first))YbC=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yl first))(Yag true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A&B&S&K&Closed).
rewrite(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _(YP _ _ C _ _ Root)S Path))in Name.
pose proof(YP _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yal _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yal _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)YbC=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as<-;rewrite Buf in Key;injection Key as<-.
split;[lia|intros ix Ix].
rewrite(proj2(Yal _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yag true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as<-;lia.
Qed.
End QcsI.
Module QcsJ.
Import QuI Quv Qus Qup QkO Q2G Q2t Qcgf QfO Qm0 Qcgg QDu Qcgh Q8A Qcam Qls Qmm QjH QAM Qea Qayz QaQ Qcgi Q5U Qa1 Q6D QaR Qiu QdB Qj3 QkN Qbx Qb6 Qsj Qkm Qas QcZ2 Qcgj QcbU QcbT QcbJ QcbK Qab QcTk Qdo QzW QY QAx QgV Qvm Qc8j Q29.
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
Import Qcj QNT Q6R Qcgk Q5j QaA QcI Qpp Qb2 QbP QeE Qar Qb5 QT QU Qdz Qca Qdp Qav QbF Qan QZ Qba QaF Qaj QaM Qex Qx2 QBL Qb7 QQ QbS QaK Qa6 Qcz Qcg QTm Qai Qcr Qeg Qaf QJ Qac Qqt QeT Qcgl Qcgm Q5E QMH QLL QGx QchA Qlz QCJ Qdt Qj3 QkG QkN QcN Qc0 Qcb Qb4 Qe9 Qct Qaa QN Qaq Qas QG Qa8 Qaz QaiD Qr7 QTK QfJ Qck QcH4 QbN Qae Qlg Qcu QtD Qcnm Q2Y Qcop.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import QWP QchM QK0 QSb Q3i QuM Qqw Qfm QBH Qb6.
Import QchU Qcha Qchb Qc8j QcM.
Import Qchf QchV QchY QchS Qsj QzK QchA Qls Qmm QzL Qae Qchm Qchl QTH QBT QfM QgT QnM QMJ Qtz Qcmv Qcnk Qcnl QcsB QcoT QcoU QcoV QcsC QcsG Qib Qpf QgF QO2 QEI QcsH QaX Qbw QbT Qb2 Qbz Qb5k QhQ QmA QiL Qchj QcsI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem YjHT input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
reached QG.entry_call start YaV beacon ->Ya beacon(strlit "pl")pl ->reached YaV beacon(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->YEK sys ->YbY start high ->YcG sys bs ->Yih sys(YcS(YhZ sys)) ->
(forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q) ->YQ9 sys bs arr ->Yj4A sys bs arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(YaE _ _ _ _ Hist);lia).
pose proof(YCI input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\
reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeG _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YM0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yqa input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(Yn _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YJA start sys bs arr Map(Qav.Yae _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycp _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yipd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret
D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yipf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx
D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yo sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yo in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready
D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Yb9(YZ q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y5E head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yb7 x ->Ybt x log).
{ intros x Visit.
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head Visit))))as Path.
destruct(YSf start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold Ybt;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y7N input ctxt s0 k beacon sys high driver head dir buf
D Beacon Hist Root ltac:(lia)U0 P0(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yix5 _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yx ix)) ->YaB sys h ix ->w2n dir<=w2n(Yx ix) /\Yaw(YZ ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Yt4 sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhcQ sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)YbC=Some(ValWord buf)).
{ rewrite(YVW sys before _(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yh)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Out(Yn _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgR pl bo a ->YfA region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YB p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold YfA;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=YBV sys bs tx arr owns).
pose proof(Y0m sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAE head bs tx msg fence first protected FullGroup)
(proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yb6 20 owns q ->Yb6 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Ym2 protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbO bs tx log bo arr floor)by
exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjHQ input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor
D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg)))
(fun wide IncWide LiveWide ReadWide=>YGl bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YGn bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YGm bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high D Map Driver U0 P0(YGk bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide
input ctxt s0 k head high stop D(ex_intro _ out(conj Out(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R))
(Y7q head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yak bs tx)by(unfold Yak;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(Yipb tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop
Source Room Size)as Pub.
assert(ThroughWords:Ywy sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside)
(eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YB in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached Ybm before YbB b ->Yl b=Yl before ->YiiB sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\
forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,YnV last hp0 oldDir registry regions oldX c0 l0 ->YV p0 k0 c0 l0) ->YWA sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(YizI sys before b last prior Yfb bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev
hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia)
(YP _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjHR sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0 oldDir prev oldPacket registry regions records zones oldX(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear(YjHS sys before b Yfb bs pl rows n bo arr tx v prev dSys(YP _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)ltac:(change(Yby(Yl b)msg);now rewrite Frame)
(proj2(Ygb before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns
Frame(conj(proj1(YirL sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first
reservation stop(YnV last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))PacketBefore))))as remaining.
pose proof(YirM sys x tailfin before b Yfb Yb7
bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBE(YnV last hp0 oldDir registry regions oldX))protected
HP(YP _ _(proj1 Map)_ _ Root)Seen(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Head(Yck head x PrefixX))))Frame ThroughWords
ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);intros c len Piece d k0 Part;exact(proj2(proj2(proj2(Y8C oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))c len(Cov c len Piece)))ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source(YdX sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))ltac:(refine(YhK tailfin b tx TxFields _);intros spec In;pose proof(YNg spec In)as Small;change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec));rewrite Frame;unfold Yj;refine(proj2(proj2 Published)tx 72 _ _ _);
[left;lia|unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])AtArea
ltac:(intros ix KeyI ReadyI;pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);exact(Yj2i last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf
Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))Limits Room remaining)as obligations.
exact(Yir0 sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first
hp0(YBE(YnV last hp0 oldDir registry regions oldX))registry regions(Yj2g last sys prior bs arr prev hp0 oldDir oldPacket registry regions
records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YXa z0 sys bs tx h0 previous RowsZ ReadyZ Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yi guestFn_process_unchecked_system_transaction)sys Ybm before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(YizM input ctxt s0 k sys out before mark bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first lower nib tailfin prev v
z0 h0 previous peers oldOwn oldTx
D Base Out To Seen Output Inc Cache KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)KB Nibble L ltac:(lia)ltac:(lia)ltac:(lia)BufEnd Align U P BoArr BufStart CatalogFloor ltac:(lia)ltac:(lia)Size
Entry Bands Layout Source Limits Published Iterator OldCache Move Limit OldIndex PLName Fit BufKey ltac:(rewrite Run;exact Cut)Nib Sponge ltac:(lia)Words
Top Low88 More H0(Inners tx H0)Dom0 Byte0 ZSys(Ych sys tailfin before bs tx DriverRows Pub))as(hm&Hm&Refresh).
- intros c l a(q&Iq&Wq&Rq&Tq&Seg)Inside.
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&_).
destruct(Parts c l Seg)as(HighC&_&_).
pose proof(YRy z0 sys h0 oldOwn bs oldTx arr previous peers tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq)as ClearQ.
exact(eq_trans(ThroughWords q ClearQ c l Seg HighC a Inside)(Kept q(in_or_app _ _ _(or_intror Iq))Rq c l a Seg Inside)).
- intros c l(q&Iq&Wq&Rq&Tq&Seg).
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&Index).
destruct(Parts c l Seg)as(_&BufLow&SeedC).
split;[exact BufLow|split;[exact(BuilderBound(YiP c l)SeedC)|]].
intros hh ix Ptr0 Name0 Ready0 p l0 Piece.
destruct(Index hh ix Ptr0 Name0 Ready0 p l0 c l Piece Seg)as[Z|Z];[now right|now left].
- intros b final Site Frame Eval;split.
2:{ split.
2:{ split.
- refine(YhK tailfin b tx TxFields _).
intros spec In;pose proof(YNg spec In)as Small.
change(Yj(Yl b)tx(record_offset spec)=Yj tailfin tx(record_offset spec)).
rewrite Frame;unfold Yj.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YYD sys b bs tx arr _ _ RegistryB Arr(YdX sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))). }
exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Path Site)Run Eval)).
- intros b q c len Eq Clear0 Seg.
destruct Source as(_&Db&Bb&WriteB&KeysB).
exact(Yipa x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop(fun p k=>exists r,target_clear sys bs tx arr r/\YZ r p k)c len(proj1(proj1(proj1 LiveX)))PassX Db Bb WriteB KeysB Eq Room Size(ex_intro _ q(conj Clear0 Seg))).
- exists before,mark,reservation,hm.
exact(conj Seen(conj Output(conj Inc(conj Hm Refresh)))).
Qed.
End QcsJ.
Module QcsK.
Import QTH QrC QcZw Qcal Q6Q Qqb Qkq Qvf Qr6 QaV QuS QrS Qb9 Qcam Qls Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QHB QBH QuM Q5E QeE Qqw Qnp.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qb6 Qfo Q8N QbT Qar Qb5 QT QU Qdz Qca QkD Qan Qba QaF Qaj Qbx Qa1 QQ QaK Qcg Qab Qai Qcr Qeg QJ Qfm QeT QrA Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qb4 Qe9 Qct Qaa QaR QN QhQ QG Qa8 Qaz QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid.
Import QWA FrameIterationWork.
Import QcTb Qu6 QfO Qad Qcbe Qcbb Qcbc Qcbd QdW Qas Qlz QYw QmA QdB Qcbg Qcc4 Qm4 QYl QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq Qcv QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Qae Q80 QgT.
Open Scope N_scope.
Import QnM Qmm QcTZ Qls Qca7.
Local Opaque evaluate Yh guestAst.
Import QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI.
Import Q75 QiL QiG Qms QFP QZ QaR Qac Qae QQ.
Import Qcgw Qcgx Qch6 Qch9 Qkm Qsj QnM QchA QTH Qcs4 Qcs5 Qcs6 Qcs9 QcsA.
Import QcsB Qgf QcC5 Qcgu.
Open Scope N_scope.
Theorem YjHU input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):let bytes:=w2n stop-w2n reservation in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in
let Live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start high ->YC QG.entry_call start high ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)YbC=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->YcW launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbY start high ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
(forall x,reached driver head Yb7 x ->Ybt x log) ->Yi5 head msg owns ->
(Yne(Yc0 head) ->YoC head bs msg(Yc0 head)) ->
(forall ev,YF head ev ->Ybg head ev msg) ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ym2 owns head ->Yih sys(YcS(YhZ sys)) ->
(forall key,FLOOKUP(globals sys)YbC=Some(ValWord key) ->forall w q,YaC sys w q ->YiK bs key q) ->
(forall q,target_clear sys bs tx arr q ->forall b len,YZ q b len ->owns b len) ->
(forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yax x) /\Ycl x in
WideLive head ->Ye4 dir(w2n arr+128) (w2n tx)wide head ->YJ4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YE bs)+64<=w2n log ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
Qbx.driver_prefix head x/\Yam Yap x=true/\lower<clock x/\
live_history Live head x/\YlM x dir/\
Y37 bs arr tx msg fence first dir x/\(Yb8 x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YJL x tailfin tx/\Yb1 tailfin tx) /\Live x/\
Ywy sys head x bs tx arr) /\
Ykw before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall w q,YaC before w q ->YmP bs arr tx reservation q/\YiK bs buf q) /\
(forall v prev w q,YaC sys v prev ->YaC before w q ->YpP tx prev q) /\
w2n msg+176<=w2n reservation/\
Yl9 tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\
YqS tailfin before tx reservation/\
Ys9(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\
Yby before msg/\
Ymf before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\
YlM before dir/\Yo5 before dir tx/\
(forall area,Yih sys(YcS area) ->YdK x dir area) /\
(forall area,Yih sys(YcS area) ->YdK before dir area) /\
YcG before bs.
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor
Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycp _ _ _ U0 P0)as(U&P).
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Tail(Yn _ _ _ _ _ _ At Head))as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(Yijm input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first
D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low)
(Yn _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yif7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YE bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbO bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:Ygl start driver head).
{ exists out;exact(conj Out(Yn _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,Yih sys(YcS bound) ->YdK head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yipr head dir bound tx(proj1(YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir
bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head
ltac:(intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdK head dir(YcS(YhZ sys)tx) /\(forall m,Ya after(strlit "msg")m ->Yby head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(YhZ sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(YiP3 head dir tx _ Area)as Seed.
destruct(Yif4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first
D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yo sys hp ->YbX sys hp w q ->YiK bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yo in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(YhdN sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(Yic2 head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (QdW.Yen head hp dir parts records zones b len \/Qas.YZ index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Ye4 dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yic4 head(w2n tx)owns).
pose proof(YhdL sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yic6 head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yic5 head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yb6 20 base q ->Yb6 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:Yi5 head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:Ym2 owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YzM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YO2 input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high
YqJ).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXW input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:Ygl start Qcv.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
exact(proj2(YHI input ctxt s0 k high Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(Yn _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YigX bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head high Mhead Own Room Bound Geo Setters)as Pending.
 
assert(ReadParts:forall cut,high<=cut ->Yj5 head cut Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a(cut+1) ->YfM sel a) ->
(forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu) /\
Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\
covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\
history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YD QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YC QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycp _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbY start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
YqJ).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YqJ u v/\Yax v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu).
{ intros a Here Names.
refine(YHI input ctxt s0 k cut Ybu a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->YXV Qcv.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M(Qav.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0K bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Ye4 dir(w2n arr+128) (w2n tx)owns a).
{ exact(YOA a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(Yidm bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind
_).
exact(Yipp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(Yiea bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>YigZ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev
OriginA LiveA Heads Every Epi Kind EntryE)
(creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl
Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YiqQ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut sel M Site PublishSites(Qav.Yae _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YB in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YBg Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(YigV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YBg Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ylz _ _ _ _ O)))))))x Hist On ltac:(lia)in
conj(YOA x dir(w2n arr+128) (w2n tx)sel owns Incl Read)
(ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YTH _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(YibA bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)))as Step.
destruct(Yib8 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high
D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ylz _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a lower ->YfM sel a) ->
(forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->Ywy sys head x bs tx arr) /\
YicB Live head dir(w2n tx)high(w2n arr+128)sel/\
(forall x,live_history Live head x ->Yam Yap x=true ->lower<clock x ->Ye4 dir(w2n arr+128) (w2n tx)sel x) /\
Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel
head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya8 head ht tx item originItem(YaQ _ _ _ Ri)
(YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:Yib6 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YnB _ _ _ _ pre a Same(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiVp bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(Yib7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q2o.Yij4 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(Yze pre a dir _ Frame(Y5f _ _ _ _ _(YBg Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yij5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiVq input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:Yj5 head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yax x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yej x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y0P bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
YZ5 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) /\Ywy sys head x bs tx arr/\YQY x dir tx(dimword 64) /\YlM x dir/\Y37 bs arr tx msg fence first dir x/\
(forall bound,Yih sys(YcS bound) ->YdK x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yam Yap x=true ->high+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a high ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a lower ->YfM sel a) ->
(forall last,live_history Live head last ->lower<clock last ->Y5D head(clock last-1)) ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:YfM sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yo in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YicD Live head dir tx high(w2n arr+128)sel Mhead Selected(YicC head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(Yicj Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdE Live head a high)by(exists a;exact(conj(YTH Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yips Live head dir bound(w2n tx)high(w2n arr+128)sel
Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yej x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjHP input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra
D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YGo sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yej y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(Yib2 input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live
D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yiiz bs pl rows n bo arr tx log buf msg fence first head lower Live start
Mhead Actions Heads Every)as NonLog.
pose proof(Yiit bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter
ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi)))
(fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yiir bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yiip bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YiiH bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head lower Mhead Readers)as Steps.
pose proof(YenA Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ych head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaO _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0U bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&FinalLinks).
pose proof(YiqR final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YQ _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:Yby before msg).
{ assert(Continue:Yipv head msg high).
{ refine(Yiq0 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Ylz _ _ _(high+1)Past0)).
- refine(YiqL bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns
input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun z OriginZ=>StorageExit z(Ylz _ _ _ high OriginZ))
(N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia))
(fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yipy final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
SourcePub End0 Room Size _).
refine(Yipx head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live
Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yij3 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high
Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,Yih sys(YcS area) ->YdK before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
assert(LinkBefore:YcG before bs).
{ assert(TailLinks:Yax tf).
{ exact(Ycc final0 tf End0 FinalLinks). }
pose proof SourcePub as(RtT&DomT&ByteT&WriteT&KeysT).
pose proof RtT as(ht&_&_&_&_&_&_&_&_&_&_&_&BsT&TsT&_).
refine(Yhi5 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop
RtT _ BufEnd Room Size DomT ByteT WriteT KeysT _).
- change(w2n YG)with 2701132496 in Sponge;lia.
- exact(proj2(proj2(TailLinks bs tx BsT TsT))). }
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound(conj AtBuilder LinkBefore))))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaJ(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yij0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live
D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L)
(fun addr Seed0=>YiiQ bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(YiiS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z)
(YiiV bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(YiiY bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L))))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiic bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiif bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L))
(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z)
(Yiik bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z)
(Yiin bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After
Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z)
(Yiix bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables
Heads Every(fun _ z=>z)
(Yiiy bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End QcsK.
Module QcsL.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QT Q2P QU QbF Qjn Qan QQ Qab Q6C QdB QJ QaV Q19 QcZQ Qwh QcN QcGG Qaa QN QHM QG Qae Qcu Qad Qaq.
Open Scope N_scope.
Import alignment.
Import QcZR.
Local Opaque evaluate Yh guestAst.
Theorem history_set_code_word {F}(start en:state 64 F)lower root(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64)
(protected:word 64->N->Prop) (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->w2n YG<=w2n watch ->(exists b n,protected b n/\YB b n watch) ->let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b size,base b size ->protected b size) ->
(forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->YidX root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->YidU en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(YqH x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yb6 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
exact(YidY root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start watch M Addr Root
ltac:(apply Broad;left;left;left;right;right;right;right;right;auto)
(Broad _ _(or_intror(conj eq_refl eq_refl)))Sponge Floor Arr ltac:(lia)ltac:(destruct Before as(b&l&O&C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
Qed.
End QcsL.
Module QcsM.
 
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
Import panLang.
Import QaA QgJ Qgf QgK Qar QY QT QSL Qdz QbF QdI QZ QQ QYS Qab QaV Qac QCY Q4p Qwh Q4A QcN Q38 QiL QYI Qaq Qaz QaQ Qae Qbo QaW QCI Qcu QbKu QbLa QaR QiI Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation mark:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation del:=(Yi guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->Ybt en log ->YbO bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n bo ->forall watch,((exists region size,owns region size/\YB region size watch/\w2n bo<=w2n region) \/scratchStart<=w2n watch) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->(reg t/\Yax t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgJ.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlR;lia).
assert(Above:w2n bo<=w2n watch).
{ destruct Watch as[(region&size&_& (LoW&_) &L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s/\Yax s/\Yj s tx 32=Yj en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhq1 en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycc s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym9 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yqh u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdY u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhq5 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(Yidb en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(YfuM en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjw u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhq4 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yo v hp)by(unfold Yo;now rewrite G).
refine(YMZ u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YXD en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yida u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field
Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(YfuN en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout Ts Cell Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YB;lia|lia].
Qed.
End QcsM.
Module QcsN.
 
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
Import panLang.
Import QaA Qgf Qar QT QFQ QFt QU Qdz QbF QQ Qab QdB QJ QaV QCY Q2T QcN QiL QZJ QKZ Qae Qbo QaW QCI Qcu Qaq Qac QbKu QbLa QaR QiI Qad.
Open Scope N_scope.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->Ya en(strlit "addr")key ->Yb6 20 owns key ->
(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->Ybt en log ->YbO bs tx log bo arr floor ->forall watch,((exists region size,owns region size/\YB region size watch/\w2n bo<=w2n region) \/scratchStart<=w2n watch) ->
(forall u v value,reached commit en clear_storage u ->reg u ->Yax u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
(reg v/\Yax v) /\memory v watch=memory u watch) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yax en ->(reg t/\Yax t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yax s) /\memory s watch=memory en watch).
refine(YZX en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtM s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yqh u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdY u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(YyK en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yx8 en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym9 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:Ybt u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YidZ u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YXE tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YXE;cbn[List.In];tauto)ltac:(unfold YXE;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region&size&Held&Piece&Above)|High].
*rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_&JB&BA&_);destruct Piece;lia].
*destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(YfsO en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout Lo ltac:(lia)
(proj1 Names)(proj2 Names)At Eval High)Kept).
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QcsN.
Module QcsO.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QU Qdz QbF Qjn QQ Qab QbLG QdB QJ QaV QcZR QCY Q2T QcGN QcN QiL Qaa QN Qaq Qbo QaW Qcu.
Open Scope N_scope.
Import alignment.
Import QcZS QcsL.
Local Opaque evaluate Yh guestAst.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yax s).
Lemma history_code_updates:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbO bs tx log bo arr floor ->Ybt entry log ->YVi root ->w2n msg+176<=w2n packet ->forall b l,owns b l ->w2n bo<=w2n b ->YB b l watch ->QcZS.YXV root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YidX root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yah owns hash top).
set(reg:=fun st:state 64 F=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yax x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yb6 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfsu site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtM x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yb6 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YYp hash top hash 32 Al(Ylx _ _) (N.le_refl _)Fit a W). }
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YidZ x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y5a tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y5a;cbn[List.In];tauto)ltac:(unfold Y5a;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(_&JB&BA&_);destruct Cell;lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End QcsO.
Module QcsP.
 
Import QwJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qgf Qar QT QU Qdz QbF Qjn Qan Qaj QQ QcH Qab Qai QbLG QdB QJ QaV QXE QYv QcbZ QCY Q2T QcGN QcN QiL QcGC Qic QcGF Qaa QHM QG Qae QaW QdX Qcu Qad QDD Q4G Q4B Qaz Qob.
Open Scope N_scope.
Import alignment.
Import QZ QY.
Import QcZT QcZU Qcc5 Qaq QN QcZS QcZR QcsM QcsN QcsO.
Local Opaque evaluate Yh guestAst.
Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Ybt entry log ->YVi root ->Ygl start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YB region size watch ->w2n bo<=w2n region ->YXV root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YlU root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo7 input ctxt s0 k out0 _ u D Out(Yn _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YlU root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygl start(Yi guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(Yn _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiVE _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v
D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query))
(YiVF _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(YijI _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;destruct Geo as(GA&GB&_);destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End QcsP.
Module QcsQ.
 
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar Q2P Qdz Qav QbF Qan Qaj QQ Qai QdB QJ QMv Qcba QcbZ QwJ QN QG Qaz QdX QWA Qcc6 QcZS QcZR QcZQ QcN QaR Qaq QU Qb6 QiI QT Qcu Qae Qad Qab.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import QcZS QcZR QcsL QcsO QcsP.
Local Opaque evaluate Yh guestAst.
Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Ybt en log ->YVi root ->Ygl start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yi guestFn_set_code)x ->YYl bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yax x ->Yb8 x y bs tx msg fence first/\
forall more,Y7 x bs tx msg fence first more ->forall b l watch,more b l ->w2n bo<=w2n b ->YB b l watch ->memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof Geo as(GeoA&GeoB&GeoC&GeoD&GeoE).
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);pose proof(YqH x bs tx msg fence first protected more Rx Tgt)as Tables;assert(Sub:forall b size,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size O;left;exact(Protect b size O)).
- pose proof(YHI input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P Nib Sponge Bl Arr Floor Sub KeyArr Geo Names Stable Origin Root Room
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(YdY y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch
M(Qav.Yae _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _
x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch
Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded
D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room
b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End QcsQ.
Module QcsR.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP Qlz Qxr QcUz.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yz ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yo in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(Yuc a x h dir parts records zones(eq_sym E)Dir)|].
change(Y46(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbx.driver_prefix s x ->live_history L s x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygb x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeL _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdE L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcQ(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (YnB dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjN(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeK a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(YnB dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwX L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjN(dec_clock pre)out pc)out eq_refl Next)
(YnB dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
 
Theorem history_reads_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->YicB L s dir(w2n tx)lower(w2n bo)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->Limit s ->forall x,live_history L s x ->Yam Yap x=true ->lower<clock x ->forall b len,sel b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YBg L s dir(w2n tx)lower(w2n bo)sel M Seed(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End QcsR.
Module QcsS.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ QgJ QgK Qag Qa7 QayX QCC Qaz Qbv QbDb Qfj Qlz Qxr QcUz QcsR.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n bo<=floor ->
(forall a,w2n bo<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->YHL(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->YhA start pl ->w2n pl<=w2n bo ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykn op))as[Ar|Ar].
{ destruct(YgLf input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLV start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgD1 a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YKh input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[unfold YS5;lia|lia].
Qed.
End History.
End QcsS.
Module QcsT.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ.
Import Qcbc QcVn QiM QfL Qdb Qov BBCopy Qlr Qjk Qai Qan QaF Qaj QiC.
Import QeZ QcL5 QcL6 QbNt QY QbAa QZ QbV Qzt QrY QHx Qb0 Qav QbO QbK Qau Qcw Qes QbSB Qlz Qxr QcUz QcsR QcsS.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
 
Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bo ->w2n bo<=floor ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Ym5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaM pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YMl(Yl a)ev rec l)by(rewrite Eq;exact(Yg1N pre ev rec tail l Fr Inv)).
pose proof(Yi2z pre a ev msg rec l(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YGi a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YMl a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2w start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End QcsT.
Module QcsU.
 
Import QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 QaJ FrameIterationWork Qba QaD Qa1 QaK QbO Qcr Qce QJ Qac QfO Qcbd QYw Qms Qjk Qiu QcJm QcVX QcN QiL Qaa QN Qaq Qas QG Qaz Qae Qcu Qad.
Import Qlz Qfo Qxr QcUz QcsT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Limit a ->w2n(YE bs)+64<=w2n bo ->w2n log+YJ<=w2n bo ->
(forall x,w2n bo<=w2n x ->w2n x+8<=w2n tx ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)Key End Words.
assert(Max:w2n hp<=w2n Yz).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End QcsU.
Module QcsV.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qhr QdY QU Qdz QdW QwM QhU FrameIterationWork QQ QJ QfO QcZp Qlz Qid Qpq QN Qaq Qas Qae Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:mapped a ->Yax a ->YbO bs tx log bo arr floor ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->
(forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->Ye4 dir(w2n bo) (w2n tx)sel a ->exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
YqI a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n bo<=w2n base/\w2n base+len<=w2n tx) ->forall p,YB base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yevr a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yo in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YOc _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YieL a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(destruct Bounds as(_&JB&_);assert(88<=QaD.YJ)by(vm_compute;discriminate);lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End QcsV.
Module QcsW.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qee Qar QY QU Qdz QdW Qb0 Qan QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qai Qcr Qce QJ Qac Qah QfO Qlz Qcbe Qcbf Qms Qjk Qiu QRr Qmq Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qa8 Qaz Qae Qcu Qad.
Import Qxr QcUz QcsU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16).
{ intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybj a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybj,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yvn a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfP bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End QcsW.
Module QcsX.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX QcsV QcsW.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->w2n op<>85 ->Keep a b).
Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yh ->Yj5 head lower L ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,YdE L head a(lower+1) ->YfM sel a) ->history_after_account head lower ->history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdE L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames(path_mapped _ _ _ _(conj CodeStart(Qaj.YR _ _ _ D)) (Yn _ _ _ _ _ _ Root At))
(proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85/\forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yw2(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(YiiD start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Code;exact(proj1(YGv start a pre CodeStart(Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfP bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)c len addr Own ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy9 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes
owns R c len addr(Incl c len Own)Own ltac:(lia)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QcsX.
Module QcsY.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ QfL Qdb QdW Qb0 QaJ Qba Qap QaF QoG QjB Qa1 QaK Qcr QJ Qah Qcc4 QfO Qxr Qlz Qms Qiu QeX QcN QN Qaq Qas QG Qa8 Qae Qcu Qad QcsX.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->List.In(w2n op)Yn2 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->0<Ybj a ev 16) ->
(forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yu3 a ev rec) ->Keep a b.
Lemma history_last_writers start head lower:reached QG.entry_call start driver head ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YbS start x) ->history_launch_words head lower ->history_destruct_words head lower ->history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(YiiD start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold Yfr in Writer;unfold Ym5 in NotLog;unfold Yn2.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End QcsY.
Module QcsZ.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad QeZ QoG QaJ QQ Qxr Quz QuJ Qav Qaj Qccf Qab Qa8 QcsY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Theorem history_quiet_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->history_paid_creation_words head lower ->history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Yn2 in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a lower M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QcsZ.
Module Qcsa.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgf Quz Qxo QfL Qee Qdb Qar QT Qdz QuJ QdW Qav Qb0 QaJ FrameIterationWork Qba Qap QbV QaF Qf1 QbK Qaj QoG Qa1 QQ QaK QbO Qje Qku Qai QaE Qcr Qce QJ Qac Qah QfO Qxr Qcco Qccg Qlz Qms Qjk Qiu QeX Qmq Qdt Qj3 QkG QcN QiL Qaa QN Qaq QjE QdC Qas QG Qat Qa8 Qaz Qae QnR Qcu Qau Qad.
Import Qccp QcsZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Theorem history_paid_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbY start lower ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->history_creation_words head lower ->history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a(lower+1)M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(Yijd start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfP bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End History.
End Qcsa.
Module Qcsb.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Quz Qxo QfL Qdb QT QuJ Qav QaJ FrameIterationWork Qap Qf1 Qaj QoG QQ Qje QaE Qxr Qcco Qccg QeX Qdt QjE QdC Qat Qa8 Qau.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad Qccp Qcd5 QkQ Qi8 QcOV QwO Ql9 QY Qlx Qt7 Qcx Qcd6 QcsY QcsZ Qcsa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Theorem history_creation_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbY start lower ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a(lower+1)M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_&Cr&Warm&_).
pose proof(Yijl input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(YfP bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YxR a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybp|exact Ra].
Qed.
End History.
End Qcsb.
Module Qcsc.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad QcsY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YB b len a ->memory y a=memory x a).
Theorem history_destruct_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE L head a(lower+1) ->YfM sel a) ->history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yil start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaM a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yie pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp
D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfP bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa H BufA Res(YsI pre a bs tx msg fence first ev Eq Log)
(Yyt pre a msg Eq Pack)(YA0 pre a bs tx msg fence first Eq Owned)Storage(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>or_introl(proj2(Sizes p len0 Q)))Own WordIn ltac:(lia)).
Qed.
End History.
End Qcsc.
Module Qcsd.
 
Import Qa1 Qdb Qbx Qba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qgf Qar Qhr QdY QU Qdz QbF Qcv QhU Qxq FrameIterationWork QaU QQ QaK Qab Qcr QJ Qac QcZB QcZA QcZD QcYt QcYu Qlz Qms Qqb Qid Qdt QcN QiL QN Qaq Qcu.
Import Qrf QcZE QcKC QbG QbD Qaa QcZH QcZF QcZI QMv QcZJ QOZ Qb8n QG QaF.
Import QcZK Qao SiteTracker.
Import Qaz QcZL QOw Qap QcZM.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Local Abbreviation YidI:=(QcZM.YidI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation YidJ:=(QcZM.YidJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->G ep ->forall en r z,reached YfN ep Qcv.finish_body en ->child_run YGS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcv.finish_body en ->Yl en=Yl ep ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->Yi0G en bs tx msg fence first ->YidI en lower/\
forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->YidJ en lower p.
 
Definition covered_finish_inputs(start s:state 64 F)lower sel:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a lower ->L a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->G ep ->Ye4 dir(w2n bo) (w2n tx)sel a ->
(exists pre,Qbx.driver_prefix s pre/\Yam Yap pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbS start pre/\
Yi0H pre bs tx msg fence first) /\
YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).
Theorem finish_arm_words start s lower sel:mapped start ->reached QG.entry_call start driver s ->
(forall a,reached driver s Ybu a ->Ybt a log ->YE6 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybu) ->
(forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n bo ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbO bs tx log bo arr floor ->
(forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs start s lower sel ->finish_body_words s lower sel ->forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Ye4 dir(w2n bo) (w2n tx)sel a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin(Ga&Sa)Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdE L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames&Head).
pose proof(Y5f _ _ _ _ _ Read)as Keep.
destruct(Y97 a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:YjM a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(Yiba bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(Yibg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K))
(Yicp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YB in Cell;lia. }
refine(Yicn ep b p lower(YQ _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Ygb ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|exact(Ycc ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi0I start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(Yn _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:Ybh a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(Yicr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p(path_mapped _ _ _ _ Ma ToEn) (YqU _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:Yics ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YfN).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(Yid1 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes
Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(Yid2 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YQ _ _ _ _ Epi Ma)Bounds Seed0(YfgK ep site call eq_refl(@YidD F ep ev q site args(YQ _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0C a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
Ybu YfN ep Path(Publish a At Names))as All.
refine(Yicx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
start ep en lower base len p M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))
(YQ _ _ _ _ Epi Ma)HereEn(YqU _ _ _ _ _ ToEn Empty)
(Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(pose proof Bounds as(_&JB&_);assert(88<=QaD.YJ)by(vm_compute;discriminate);lia)
(Sizes base len Pick)High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yac _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YidE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room
ltac:(unfold YB in Cell;lia) (YqU _ _ _ _ _(Yn _ _ _ _ _ _ ToEn Reach)Empty)Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(YidF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o base len p Mx(Incl base len Pick)Cell Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge
en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*exact(Creation base len p Pick LowBase High Cell
site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*exact(YidH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x y args body ls rt o p Mx ltac:(unfold YB in Cell;lia)Enter Eval End Other Reg).
Qed.
End Driver.
End Qcsd.
Module Qcse.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaA Qgf Qqz QU6 Qar QY Qhr QdY QU Qdz Qjr Qcv QhU QcZ FrameIterationWork Qba QbV QaU Qa1 QQ QaK Qab Qcr QJ Qac QcZA QcZM Qlz QcZP Qms Qqb QcKC Qjk Qiu QcQe Qie Qid QcN Qaa QN Qaq Qcu.
Import QcZQ QcZR QG Qan QbF.
Import Q7j Q5k QeN Qkk Qap QMv Q23 QaV Qb6 QaR Qad Qbo QaF QT QcZW Q6Q QcZS QcsL QcsO Qcsd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Local Abbreviation YjP:=(Q6Q.YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation YqJ:=Q6Q.YqJ.
Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=Yb8 u v bs tx msg fence first/\
forall more,Y7 u bs tx msg fence first more ->forall b l watch,more b l ->w2n bo<=w2n b ->YB b l watch ->memory v watch=memory u watch.
Lemma history_finish_from_creation start s lower sel:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbO bs tx log bo arr floor ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start s bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall b len,sel b len ->owns b len) ->
(forall a,YdE L s a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall en,reached driver s Qcv.finish_body en ->Ybt en log ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YB base len p ->YXV Qcv.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->
(forall en,reached driver s Qcv.finish_body en ->Ybt en log ->YjP en lower history_setter_heap) ->
(forall en,reached driver s Qcv.finish_body en ->Ybt en log ->YjP en lower YqJ) ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge
en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YidW en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (Yn _ _ _ _ _ _ Path Here))Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcv.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop owns p M0 Addr(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Here)))Sponge Floor Arr _ _ _ _).
- destruct Geo as(GA&GB&_);destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size[Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:YdE L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames&Head).
assert(Names:Ybt a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qcv.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first
packet stop wide p(path_mapped _ _ _ _ Ma Hit)_ Geo(YlU Ybu a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)ltac:(split;reflexivity)Room base len(Sub _ _(Incl base len Sel))Low Cell _).
+intros q size[Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+intros more Next.
exact(Words en(Yn _ _ _ _ _ _ At Hit)
(YlU Ybu a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)base len p Sel Low Top Cell more(fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp&os&fs&ws0&_&_&_&_&Tx&Fence&_).
destruct Cell;lia. }
destruct Origin as(x&Pr&On&Low&Same&Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-Same;exact Ma).
pose proof(Ycc a x(eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:Yka x en).
{ destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On ltac:(lia)ev rec tail(conj A(conj C Spill)))as Head.
destruct(Y97 a ep bs pl rows n bo arr tx log buf msg fence first _ floor
Ma Geo(proj2(proj1 Ga)) (Yh5 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(YoD x a en(YmE x a Same)
(YoD a ep en Protected(YmE ep en Entry))). }
destruct(YYN start x ep en Bank Kind Entry High)as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage x Hist On ltac:(lia)child rec _ Chain)as Head.
refine(YidT start x a ep en z child rec parent prev rest
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r
Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Path Here))
(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(Yn _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(YgM en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:Ybt a log).
{ pose proof(Yh5 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_&_&_&_&_&_&_& (_&_&_&_&
(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
destruct(Heap en(Yn _ _ _ _ _ _ At Hit)
(YlU Ybu a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells en(Yn _ _ _ _ _ _ At Hit)
(YlU Ybu a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y1w u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&Gap1&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Qcse.
Module Qcsf.
 
Import QrC QcZw Qcal Q6Q Qqb Qkq Qvf Qr6 QaV QuS QrS Qb9 Qcam Qls Q8A Qea QWP Qsj QfM Qcj QMH Q5U QcbU QcbT QcbS QcbJ QcbK Qdo Qvm Qpf QcZz QcbX Qra QcbW QcbR Qwz QaS QcbP Qww QcbO Qwv QcbN Qwg QcV0 QcbY Qb52 QzW QzL QHB QBH QuM Q5E QeE Qqw Qnp.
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
Import QaA Qb6 Q8N QbT Qar Qb5 QT QU Qdz Qca QkD Qan Qba QaF Qa1 QQ QaK Qcg Qai Qcr Qeg QJ Qfm QeT Q2I Qca9 Qrw Qms Qiu Qlc Qdt Qj3 QkG QkN QcN Qcb Qb4 Qe9 Qct QaR QN QhQ QG Qa8 Qaz QbN Qcu Q64 QwJ Q2o QsJ Qrf QbF QdX Qov QaI Qid.
Import QWA FrameIterationWork.
Import QcTb Qu6 QfO Qad Qcbe Qcbb Qcbc Qcbd QdW Qas Qlz QYw QmA QdB Qcbg Qcc4 Qm4 QYl QcZM QMv QccB Q6Q Qie Qcc6 QcZS Qaq Qcv QccC QccW QccV Qccg Qccp Qcd6 QLD Qca3 QrC QrJ QcaB QcF Qae Q80 QnM Qmm QcTZ Qls Qca7 QrT QqN Qjk Qln QkO Qcd7 Qcaj Qr4 QcI Qab Qaa Qaj QaM QrA QcYa QcQz Qav QcM QbK Qac Qzt QlX QpG Q7p Qbx QcQ7 QON Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qar Qb5 Qhr QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF Qah QtZ QuL Qov Qjk Qsu Qq0 QuV Qu8 Qj3 QkG QkN QcN Qct QaR QN QhQ QG Qaz Qcu.
Import QtS QeX Qsy Qra QrY QrS Qoq QJd Qfr QcQ7 Q7p Qzt QHx Qtf Qh8 QcQz Q5k Qiu QiD Qjo Qdb Qkk QaE QlX QoS QbO Qa8 Qnk Qat QcW Qcb Qie QcVK QtC QZe QeN QjT Qiq QJ QoR QvZ Qdt Q2I Qms Qrf QcVm QWA Q2o Qqb QwJ QdX Qlc QMv QbF QdY Qcv QcZJ QbV Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qr6 Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO Qwb Qv0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Q6Q QcsL QcsM QcsN QcsO QcsP QcsQ QcsR QcsS QcsT QcsU QcsV QcsX QcsW QcsY QcsZ Qcsa Qcsb Qcsc Qcsd Qcse.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yax x) /\Ycl x.
Let selB:=fun b len=>sel b len \/(b=bo/\len=72).
Theorem YjHV input ctxt s0 k(head:state 64 HostMemory.HostMemory)cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->YbY start cut ->reached QG.entry_call start driver head ->YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ybc start pl ->Ygl start driver head ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->YfM selB head ->
(forall p len,sel p len ->owns p len) ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->Yj5 head cut Live ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first Live x) ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->YhW bs pl rows n bo arr tx log buf msg fence first x) ->
(forall a,YdE Live head a cut ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall sel,YfM sel head ->
(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdE Live head a(cut+1) ->YfM sel a) ->QcZM.covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel ->Ye4 dir(w2n arr+128) (w2n tx)sel head ->
(forall x,live_history Live head x ->Yam Yap x=true ->cut+1<=clock x ->Ye4 dir(w2n arr+128) (w2n tx)sel x) ->forall x,live_history Live head x ->Yam Yap x=true ->cut<clock x ->forall p,YB bo 72 p ->memory x p=memory head p.
Proof.
intros D start Uc Pc Sc Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR ClearHead Incl Sizes
Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof Geo as(GA&GB&GC&GD&GE).
assert(J88:88<=QaD.YJ)by(vm_compute;discriminate).
assert(PL:w2n pl<=w2n arr+128)by lia.
assert(Bound:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(PlBo:w2n pl<=w2n bo)by lia.
assert(SpBo:w2n YG<=w2n bo)by lia.
assert(BoFloor:w2n bo<=floor)by lia.
destruct(Ycp _ _ _ Uc Pc)as(Uplus&Pplus).
assert(OwnBo:owns bo 72)by(apply Sub;left;left;right;right;right;left;left;right;left;auto).
assert(InclB:forall p len,selB p len ->owns p len)by(intros p len[H|[-> ->]];[exact(Incl p len H)|exact OwnBo]).
assert(SizesB:forall p len,selB p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)by(intros p len[H|[-> ->]];[exact(Sizes p len H)|lia]).
assert(Wide:forall x:state 64 HostMemory.HostMemory,Ye4 dir(w2n arr+128) (w2n tx)sel x ->Ye4 dir(w2n bo) (w2n tx)selB x).
{ intros x(hp&ps&rs&zs&ix&H&F&C);exists hp,ps,rs,zs,ix.
refine(conj H(conj F _));intros b len Q;destruct(C b len Q)as(A&B&E);split;[now left|split;[lia|exact E]]. }
assert(FinishB:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _.
refine(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YnB _ _ _ _ pre a Same(ReadsAt pre Hist On Tick)). }
assert(HeapWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->Q6Q.YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(Qcse.history_setter_heap bs bo tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->Q6Q.YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut
Q6Q.YqJ).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YXW input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
assert(PublishSites:forall a,reached driver head Ybu a ->Ybt a log ->YE6 a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybu).
{ intros a Here Names.
refine(YHI input ctxt s0 k cut Ybu a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub Heads InclB(fun p len S=>proj2(SizesB p len S))Every(ClearCache selB ClearHead SizesB))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Heads InclB PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))
(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcv.finish_body en ->Ybt en log ->forall b len p,selB b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->YB b len p ->YXV Qcv.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcv.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(Yn _ _ _ _ _ _ Site Here)Room
b len p(InclB b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(Yn _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut selB M(Qav.Yae _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every InclB Stored CodeWords HeapWords HighWords)as BodyWords.
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns
start head cut selB M Site PublishSites(fun p len S=>proj1(proj2(SizesB p len S)))InclB Mhead Room KeyBo SubR Geo Stored FinishB BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D InclB Site KeyBo Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc InclB Site KeyBo Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads InclB(fun p len S=>proj2(SizesB p len S))Stored(ClearCache selB ClearHead SizesB) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D M Uc Pc Site SpBo BoFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
input ctxt s0 k head cut D M Site Digit PlBo KeyBo Geo Writers)as Reads.
intros x Past On Time p Cell.
exact(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB
head cut Mhead Reads(Wide head Selected)x Past On Time bo 72(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)p Cell).
Qed.
End Head.
End Qcsf.
Module Qcsg.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP Qlz Qxr QcUz QuA Qcp3.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yo x hp ->w2n hp<=w2n Yz ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&BB&T&Fm&M&End&_).
unfold Yo in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yl a=Yl x ->Yl b=Yl y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yo(Yl x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(Yuc a x h dir parts records zones(eq_sym E)Dir)|].
change(Y46(Yl x)h dir parts records zones(w2n tx) /\
FLOOKUP(globals(Yl x))(Yag false)=Some(ValWord(Yx index)) /\
YaB(Yl x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yl y)addr=memory(Yl x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbx.driver_prefix s x ->live_history L s x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yl y0=Yl x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygb x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yl y0=Yl x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya5(Yl y0)ev rec);now rewrite E]]]]. }
destruct(YeL _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiTY driver s(dec_clock pre)y(YP _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdE L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcQ(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcQ(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (YnB dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybk(Ya0(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YSh a out Body)as(op&Fetch).
assert(Origin:YdE L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(YjN(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(YeK a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YFI a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(YnB dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YwX L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(YjN(dec_clock pre)out pc)out eq_refl Next)
(YnB dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->
(forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Limit x) ->forall x,live_history L s x ->Yam Yap x=true ->lower<clock x ->forall b len,sel b len ->w2n lo<=w2n b ->w2n b+len<=w2n bs ->forall p,YB b len p ->memory x p=memory s p.
Proof.
intros M Sites Bounds x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(Bounds a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qcsg.
Module Qcsh.
 
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import Qij QbmM QbmN QT Qag QpI QbFV QbGG Qa7 Qbj QjC QoJ QaZ Qcd QbFX QcU QQ Qab Qaf Qxk QJ QfC QbE QbC QN Qq6 Qda Qae Qam Qay Qanm QdK QbxP QbxQ QbxM QbxR QaVD QaVh QkK Qbi QbyJ QhQ Q8D QUe Qko Qaww QB0 Qav QG Qaa Qaj QbyK QbyI QaJ Qmp QaT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YjHW input ctxt s0 k s kb a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->YLV start a ->w2n kb+128<=w2n a.
Proof.
intros D start Site Key Early.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
destruct(Ya2 _ _ _ _ Reach)as[(Wrong&_)|(q&en&Edge&Tail)];[discriminate Wrong|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
pose proof(Yae guestAst _ s0 D)as Base.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(Ycjv HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(YhL7 start d Ygs M Base eq_refl At)as(Reach0&Visit&kb0&hdr&hp&First&_).
pose proof(YP _ _(proj1 M)_ _ Reach0)as C0.
pose proof(YP _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
pose proof(proj1(proj2(proj2 evm_startup_checks)))as Stay.
change(FLOOKUP(globals s)Yef=Some(ValWord kb))in Key.
rewrite(proj2(Yal _ _ Stay Yeo _ _ s Cs eq_refl From))in Key.
rewrite(proj2(Yal _ _ Stay YnP _ _ _ Cc eq_refl Suffix))in Key.
rewrite(Yar _ _ Stay(Ygs,d)CodeD eq_refl _ _ Run)in Key.
change(FLOOKUP(globals d)Yef=Some(ValWord kb))in Key.
rewrite(proj2(Yal _ _ Stay YEj _ _ _ C0(proj1(proj2(proj2(proj2 evm_startup_checks))))Visit))in Key.
exact(Early kb Key).
Qed.
End Qcsh.
Module Qcsi.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ QgJ QgK Qag Qa7 QayX QCC Qaz Qbv QbDb Qfj Qlz Qxr QcUz.
Import QuA Qcp3 Qcsh Qwo Qcsg.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 F=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n bo<=floor ->
(forall a,w2n lo<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->YHL(w2n op) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->YdN start lo ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Spot KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
pose proof(proj2(proj2(proj2 Spot)))as Digit.
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(Yn _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&TsG&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ykn op))as[Ar|Ar].
{ destruct(YgLf input ctxt s0 k a b op lo D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgLV start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[left|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgD1 a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YKh input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi.
pose proof(low_spot_up start lo x Spot Lo)as SpotX.
pose proof(YjHW input ctxt s0 k a kb x D Site Key(proj1(proj2(proj2 SpotX))))as KeyX.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs TsG BL ltac:(change(w2n Yz)with scratchStart;lia))as(KeyAway&_).
apply W;[unfold YS5;lia|lia].
Qed.
End History.
End Qcsi.
Module Qcsj.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf QU QaJ FrameIterationWork QQ QaK Qab Qcr QJ QCY QcN QiL QN Qae Qbo Qcu QoF.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu Qms QcM QfO Qu6 QdW Qm0 Qaq Qa3 QiG QkB Qdh Qep Qas QbP.
Import SourceSemantics.
Import HostMemory.
Import Qcbb QbA Qd8 Qdz QTY QbUw QbV1 QiE QG QhQ.
Import Qcbc QcVn QiM QfL Qdb Qov BBCopy Qlr Qjk Qai Qan QaF Qaj QiC.
Import QeZ QcL5 QcL6 QbNt QY QbAa QZ QbV Qzt QrY QHx Qb0 Qav QbO QbK Qau Qcw Qes QbSB Qlz Qxr QcUz.
Import QuA Qcp3 Qcsg Qcsi.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
 
Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n lo ->w2n bo<=floor ->Yj5 head lower L ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yfr))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Ym5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) &
((_&Full) &Floors&_) &_).
assert(Chain:YaM pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YMl(Yl a)ev rec l)by(rewrite Eq;exact(Yg1N pre ev rec tail l Fr Inv)).
pose proof(Yi2z pre a ev msg rec l(f_equal(@memory 64 _)Eq)
(Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YGv start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymp start pre Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 a)by(change(Y8(Yl a));now rewrite Eq).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YGi a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YMl a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi2w start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;apply W;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ymy a(w2n op)).
{ unfold Ymy.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YGv start a pre(proj1 M) (Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiVn input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qcsj.
Module Qcsk.
 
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
Import QaA QY QT Q2P QU QZ QaD QgU QQ Qab QJ Qac Qb2y Qkt Qi5 Qoy Qb00 QaI QaR QN Qaq Qas QaQ Qae Qbq QaW Qad Qaz QdX QuA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n msg+176<=w2n b/\YB b len addr.
 
Definition journal_word {F}(s:state 64 F)(bs tx log msg fence first addr:word 64):=exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\(w2n addr+8<=w2n bs/\w2n b+len<=w2n log) /\
YB b len addr.
Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YQ4 s t hp stop log ->journal_word s bs tx log msg fence first addr ->journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(YqH s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YVB s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YB in Cell;apply W;[left;lia|].
destruct L;lia.
Qed.
Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:journal_word s bs tx log msg fence first addr ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybn s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ykr s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(Yfk _ _)Apart _ _ Own)Cell).
- apply(YvN s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YB,YV in*;lia.
Qed.
Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YDE root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr
Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start)
(Layout:Yao s bs pl rows n bo arr tx log builder msg fence first)
(Before:w2n bs+80<=w2n log) (After:w2n log+YJ<=w2n tx)
(Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))
(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)))
(Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab)
(T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yecx root start s t bs pl rows n bo arr tx log builder msg fence first
tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr
Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr
Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field)
(path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End Qcsk.
Module Qcsl.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaA QgJ QbI Qbe QaB Qb6 QbHo QbEj Qd0 QT Q2P QtW QbHO QdI FirstDirectRows QIS Qsq Qvl QAS Qap QmI Qh2 QaD QaU QQ Qa6 Qfb Qaw Qvd QdT QFp QiF Qao QJ Qac QcJm QaI QaR QN Qaq QvT SiteTracker Qaz Qbv QaQ Qae Qay Qamr Qad.
Import QzJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import QdX QuA Qcsk.
Local Example journal_parameters:sget(QiF.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiF.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiF.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya4 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeXd u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeXY u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvT.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhM u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXa)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIS.YeXb)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yi guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeXf e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YAj e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yao e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n(YE bs) /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YB in Cell;destruct Order;lia. }
assert(Past:w2n a+8<=w2n(YE bs))by exact(proj1 Off).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_introl Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(YqH e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(YfgT e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QgJ.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y8S _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[lia|].
change(w2n h+8*4<dimword 64);rewrite YE2 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YFN x2 x5 bs tx msg fence first h(Yab h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->lreach(Yi guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeXn h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End Qcsl.
Module Qcsm.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbEx QT QzE QAS QZ Qap QlP QQ Qj0 Qao QJ QcJm Qjq QN SiteTracker Qae.
Import QzJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import QdX QuA Qcsk.
Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yi guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Yts ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEM ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yi guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeD in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yh)by(rewrite C1;exact C).
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeXk x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yh)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply YgU in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeXk x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yh)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeD in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXi x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yh)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YlZ in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXm x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yh)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YlZ in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YmK _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfbJ h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEM ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End Qcsm.
Module Qcsn.
 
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
Import Parameters.
Import Qei Qbe QkL Qwd QbN2 QbHn QbHq QbHp QT Qko Qd2 Qgq Qfa Qb0 Qes QGZ QAS QGc QaJ Qap QFy QbK Qaj Qwo QCC QaD QaU Qgv Qor QQ Qa6 QbO QB2 Qbk Qs5 Qab QJ Qgl Qah QcJm QcVU QTG QUV QcVV QcVW QhC QeN QaI QN Qaq SiteTracker QG QkJ Qaz Qbv Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Import QdX QuA Qcsh Qcsk Qcsl Qcsm.
Local Opaque evaluate Yh dispatcher guestAst.
Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->scratchStart<=w2n rec ->Yaz h ev rec ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->
(w2n kb+32<=w2n bs/\w2n kb+32<=w2n addr) ->YlY ev rec addr ->cellP h ev rec addr(memory h addr) ->journal_word h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros(Kgap&Kaddr)Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YB in Cell;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At Current En Body Flow.
exact(YCq _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YJy x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YJy x z ev rec Fr Gap(YfiV x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YXw z ev rec _ _ LowWord Stack(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Yaz s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yao s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->YdN start addr ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Spot Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YjHW input ctxt s0 k s kb addr D Site Key(proj1(proj2(proj2 Spot))))as KeyA.
destruct(Ylm input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcE s ev rec St)as Low.
assert(Cells:YlY ev rec addr/\YeF ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YUL;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YVP _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycm s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yaz h ev rec)by exact(Yep s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
End Qcsn.
Module Qcso.
 
Import QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 QaJ FrameIterationWork Qba QaD Qa1 QaK QbO Qcr Qce QJ Qac QfO Qcbd QYw Qms Qjk Qiu QcJm QcVX QcN QiL Qaa QN Qaq Qas QG Qaz Qae Qcu Qad.
Import Qlz Qfo Qxr QcUz.
Import QuA Qcp3 Qcsk Qcsl Qcsn Qcsj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Limit a ->w2n bs<=w2n log ->
(forall x,w2n lo<=w2n x ->w2n x+8<=w2n bs ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)End Words.
assert(Max:w2n hp<=w2n Yz).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
split;lia.
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->YdN start lo ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yej a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound ltac:(lia)).
intros x LoX _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x
D(Yn _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap(low_spot_up start lo x Spot LoX)Mode).
Qed.
End History.
End Qcso.
Module Qcsp.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qhr QdY QU Qdz QdW QwM QhU FrameIterationWork QQ QJ QfO QcZp Qlz Qid Qpq QN Qaq Qas Qae Qcu Qad.
Import QuA Qcp3 Qan.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YjHX {F}(start:state 64 F)(a:word 64):YdN start a ->88<=w2n a.
Proof.
intros(Le&_);assert(Low88:88<=w2n(YG:word 64))by(vm_compute;discriminate);lia.
Qed.
Section Finish.
Context {F:Type}(lo bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:88<=w2n lo ->mapped a ->Yax a ->YbO bs tx log bo arr floor ->YfG bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->
(forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n lo<=w2n base ->w2n base+len<=w2n bs ->YB base len p ->memory b p=memory ep p) ->
(forall base len,sel base len ->24<=len) ->Ye4 dir(w2n bo) (w2n tx)sel a ->exists hp parts records zones index,Yo a hp/\w2n hp<=w2n Yz/\
YqI a dir(w2n tx)parts records zones index/\
(forall base len,(sel base len/\w2n lo<=w2n base/\w2n base+len<=w2n bs) ->forall p,YB base len p ->memory b p=memory a p).
Proof.
intros LowPl M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yevr a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yo in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YOc _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YieL a ep bs pl rows n bo arr tx log buf msg fence first frames floor
M Links Bounds Storage Epi base len ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaD.YJ)by(vm_compute;discriminate);lia) (Sizes base len Pick)ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaD.YJ)by(vm_compute;discriminate);lia)p Cell).
Qed.
End Finish.
End Qcsp.
Module Qcsq.
 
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
Import Qee QbgQ QL9 Qfa Qb0 Qan QaJ Qap QS1 QFy Qaj QgB Qgv Quu QQ QbS Qbk Qab QBm QVS Q6i Qai QJ Qah Q98 QTG QUV Qaa QaR QN Qaq QkC Q7L QG Qad QdX QuA Qcr6.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YdR a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->w2n YG<=w2n bs ->forall owns,Y7 a bs tx msg fence first owns ->forall addr,YdN start addr ->w2n addr+8<=scratchStart ->
(exists p len,owns p len/\YB p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcE a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YUL a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YVP YA a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yy _)E)LiveCell)as I.
destruct(YfP bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(YgnD YA a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y1Y stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiB0 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Yi5V a h en ev(YRf a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFg ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBT h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfp a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywn bs tx msg fence first en target(Ylu bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGz true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3u en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeX en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YIW input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Ys7 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Ys7 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YKR en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YJy en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi5W a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(YXw z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qcsq.
Module Qcsr.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qee Qar QY QU Qdz QdW Qb0 Qan QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qai Qcr Qce QJ Qac Qah QfO Qlz Qcbe Qcbf Qms Qjk Qiu QRr Qmq Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qa8 Qaz Qae Qcu Qad.
Import Qxr QcUz.
Import QuA Qcp3 Qcsq Qcso.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->YdN start lo ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->w2n YG<=w2n bs ->Yi5 head msg owns ->
(forall ev,YF head ev ->Ybj head ev 16=0) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16).
{ intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybj a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybj,Yj in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yvn a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P(Yn _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfP bs tx msg fence first pre a ev Eq Target)Sponge owns R addr SpotA ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qcsr.
Module Qcss.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QbW4 QW6 QbHS QOZ QbHN Qar Qe0 QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai Qce QJ QeI Qac Q98 Qcbh Qaa QaR QN QkC QG QEL QxJ Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcr6.
 
Section Prefix.
Context {F:Type}(low:word 64->Prop)(origin:state 64 F)(bs tx msg fence first addr:word 64).
Definition read_watch(s:state 64 F):=memory s addr=memory origin addr/\
exists owns,Y7 s bs tx msg fence first owns/\tracked owns low addr.
Lemma watch_forward s t:YeT s t bs tx msg fence first ->memory t addr=memory s addr ->read_watch s ->read_watch t.
Proof.
intros Pass Eq(Prev&owns&R&Low&p&len&O&Cell).
destruct(Pass owns R)as(more&T&Incl);split;[exact(eq_trans Eq Prev)|].
exists more;split;[exact T|split;[exact Low|exists p,len;exact(conj(Incl p len O)Cell)]].
Qed.
Lemma watch_frame x y:Yl y=Yl x ->read_watch x ->read_watch y.
Proof.
intros E;apply watch_forward;[exact(YuG x x y bs tx msg fence first E ltac:(intros O R;exists O;auto))|].
exact(f_equal(fun z=>memory z addr)E).
Qed.
Lemma watch_operand x y:w2n addr+8<=scratchStart ->Yln x y ->read_watch x ->read_watch y.
Proof.
intros Lim Op;apply watch_forward.
- exact(YVx x x y bs tx msg fence first Op ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(proj2 Op))addr Lim).
Qed.
Lemma watch_stack stmt s t ev rec fuel r:w2n addr+8<=scratchStart ->Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Ya5 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->read_watch s ->read_watch t.
Proof.
intros Lim Static M Fr St Run Flow;apply watch_forward.
- exact(YgNp stmt s s t ev rec fuel r bs tx msg fence first Static M Fr St Run Flow ltac:(intros O R;exists O;auto)).
- exact(proj2(proj2(Ytj stmt s t ev rec fuel r Static M Fr St Run Flow))addr Lim).
Qed.
End Prefix.
Theorem history_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->w2n addr+8<=scratchStart ->read_watch(YdN start)h bs tx msg fence first addr h ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->let Rows:=read_watch(YdN start)h bs tx msg fence first addr in(ext=true ->forall en z v aa ak,reached QG.entry_call start(YA7 ext)en ->lower<=clock z ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya5 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start Shape Ct Ch Root Lim Init Bh Sponge U P Run Good Low Rows Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(watch_operand(YdN start)h bs tx msg fence first addr h t Lim Done Init)|apply(watch_frame(YdN start)h bs tx msg fence first addr l1 t F1)].
pose proof(watch_operand(YdN start)h bs tx msg fence first addr h u1 Lim Keep1 Init)as Rows1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(watch_frame(YdN start)h bs tx msg fence first addr l2 l1 F2).
pose proof(watch_operand(YdN start)h bs tx msg fence first addr u1 u2 Lim Keep2 Rows1)as Rows2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(watch_operand(YdN start)h bs tx msg fence first addr u2 l2 Lim Done Rows2)|apply(watch_frame(YdN start)h bs tx msg fence first addr l3 l2 F3)].
pose proof(watch_operand(YdN start)h bs tx msg fence first addr u2 u3 Lim Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(watch_stack(YdN start)h bs tx msg fence first addr chg u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(watch_stack(YdN start)h bs tx msg fence first addr chg u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Rows u5).
{ destruct Rows4 as(K&owns&R&Tr).
destruct(YijE u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(New&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)K). }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(watch_frame(YdN start)h bs tx msg fence first addr last l3 Ft).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Site.
assert(RowsE:Rows en)by exact(watch_frame(YdN start)h bs tx msg fence first addr u5 en eq_refl Rows5).
assert(HZ:Ya5 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site ltac:(lia)Ben Kaddr Body RowsE).
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(watch_forward(YdN start)h bs tx msg fence first addr en z _ _ RowsE).
exact(proj1(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)).
destruct RowsE as(_&owns&R&Tr).
exact(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Body ltac:(lia)Sponge _(or_introl(or_intror(conj Hi Fit)))Kaddr(proj1(proj2(proj2(proj2 Ben))))owns R addr Tr). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(watch_stack(YdN start)h bs tx msg fence first addr T u6 last ev rec 3 r Lim Ct(path_mapped _ _ _ _ Ms Next)Fr(Yh7 z u6 ev rec eq_refl(proj1 HZ))Tail Lf(watch_frame(YdN start)h bs tx msg fence first addr z u6 eq_refl(proj2 HZ))).
Qed.
End Qcss.
Module Qcst.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgJ Qbe QaB QEG QT Q2P QU Qbc QbHO QdI Qbg QMS Qr1 QQ QcH Qaw QSw Qab QbB Qah Q5O QiI Q0O QaI QaR QN Qaq Qaz QaQ Qam QaW Qad.
Open Scope N_scope.
Import extra.
Import QdX QuA.
Local Opaque evaluate Yh guestAst.
Theorem history_code_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\
forall ptr len a,owns ptr len ->w2n a+8<=w2n bs ->YB ptr len a ->memory t a=memory s a.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YSB s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSB s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgT entry z bs tx msg fence first O(Yhg en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf5g u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(Yhg z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(YdY t bs tx msg fence first O owns(fun b len I=>or_introl I)
(YSB mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
left;lia.
Qed.
End Qcst.
Module Qcsu.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QwN Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Q98 Qaa QaI QN QG Qaz Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcst Qcr6 Qcss.
Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n addr+8<=w2n bs ->read_watch(YdN start)origin bs tx msg fence first addr ex ->read_watch(YdN start)origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:Yd6 ex bs tx target)by(left;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQD(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame(YdN start)origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target(or_introl(or_intror(conj Hi Fit)))Kaddr(conj RMen(conj(Yi9 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame(YdN start)origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya4 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame(YdN start)origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame(YdN start)origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame(YdN start)origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qcsu.
Module Qcsv.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QZI Q8z QbVl Qo3 Qpi Qe0 QY QT Qnj Qh7 QbHZ QZ QbK Qye QaU Qgv Qbn Qqv QQ QbO QeF Qi2 Qxn Qab Qao QJ Qbu Qah Qcbi QTG QN QkC Qdv QG Qd3 Qae Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcss.
Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n addr+8<=scratchStart ->read_watch(YdN start)o bs tx msg fence first addr x ->read_watch(YdN start)o bs tx msg fence first addr t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward(YdN start)o bs tx msg fence first addr x t _(Low addr Lim)W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Ytw x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma history_buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yh ->history_copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(YfhD x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiV x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmO in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YXw z ev rec addr _ Lim(proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.
Lemma history_copy_end(x z:state 64 F)r:mapped x ->history_copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YUg h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yem s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytp y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysz copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y1Y copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1(YUL y ev rec addr Fr Gap(proj1(proj1 I))Lim))K R Lf).
Qed.
End Window.
End Qcsv.
Module Qcsw.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI QbZv QbHN Qpi Qar Qe0 QY QU Qav QcA QbK Qaj QnW QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qcbi Qcbh Qbm Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcss.
Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n addr+8<=scratchStart ->read_watch(YdN start)h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch(YdN start)h bs tx msg fence first addr t \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch(YdN start)h bs tx msg fence first addr u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgWH h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(watch_operand(YdN start)h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand(YdN start)h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame(YdN start)h bs tx msg fence first addr l3 t F3(watch_stack(YdN start)h bs tx msg fence first addr Yfe u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack(YdN start)h bs tx msg fence first addr Yfe u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first Yfe 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysz Yfe u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
destruct W4 as(Prev&owns&R&Tr).
destruct(YijE u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(Post&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qcsw.
Module Qcsx.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QZI QbHY QbSJ QbSO QbSP Q8z QbY9 Qar QY QT QU Qkd Qnm Qh7 QUU Qan QZ QbK Qaj QaU Qgv Qqv QjX Q7x QQ QbS Qa6 QbO Qab Qai Qao QJ Qah Qcbi Qcbl Qcbm Qcbk QTG Qbm Qaa QN QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcss Qcsu Qcsv Qcsw.
Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd9 h ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n addr+8<=w2n bs ->w2n addr+8<=scratchStart ->read_watch(YdN start)h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(history_copy_charge input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(YXw t ev rec addr _ Lim(proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
destruct(Y5c start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygc h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgT6 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3Q input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzX fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame(YdN start)h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(YXw z ev rec addr _ Lim(proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y66 h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(Y8E h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r(path_mapped _ _ _ _ Mh Next)
(conj(Yjq z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(Yjq fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yy _) (eq_trans F Ft))Field)).
Qed.
End Qcsx.
Module Qcsy.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjt Qb6 QbSI Qfa Qes Qan QaJ Qaj Qqv QdE QQ QbS QbO Qbk Qfq Qab Qai QJ Qcbi QTG QUV QeN Qaa QN QGf QG QUU Qcbk Qaz Qa6 QZ Qad.
Import BBCopy QaF Qac QbK Qcbn.
Import QdX QuA Qcss Qcsu Qcsx.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh dispatcher.
Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd9 s) ->Yad s ev ->reached QG.entry_call start YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yak bs tx ->forall addr,w2n addr+8<=w2n bs ->w2n addr+8<=scratchStart ->read_watch(YdN start)s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcE s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(YUL s ev rec addr Fr Gap St Lim)as(_&Hand&_).
assert(Byte:List.In op YA5)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(YVP YA s s t ev rec op addr Byte(reached_root _ _)Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(Qaa.Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch(YdN start)h bs tx msg fence first addr h).
{ destruct Watch as(_&owns&Rw&Tr).
split;[reflexivity|exists owns;exact(conj(Ya4 s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
*exact(YfgD input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfgC input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfgi input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(YXw y ev rec addr _ Lim(proj1(proj1 I))_).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr)Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ YCF Yj7 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_balance_shape(proj1 account_tails_checked)YyG Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ Qjt.hash_tail Yj7 false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodehash_shape(proj2 account_tails_checked)YyG Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail YBz true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_&Ien&_& (RM&Cache&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End Qcsy.
Module Qcsz.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMV QbEl QRL Qci QzE Qan QaJ QZ Qh2 Qai Q2M Qaf Qao QJ QaV Qb8 QcJo QcJq Qaa QN Qaq Qas SiteTracker QG QbHa Qae Qad QcF.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import list.
Import QY QbEj QbI2 Qmd QT Qax QcG Qfl QfE Q2M Qao QJ QN Qae Qad.
Import SourceSemantics Parameters.
Import QbTA QbEl QZ4 QcI QcJo Qa6 Qbv Qaz SiteTracker Qd6.
Import QcJm QaR QaA QGo Qjp QbSX QbNJ Qbd QY QT QU QaJ QZ Qaj QQ Qs4 Q5I Qab Qai QJ Qb8 QcJn QcJr Qaa QaI QN Qaq Qas QG Qae Qbq Q9Q Qbgf.
Import extra.
Import Qcn.
Import QbEh Qsq SiteTracker Qao QdT Qfb QaU Qaz Qbv Qa6 QiF QJ QT QQ QaI QaQ QN QaD.
Import Qbb QbEi Qvl Qay Qamr QaC.
Import QbEj Qab Qav4 QLr QdI Qad QzI Qh2 QvT QCy FirstDirectRows Qap Qb5.
Import Qah QbEk QbBg QdN QhC Qbe Qbn Qaa Qa2 Qg2 QcJn QbEl QbHc QY QBQ Qac Qbh QFs QaA QhD QbgV Qb6 Qaq QcJm QaR QZ Qar QdX QcJr QcJs QcJt QcJo Qcbt.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import ListNotations.
Local Opaque evaluate.
Local Opaque evaluate Yh guestAst.
Local Example world_unique:List.filter world_mark(subs Yfz)=[Ycq].
Proof. vm_compute;reflexivity. Qed.
Definition low_base {F}(start:state 64 F)(base watch:word 64):=Ybc start watch/\w2n YG<=w2n watch/\88<=w2n base.
Definition watched_cache {F}(start s:state 64 F)base len watch:=YB base len watch/\24<=len/\
exists ws item hp,Yba start ws/\
Yo s hp/\w2n hp<=w2n Yz/\YbX s hp ws item/\
low_base start base watch/\w2n base+len<=w2n hp/\Yaw(Y86 base len)item.
Theorem dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->QJ.entry_call x(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->memory z watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache En Run.
pose proof(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Sys Here))as C.
assert(Fn:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached Ycq x YxW(set_locals ls(dec_clock x))).
{
eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact En]. }
destruct Cache as(Cell&Size&ws&item&hp&Work&H&Hi&Ready&Lo&Top&Apart).
pose proof Work as(Floor&_&_&nib&K&Nk).
pose proof(YhyY input ctxt s0 k sys _ _ D Sys Here)as Key.
assert(Time:lower<=clock(snd(evaluate(Ycq,x))))by exact(N.le_trans _ _ _ Cut(YaO _ _ _ _ Here)).
pose proof(w2n_lt hp)as Bound.
pose proof Cell as[A B].
destruct Lo as(LowNib&Spg&Wide).
pose proof(LowNib nib K)as Gap.
refine(Yhyc input ctxt s0 k sys x(set_locals ls(dec_clock x))z v nib hp watch lower(Y86 base len)D Sys Here U P H Hi(eq_trans Key K)ltac:(lia)ltac:(lia)_ _ Enter Run Time).
- exists base,len;change(w2n YG)with 2701132496 in Floor.
split;[split;reflexivity|];split;[exact Cell|];split;[exact Wide|exact(conj Size Top)].
- exact(Yhyd input ctxt s0 k sys x hp ws item lower _ D Sys Here U P H Hi Work Ready Apart Time).
Qed.
Theorem dispatch_cache_suffix input ctxt s0 k lower sys x base len watch t val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Ycq x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->watched_cache start x base len watch ->evaluate(Ycq,x)=(Some(panSem.Return val),t) ->memory t watch=memory x watch.
Proof.
intros D start Sys Here U P Cut Cache Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")
[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))),x)=(Some(panSem.Return val),t))in Run.
destruct(YwB _ x x t _ _ _ _ _ val(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&_&End& ->).
change(memory last watch=memory x watch).
rewrite(proj2(ret_var _ _ _ _ End)).
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut Cache En Body).
Qed.
Theorem dispatch_world_word input ctxt s0 k lower sys s base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->
(forall x,lreach Yfz s Ycq x ->watched_cache start x base len watch) ->YhyU s watch.
Proof.
intros D start Sys At U P Cut Cache p x args b ls rt z v L Call En Run.
assert(Site:p=Ycq).
{ assert(In:List.In p(List.filter world_mark(subs Yfz))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ L)|].
unfold world_mark;destruct p;cbn[YN YZH]in Call|-*;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
rewrite world_unique in In;destruct In as[<-|[]];reflexivity. }
subst p.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Here.
destruct Call as(_&Eq);subst args.
exact(dispatch_cache_word input ctxt s0 k lower sys x base len watch b ls rt z v D Sys Here U P Cut(Cache x L)En Run).
Qed.
Theorem current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->low_base start base watch ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->YhyU c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Cell SizeB Fit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&Key&_&hp&o&f&w&R&_).
refine(dispatch_world_word input ctxt s0 k lower sys c base len watch D Sys At U P Cut _).
intros y Inside.
destruct(Yfan c y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")]M Key(Yfap c ws item kb bs pl rows n bo arr tx log builder msg fence first Cache)Sk Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Ready).
destruct R as(H&_&Lim&_&_&_&Size&First&_).
destruct(Yhyi c y hp(proj1 M)H Lim(Yac _ _ _ _ Inside))as(top&Ptr&Grow&Max).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
specialize(Fit hp H).
split;[exact Cell|split;[exact SizeB|]].
exists ws,item,top;refine(conj Work(conj Ptr(conj Max(conj Ready(conj Low(conj _ Sep))))));lia.
Qed.
Theorem original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->low_base start base watch ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YhyL c bs tx msg fence first watch ->YB base len watch ->24<=len ->(forall hp,Yo c hp ->w2n base+len<=w2n hp) ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Own Cell Width Fit Key Addr Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(YZ2 _ c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as Cm.
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cm(YhU c mark bs addr Entry Key)Mk K Write)as Ck.
destruct Cm as(_&_&_&hm&o&f&w&R&_).
assert(OwnM:YhyL mark bs tx msg fence first watch).
{ destruct Own as(X&b&n0&RT&Block&Region&Part).
exists X,b,n0;exact(conj(Ya4 c mark _ _ _ _ _ Entry X RT)(conj Block(conj Region Part))). }
pose proof(YhyQ mark marked value Mk(Yhyl mark bs tx msg fence first watch OwnM)Write)as Keep.
pose proof R as(Ptr&_&Max&_).
assert(Hc:Yo c hm).
{ unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c)in Ptr;exact Ptr. }
specialize(Fit hm Hc).
destruct(Yhw(Yi guestFn_record_pre_state_read)mark marked(w2n hm)value(proj1 Mk)eq_refl eq_refl eq_refl(ex_intro _ hm(conj Ptr(conj(N.le_refl _)Max)))Write)as(mid&Hp&Span).
destruct(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as((hp&H&_&Lim&_&WC) &_&_&top&_&_&_& (H1&_&_&_&_&_&Size&End&_) &_).
unfold Yo in H,H1;rewrite H in H1;injection H1 as<-.
assert(EqTop:hp=mid).
{ unfold Yo in H;rewrite(f_equal(@globals 64 _)Next:globals before=globals marked)in H.
rewrite H in Hp;now injection Hp. }
assert(Cb:watched_cache start before base len watch).
{ subst mid;split;[exact Cell|split;[exact Width|]]. exists ws,item,hp;refine(conj Work(conj H(conj Lim(conj WC(conj Low(conj _ Sep))))));lia. }
pose proof(dispatch_cache_suffix input ctxt s0 k lower sys before base len watch done_ v D Sys(Yn _ _ _ _ _ _ At AtWitness)U P Cut Cb Read)as Last.
rewrite(f_equal memory Exit:memory t=memory done_),Last,
(f_equal memory Next:memory before=memory marked),Keep,(f_equal memory Entry:memory mark=memory c);reflexivity.
Qed.
Theorem original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_get_storage_original)c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->low_base start base watch ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 c bs tx msg fence first X ->X base len ->YB base len watch ->Ygz c bs addr ->Ya c(strlit "addr")addr ->evaluate(Yi guestFn_get_storage_original,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
pose proof RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(original_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb base len watch D Sys At U P Cut Work Low Sep Cache _ Cell Size _ Key Addr Run).
- set(Y:=YS bs pl rows n bo arr tx log builder fence first).
assert(B:Y7 c bs tx msg fence first Y)by(exists hp,o,f,w;exact R).
exists(fun p n=>Y p n \/X p n),base,len.
split;[exact(Yij c bs tx msg fence first Y X B RT)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
Theorem storage_read_word {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first watch ret:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n watch+8<=w2n(YE bs) ->
(forall x,Yao x bs pl rows n bo arr tx log builder msg fence first ->globals x=globals s ->memaddrs x=memaddrs s ->be x=be s ->YdH s x(w2n(YE bs))52 ->YhyL x bs tx msg fence first watch) ->YhyU s watch ->evaluate(Yfz,s)=(Some(panSem.Return ret),t) ->memory t watch=memory s watch.
Proof.
intros M R Sk Order Above Arm World Run.
pose proof R as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt hp);lia).
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB _ s s t _ _ _ _ _ ret(lr0 _ _)Run)as(b&ls&rt&v&z&last&En&Body&L&Post& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En YDa)as ->.
pose proof(YhM s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHe(set_locals ls(dec_clock s))z bs pl rows n bo arr tx log builder msg fence first v(proj1 M)Sk Order Rc Body)as Rz.
destruct(Yjw(set_locals ls(dec_clock s))z _ v(proj1 M)Sk Fit Body)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in*.
pose proof(YhM z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Body M).
destruct(seq_call_ret _ _ _ _ _ _ Post)as(mid&Mark&End).
destruct(YhyP x mid bs tx msg fence first watch Mx(Arm x Rx G D B Words)Mark)as(State&Keep).
refine(eq_trans(storage_suffix_word s mid last watch ret M State World(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))End)(eq_trans Keep _)).
exact(Words watch(or_introl Above)).
Qed.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yba start ws ->low_base start base watch ->Yaw(Y86 base len)item ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n watch+8<=w2n bs ->YB base len watch ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yao c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order
ltac:(destruct Order;lia)_ _ Run).
- intros x Rx G Dm B W.
pose proof(YJp c x(n2w 88)bs pl rows n bo arr tx log builder msg fence first RM(N.le_refl 88)Floor Order G Dm B(fun p _ _ H=>W p H)X RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yij x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb
base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End Qcsz.
Module Qct0.
 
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
Import list.
Import QaA QgJ QbgV Qb6 QbHl QbHr QbHm QbHn QbN7 QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qap QbNM Qh2 QaU Qor QFY QjX QrR QcJz QdE QQ Qa6 QgH Qbb Qfb Qaw Q2A Qxn Qab QaC QdT Qao QJ Qac QcKR Qby QiI QaI Qm3 QaR QN Qaq Qas SiteTracker QEL Qaz Qbv QFs QaQ Qae Qay Qad.
Import QzJ QdX QuA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Definition history_buffer_reservations {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\
forall b len a,X b len ->sel b len ->low a ->YB b len a ->memory y a=memory x a.
Lemma history_buffer_reservations_frame {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first sel:Yl y=Yl x ->history_buffer_reservations low x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya4 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.
Lemma history_buffer_reservations_trans {F}(low:word 64->Prop)(x y z:state 64 F)bs tx msg fence first sel:history_buffer_reservations low x y bs tx msg fence first sel ->history_buffer_reservations low y z bs tx msg fence first sel ->history_buffer_reservations low x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.
Lemma history_buffer_reservations_low {F}(low:word 64->Prop)(x y:state 64 F)bs tx msg fence first sel:Yb8 x y bs tx msg fence first ->
(forall a,low a ->w2n a+8<=w2n Yz ->memory y a=memory x a) ->history_buffer_reservations low x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;[exact L|lia].
Qed.
 
Lemma history_warm_storage {F}(low:word 64->Prop)(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
(forall a,low a ->w2n a+8<=w2n bs) ->216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->history_buffer_reservations low c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Below Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:YfyP b hp(YE bs)).
{ right;refine(YeeK hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Yb8 c e bs tx msg fence first).
{ refine(YJp c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans low c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;left;pose proof(Below ptr LoP);destruct Order;lia. }
refine(history_buffer_reservations_trans low e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame low u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyQ e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(YdY u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
Theorem history_load_writer {F}(low:word 64->Prop)sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>history_buffer_reservations low s t bs tx msg fence first sel in(forall a,low a ->w2n kb+128<=w2n a/\ w2n a+8<=w2n bs) ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YhzR f=true ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec x ->Pass h x ->
(f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass Span M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yao x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low low x z _ _ _ _ _ _(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct(Span p High);destruct W as[Key|Block];[apply Key;right|apply Block;left];lia. }
unfold YhzR in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Ywr guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans low x c z bs tx msg fence first _(history_buffer_reservations_frame low x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage low c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v(fun a La=>proj2(Span a La))ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order(YhM x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(low:word 64->Prop)(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->low addr ->YB b len addr ->memory z addr=memory x addr.
Theorem history_load_body {F}(low:word 64->Prop)sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>history_buffer_reservations low s t bs tx msg fence first sel in(forall a,low a ->w2n kb+128<=w2n a/\ w2n a+8<=w2n bs) ->mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yak bs tx ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->history_load_words low x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yi guestFn_op_sload,h)=(o,t) ->Yaf o ->qbb h ev rec t/\history_load_words low h t bs tx msg fence first sel.
Proof.
intros Pass Span M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
 
set(Done:=history_load_words low h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(YhzW I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame low h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low low x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yi0 x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVV _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(Ytw x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YCh h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yi18 h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YB in Cell;lia. }
left;refine(history_buffer_reservations_trans low h x z _ _ _ _ _ _ Prior(history_load_writer low sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
Span M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qct0.
Module Qct1.
 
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
Import Qjp Qar QT Quw Qvl Qap Qh2 QaD QdE QQ Qa6 Qab Qao QJ QcJh QhD QvA QcWd QN SiteTracker Qaz Qbv.
Import Q7i QcWZ Qcbp Qaq Qas QaI QdX QuA Qct0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_warm_site(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:let builder:=BuilderKeyBuffer buf in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall base len watch,X base len ->w2n watch+8<=w2n bs ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(YhyC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YBA x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as Init.
destruct Init as(RT&_&_&_&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(history_warm_storage(fun a=>w2n a+8<=w2n bs)e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v(fun a H=>H)ltac:(lia)Mx Fr Name(All site x Lex) (Yiv x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I High Cell).
Qed.
End Qct1.
Module Qct2.
 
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
Import QaA QKS Qb6 QZl QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 QWq Qab Qai QJ QiI QnS Qaa QNq QaI QaR QNe QN Qaq QG QxJ QdX QuA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\YeW s bs key) \/
(Ye6 s tx 8 20 key/\Ye6 s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\frozen X(YdN start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O(YdN start)s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
pose proof(Yizx input ctxt initial k en last lower)as Kept.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Kept hp v D Where U P ltac:(lia)H ltac:(lia)Read a(proj1 T)(tracked_below en(YdN start)bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(Result:Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O(YdN start)s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(YdN start) (Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88). }
destruct Result as(_&Own&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros a(Lo&b&len&R&C).
apply Keep;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qct2.
Module Qct3.
 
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
Import Qhe QbZd Qb6 Qc7x QY QU Qr8 QaD QQ Qb9 QcJj QaR Qaq Qas Qawr QaQ Qbq QaW Qad QdX QuA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeKt,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yaw X q) ->forall base len watch,X base len ->w2n base+len<=w2n log ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(YhyF s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhaU en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya4 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update
base len watch Own _ Cell).
2:{ left;exact High. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVs en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya4 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya4 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End Qct3.
Module Qct4.
 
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
Import QcI Qhe QhH Qc7v QbTk Qxl QKS Q2F Qb6 Qbbl QDN QbTJ Qar QT QU FirstDirectRows Qan Qr8 Qn9 QaJ Qaj QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qb8 QeI Qah QSr QcWm Qid QeN QnS Qaa QaI QaR QN Qaq Qas QG QaQ Qcu Qad.
Import QY QbUa Qcbv Qcbw QxJ QdX QuA Qct2 Qct3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall base len watch,X base len ->(YdN start watch/\ w2n base+len<=w2n log) ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhM s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\YeW account bs target \/Ye6 account tx 8 20 target/\Ye6 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)
(YdO s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya4 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Ylf account bs tx msg fence first target Ca(YdO s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgaZ input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yca after en bs tx msg fence first target(Ya4 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJl input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya4 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[exact(proj1 High)|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s),
<-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X
Me(YDf en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya4 after en _ _ _ _ _ Frame X RaX)Away base len watch Own(proj2 High)Cell).
Qed.
End Qct4.
Module Qct5.
 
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
Import Qjh QbYb Qhe QbZ8 Qb6 QbZN QiA Qar QY QT Qan QaJ Qap Qm5 QgB QQ Qs4 Qn5 Qai Qao QJ Qb8 QeI QcKj QcKY QhD QvA QcWw Qaa QaI QN SiteTracker QG Qad.
Import Q7i QcWZ Qcbx QaD Qaq Qas QdX QuA Qct4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->reached YA sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall base len watch,X base len ->(YdN start watch/\ w2n base+len<=w2n log) ->YB base len watch ->memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time Bundle.
destruct(YSr h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YBA x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdO x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1R x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya4 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Ycb s bs tx msg fence first target)in Query.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbZ s bs tx) \/
(account_key_phase true s tx target/\YeW s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgB.Yd6 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Yf5 s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys
D Sys(Yn _ _ _ _ _ _ Path Visit)U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size(or_introl R)).
Qed.
End Qct5.
Module Qct6.
 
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
Import Q2F Q9Q Qb6 QbEl Qty QEP Qar QT QU Qr8 QaJ QaD Qa6 Qai QJ Qb8 Q7i Qfm QcWK Qpf QcWJ QhD QvA QN Qaq Qas QG Qaz Qbv Qae QcWo Qcbt QcJt QcJr QeN Qjp QdX QuA Qcsz Qcsh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->reached YA sys body c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->Ygz c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yi guestFn_get_storage_original \/
(body=Yfz/\w2n(YE bs)+64<=w2n log/\Yf9 c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->Yjc c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjc t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yrj c t/\
forall base len watch,X base len ->(YdN start watch/\ w2n watch+8<=w2n bs) ->YB base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiXa body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Yla c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:low_base start base watch).
{ destruct High as((Spg&Nib&_) &_);split;[exact Nib|split;[exact Spg|]].
destruct RT as(xh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&XB);exact(proj1(XB base len Own)). }
assert(Sep:Yaw(Y86 base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own(proj2 High)Cell Run).
Qed.
End Qct6.
Module Qct7.
 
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
Import QbgV QbN4 Qxl Qbgh QbTq QbTt QbUE QbTu QbN0 QEP Qar QT Qcc Qap QaD QaU QAK QQ Qa6 Qao QJ QhD QvA QN SiteTracker Qaz Qbv Qad.
Import Q7i QcWZ QdX QuA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:let I:=fun x=>Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in
w2n watch+8<=scratchStart ->(w2n kb+128<=w2n watch/\ w2n watch+8<=w2n bs) ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yak bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgKT h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op(Pre&Same).
split;[exact(YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre&Motion).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yla x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(Yur ev watch Fr Bad);change(w2n watch+8<=w2n Yz)in Below;lia.
- apply Early;right;lia.
- apply Block;left;destruct Order;lia. }
destruct Eff as[S|W].
+refine(YBA x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)).
*intros a EndA;apply S;intro Bad;pose proof(Yur ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(Ygni x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YJp x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhe x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7n x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After G D B Early Rows).
++exact(YDw x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End Qct7.
Module Qct8.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qh8 QkL QGo QIx QfM Qxl Q9Q Qee Qb6 Qfo QbUa QDN QbEl Qty QiA Qar QY QT Qko QLY Qfa Qes Qan Qn9 QaJ Qap QaF QbK Qaj Qwo QCC QaD Qgv QrR QdE QQ QbS Qab Qku Qai Qao QJ QeI Qac Qah QcKm Qfm QcWh QRr QcKi QcKj QcKY Qid QyH QhD QcWb QvA QcWo QcWp QcWv QcVP QcWe QcWx QcL0 QeN Qaa QaI QaR QN SiteTracker QG Qaz Qbv Qqu QaQ Qcu.
Import Q7i QcWy Qcbs Qcbu Qcby Qcbz Qcc0 Qcc1 Qm4 Qaq QdX QuA Qcsz Qcsh Qct1 Qct5 Qct6 Qct7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem history_store_dispatch_region input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n YG<=w2n bs ->Yao t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->(YdN start watch/\ w2n watch+8<=w2n bs/\ w2n base+len<=w2n log) ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzn input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YijF s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
destruct High as(Spot&Under&Room).
assert(Below:w2n watch+8<=scratchStart)by lia.
assert(Above:w2n kb+128<=w2n watch/\ w2n watch+8<=w2n bs)by(split;[exact(YjHW input ctxt s0 k s kb watch D Site Key(proj1(proj2(proj2 Spot))))|exact Under]).
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
refine(YijH s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below
Fetch Ms Fr Gap(YcE s ev rec St)Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylm input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YBN s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiUu s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yg6 s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yao y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiXh h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiXi y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ Regions).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcE s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Yac _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Prior)En RunY EndY.
set(BundleY:=Yjc y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY/\ (forall origin,Yrj origin x ->Yrj origin y) ->memory y watch=memory x watch ->BundleY/\memory y watch=memory h watch).
{ intros(R&_)Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY/\Yrj x y/\
(forall ptr width a,sel ptr width ->(YdN start a/\ w2n a+8<=w2n bs) ->YB ptr width a ->memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own(conj Spot Under)CellW)Prior)). }
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiXM h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own Under CellW).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi28 h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read(Yi guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yvn s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2l s bs pl rows n bo arr tx log builder msg fence first Gd/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:Yf9 h tx).
{ apply(proj2(Ygw s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6s h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcN s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YDf s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YA6 h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdO s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya4 h h bs tx msg fence first eq_refl)|].
destruct(YfP bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Yl3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcE s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:Yom s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2n input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YA6 x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi2H h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
refine(Still(YiXm input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre)_).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own(conj Spot Room)CellW). }
destruct(YiXP input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhU s h bs addr E Read)Ch(Yoi s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read Yfz input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YBA x c bs pl rows n bo arr tx log buf msg fence first ws kb sel
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|reflexivity].
refine(YBA s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem history_store_dispatch input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->YcB bs tx msg fence first s ev ->lower<=clock t ->Yw2 lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n YG<=w2n bs ->Yao t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->(YdN start watch/\ w2n watch+8<=w2n bs/\ w2n base+len<=w2n log) ->YB base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D
Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qct8.
Module Qct9.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbgV QZ4 QGo Qjp Qb6 QbHl QbHm QbTA QbEl QT Qko QLY Qb0 FirstDirectRows QaJ Qap Qaj Qwo QCC Qh2 QjX QdE QQ Qab Qai Q2M Qao QJ Qac Qah Qfm Qm4 Qcbp QcJo QcJr Qaa QN Qaq SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import QdX QuA Qcsz Qcsh Qct0.
Import ListNotations.
Local Opaque evaluate.
Definition history_load_reads(low:word 64->Prop)(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=let Pass:=fun x y=>history_buffer_reservations low x y bs tx msg fence first sel in
forall g,reached YA s(Yi guestFn_op_sload)g ->Yl g=Yl s ->forall x z site args body ls rt v,lreach(Yi guestFn_op_sload)g site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words low x z bs tx msg fence first sel.
Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,sys))) ->Yaz sys ev rec ->YH ev ->Ydc sys bs pl rows n bo arr tx log builder msg fence first ev a b ->Ykw sys bs pl rows n bo arr tx log builder msg fence first ->YfM sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_reads(fun a=>YdN start a/\ w2n a+8<=w2n bs)sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(h0&old&fresh&warm&Ptr&_&Bound&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yol sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ylm input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(YBN sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yc2 _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yi guestFn_op_sload)h Yfz(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
destruct(Ymz input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&item&Low&Work&_&_&_&Prefix&_).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:YbG(Yl h)ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(YcK sys(Yl sys)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(Yfaq(Yl h)h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbHl.YfiT h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo&KeyHi).
refine(storage_read_word(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v
Mx Rx' Skx Order ltac:(destruct High;lia)_ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(Ya4 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)as RT.
pose proof(YJp(set_locals ls(dec_clock x))u(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx'
(N.le_refl 88)ltac:(change(216<=w2n bs);lia)Order Gu Du Bu(fun p _ _ H=>Wu p H)X RT)as RTu.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yij u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(Yn _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(Yn _ _ _ _ _ _ Enter(Yac _ _ _ _ Inside))as ToY.
assert(Ph:Yo h h0)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgIq h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(Yfam x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(Yfan(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yo in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
{ destruct High as((Spg&Nib&_) &_);split;[exact Nib|split;[exact Spg|]].
destruct RX as(xh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&XB);exact(proj1(XB base len Own)). }
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qct9.
Module QctA.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qb6 QT Qag Qko QuH QcKM Qfa Qes QaJ Qap QbK Qaj Qa7 Qwo QCC QjX QrR QdE QQ QbS Qab Qai Qc9 Qao QJ Qah Qfm Qm4 Qcbp Qcbq QcL3 QTG QUV Qaa QN SiteTracker QG Qaz Qbv Qad.
Import QdX QuA Qcsz Qcsh Qct0 Qct9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->forall sel,YfM sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_words(fun a=>YdN start a/\ w2n a+8<=w2n bs)s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi2u input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads(fun a=>YdN start a/\ w2n a+8<=w2n bs)s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _(proj1 X)Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi10 input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0z input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylm input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_&Bound).
pose proof Cell as(_&End);change(w2n Yz)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(YUL s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YVP YA s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcE s ev rec St)Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Yol s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yg6 s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yi guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y/\history_load_words(fun a=>YdN start a/\ w2n a+8<=w2n bs)g y bs tx msg fence first sel).
{ refine(history_load_body(fun a=>YdN start a/\ w2n a+8<=w2n bs)sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
_ Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
{ intros q0[(_&_&Early&_)Under];split;[exact(YjHW input ctxt s0 k s kb q0 D Site Key Early)|exact Under]. }
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yi guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yac _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
[eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Enter)Run Body)). }
apply(YXw y ev rec addr _ Below(proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns(Ya4 s g _ _ _ _ _ E owns R)ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.
Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykw s bs pl rows n bo arr tx log builder msg fence first ->forall sel,YfM sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n tx) ->history_load_words(fun a=>YdN start a/\ w2n a+8<=w2n bs)s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End QctA.
Module QctB.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ Qgf QfL QiE Qar QU Qdz QdW Qb0 Qes QaJ FrameIterationWork Qba QbV QaF QoG Qa1 QaK QbO Qku Qai Qcr QqQ Qce QJ Qac Qah Qcbo QfO Qlz Qcbg Qms Qjk Qiu QlX QcN QiL Qaa QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import Qwo Qaz.
Import Qov BBCopy QbK.
Import Qcbr Qm4 Qid Qcc2 Qqu Qee Qmq Qj3 QkG QaA QaR QaD QRr Qx1 Qaj Qfo Qcc3 QdY Qhr QhU Qab QQ Qap Qxr QeX.
Import QuA Qcp3 Qcsy Qct8 QctA Qcsp Qcsr.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:=
(forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yfr -> ~List.In(w2n op)Ym5 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->w2n op<>85 ->Keep a b).
Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->reached Ybu a YfN ep ->evaluate(YfN,ep)=(None,b) ->forall base len p,sel base len ->w2n lo<=w2n base ->w2n base+len<=w2n bs ->YB base len p ->memory b p=memory ep p) /\
history_other_dispatch s lower.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->YdN start lo ->w2n(YE bs)+64<=w2n bo ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->
(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yh ->Yj5 head lower L ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->
(forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) ->
(forall a,YdE L head a lower ->exists frames,YfG bs pl rows n bo arr tx log buf msg fence first a frames) ->
(forall a,YdE L head a(lower+1) ->YfM sel a) ->history_after_account head lower ->history_after_self lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdE L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words lo bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames(YjHX start lo Spot)
(path_mapped _ _ _ _(conj CodeStart(Qaj.YR _ _ _ D)) (Yn _ _ _ _ _ _ Root At))
(proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA)
(fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/
(w2n op=85/\forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yw2(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(YiiD start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self
ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k a bs tx D(Yn _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Yhq pre a root stack ev rec tail l Nest(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yil start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yku pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq)
(f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yd9 a).
{ intro Code;exact(proj1(YGv start a pre CodeStart(Yn _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof WordIn as(Low&High);change(w2n Yz)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live))
(YfP bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage(Yej a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge(Yej b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)c len addr Own _ WordIn).
4:{ refine(conj SpotA(conj SpotB _));lia. }
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Yy9 input ctxt s0 k a bs tx log D(conj CodeStart(Qaj.YR _ _ _ D))
(Yn _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdE L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
D(Yn _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes
owns R c len addr(Incl c len Own)Own(conj SpotA SpotB)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Copy BufA(Yn _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[exact SpotA|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QctB.
Module QctC.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeZ QfL Qdb QdW Qb0 QaJ Qba Qap QaF QoG QjB Qa1 QaK Qcr QJ Qah Qcc4 QfO Qxr Qlz Qms Qiu QeX QcN QN Qaq Qas QG Qa8 Qae Qcu Qad.
Import QuA Qcp3 QctB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->List.In(w2n op)Yn2 ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->0<Ybj a ev 16) ->
(forall ev rec,Yaz a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yu3 a ev rec) ->Keep a b.
Lemma history_last_writers start head lower:reached QG.entry_call start driver head ->YqA start(lower+1) ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YbS start x) ->history_launch_words head lower ->history_destruct_words head lower ->history_other_dispatch lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound
N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(YiiD start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold Yfr in Writer;unfold Ym5 in NotLog;unfold Yn2.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End QctC.
Module QctD.
 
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
Import QT QN Qk5 Qbl Qks Qau QG QJ QY Qap.
Open Scope N_scope.
Import Qai QaF QdE Qb5 QF3 Qcx Qby QZ Qac Qpa QkI Qaa Qah Qab QQ Qaj QbFL Qce QdV QaI Qj4.
Import QbFM Q8o QaP QgI QoJ QvF QaU Qao QgC QIR QaS Qaf Qae Qci.
Import QbFQ Qan QiF QIK QbFU QJJ.
Local Opaque evaluate.
Import Qq6 Qag QbFV.
Import QbFZ Qbi Qa7 Qm2 QaT QbFa QbFe QY2 QbX QbFh QbFi Qbt QAg QAz QbFn QbFo QbFp QbFu QbFx QbFv QrB QbFy QbG1 QJo QbG8 QbG7 QbB6 QbGF QFq QbGH QbGG QbFb QbGB QbGI.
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
Import Qey Qij QbmO QbFe QbFu QbB6 QT QbFh Qag QpI Qci QbFV Qan Qap Qbt QaT QaF QbGG QaP QbGJ QJo QbFa Qbi QoJ QaU QbFo QbFn QbGF QbFx QbG8 QbFM QbFU QbFQ QgC QY2 Q8o QgI QIR QdG QiF QbFi Qaf Qao Qts QJ QbG1 QIK QJJ Qaa QN QbFb QG Qq6 Qae QbX QrB QbxM QbxS.
Open Scope N_scope.
Local Opaque evaluate.
Import QbyK QB0 QhQ QbyL QbGJ.
Theorem YjHY input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi f)s ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yi f)s(Yi guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->YLV start bs ->YhA start bs ->Yo head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfbx head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbFa.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yfc Yd4 ProofBatch0085.QbFa.YfcW ProofBatch0085.QbFa.YfcX(Yi f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc4 Yd4 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhLC input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YP _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YG4 head(w2n a)).
{ refine(YfcI _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yfei head hp a(YP _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YG4 handler(w2n a))by(unfold YG4;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YL5 p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeQo input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:QgC.bodyof(strlit "pre_sha256")=Yi guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfc5 entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yi guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(YeTo input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(YfcJ head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YD8 entry h x pad)by(unfold YD8;rewrite G;exact RG).
assert(B:QgC.bodyof(strlit "pre_ripemd160")=Yi guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfcG entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Ye0(QgC.bodyof b2R)handler a).
{ refine(Yfcr entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfcy name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ YeQv _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(QgC.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yo z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0085.QbGJ.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YfdB YfdF kzg_in entry actual als art child a(proj1 kzg_check)YfdG M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfdZ entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Yfdl entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeQs input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfdx entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YfeF entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfH4 input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yal _ _(YGJ _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(Yfea entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold YkL;lia. }
assert(Full:Ye0(QgC.bodyof name)handler a).
{ refine(Yfcw entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yg3 _ handler _ Code Full(QgC.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QctD.
Module QctE.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QTF Qmd Qag Qax QaJ QZ Qco QbL QcG Qfl QfE Qc9 Qao QJ QaS QaR QN Qks.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Example generic_floor_checked:YjY[]YA=true/\Yhm YA=true/\
excludes_site Yl1 Ymb YA=true/\
List.forallb(YaG YgSo writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcNO QaS.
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
Import QY QT Qd2 QaJ QZ QbD Qap QaF QbGJ QQ QbFL Qj4 QJ Qah QcNO Qby Qaa QaR QN QG Qks Qad QcNP QctD QuA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjHZ {F}(d s:state 64 F)bs tx msg fence first owns(addr:word 64):code d=Yh ->Y7 d bs tx msg fence first owns ->reached YA d Ybo s ->YaJ(w2n addr+8)(globals d) ->YaJ(w2n addr+8)(globals s).
Proof.
intros Code(hp&old&fresh&warm&Ptr&_&Max&BT&TF&FM&Top&Fit&Bs&_)Site Alloc.
destruct generic_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached YA d q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
refine(Ynf YA d _ Code NoReset YgSo Table Marks Pure _ _ _ Site generic_observer).
exact Alloc.
Qed.
Definition quiet_words {F}(low:word 64->Prop)(d s t:state 64 F):=forall bs tx msg fence first owns,Y7 d bs tx msg fence first owns ->forall addr,low addr ->YaJ(w2n addr+8)(globals d) ->memory t addr=memory s addr.
Lemma quiet_start_words input ctxt s0 k(d s entry final t:S)child cr cm out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->reached Ybo s(Yi guestFn_frame_start)entry ->mapped entry ->Ybh entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->YiC entry cm ->evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->Yy t=Yy final ->
(forall a,w2n a<scratchStart ->memory entry a=memory s a) ->FLOOKUP(globals entry)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals entry)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->quiet_words(YdN(set_clock k s0))d s t.
Proof.
intros D DispatchCode Site(f&h&Kind&AtH&Inner)Start M Emp Act Cur Fr Bottom Gap Ptr Q Run Final Older Bs Hp
bs tx msg fence first owns Rt addr(Spg&_&KeyW&DigW)Alloc.
destruct(YjHZ d s bs tx msg fence first owns addr DispatchCode Rt(Yn _ _ _ _ _ _ AtH Inner)Alloc)as(hp&Heap&Bound&High).
change(w2n Yz)with scratchStart in High.
pose proof(YjHY input ctxt s0 k f h entry child addr hp addr D(Yn _ _ _ _ _ _ Site AtH)Kind(Yn _ _ _ _ _ _ Inner Start)Act Fr Spg KeyW DigW(eq_trans Hp Heap)High(N.le_refl _)Bound)as WordAt.
assert(Small:w2n addr<scratchStart)by lia.
assert(Away:YeF child cr addr).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
split.
- intros i I E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- intro E;rewrite E,Yq in Small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Quiet:YiC entry(Yaa(memory entry)child 112)).
{ change(YiC entry(theWord(Yj entry child 112)));rewrite Ptr;exact Q. }
rewrite(f_equal fst Final:memory t=memory final),
(Yfbz entry final child cr out _ M Emp Act Cur Fr Gap Away Quiet WordAt Run).
exact(Older _ Small).
Qed.
End QctE.
Module QctF.
 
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
Import Qbd9 Qc0D Qc0E QQF QbfQ QbfT QbfS QY QT Qk5 Qa2 QU Qgq Qh5 Qb0 QZ QbD Qap QjW Qbg QaF QV7 QtM QQ QbS QiZ Qgp Qx9 Qo1 Qab Qai Qbl Qpa Qj4 QJ Qac Qah Qby QEb Qkl Qaa QN QG Qxv Qks Qae QQ1 Qau QPy Qc0F QDm Qc0M Qaj Qcx QiW QcZ QaiM QbG Qc0x Qc0r Qd3 Qbsx Qgw QbK Qce Qmv QcNP QaJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcNQ Qc1c QuA QctE.
Lemma generic_publication_packet input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(YAb s ->YhQe s t) /\
((forall root,YAb s ->YiAR s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Ymd s ->forall d:S,code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words(YdN(set_clock k s0))d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha&fa&sa& (_&Fpa&Spa) &_&_&Floor0&Fit&_).
pose proof Stack as((Ev&Old&Emp0&_) & (base&cap&top&_&_&T&B&_) &_).
destruct Emp0 as(empty&Empty).
assert(Emp0:Ybh s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(YhOI s t ev rec[]empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Spa in S0;injection S0 as<-.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Spa;injection Spa as<-.
destruct(YhOL Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Placed&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr&OldLink).
rewrite Cur in Cr;injection Cr as<-.
assert(Lready:YiM ready cr ev rec(n2w 1)msg)by(change(YiM(Yl ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhBH Ybo s ready endcall cr ev rec(n2w 1)msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&_&_&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(PaidReady:YAb s ->Yyw entry child cr msg).
{ intro LiveRows.
split.
+apply NNPP;intro Miss.
refine(Ygk0 s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss LiveRows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj(PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
refine(YiAS input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr(PaidReady LiveRows)_ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite(Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(YiC entry msg \/Yyw entry child cr msg) /\YF final child/\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yd1 entry final child cr/\
Yj final child 112=Yj entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiC entry msg).
{ exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgeP input ctxt s0 k entry final child cr msg out D(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_introl Q)(conj Ef(conj CurF(conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygk4 input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef&CurF&Watch&_&Pointer).
exact(conj(or_intror Q)(conj Ef(conj CurF(conj Watch Pointer)))). }
destruct Observed as(Mode&Ef&CurF&Watch&Pointer).
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4Y child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiM;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->Yj t msg i=Yj site msg i).
{ intros i I;rewrite<-(Fields i ltac:(lia));unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite Yq by lia;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D(Yn _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry(Registered _(or_intror(or_introl eq_refl))) (Registered _(or_introl eq_refl))).
exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell(Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply Yq;pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by(pose proof Fr0 as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite H,Yq in E by lia;lia. }
destruct(YdbP en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiV opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmO in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yem final t child Final _).
destruct Mode as[Qt0|Paid].
+refine(YhPP input ctxt s0 k entry final child cr out D Hit Men(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
*assert(Kept:forall i,List.In i[8;16;232] ->Yj entry child i=Yj opened child i).
{ intros i I;apply Above;rewrite Yq by(cbn in I;intuition lia);lia. }
destruct Placed as(b&h&n&f&top0&W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
*change(YiC entry(theWord(Yj entry child 112)));rewrite Ptr;exact Qt0.
+assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPZ input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
Lemma generic_publication_records input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->(Ymd s \/YAb s) ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,YAb s ->YiAR s root ->Yj t root 32=Yj s root 32) /\
exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiM t cr ev rec(n2w 1)msg/\
(Yj t child 112=panSem.Word msg/\w2n child+280<=w2n(msg+n2w 32)%w/\
transfer_arguments s t msg) /\
(Ymd s ->forall d:S,code d=Yh ->reached QG.entry_call(set_clock k s0)YA d ->quiet_path d s ->quiet_words(YdN(set_clock k s0))d s t) /\
Yj t ev 112=Yj s ev 112/\Yad t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.
End QctF.
Module QctG.
 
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
Import Qjh QwN QaA Qjt QbXp Qc1K Qb6 Qar QT QU QbHQ Qan Qaj QPA QO4 QgB Qr1 QQ QbS Qa6 Qab Qai QJ QeI Qgl Qac Qcbi Qcbj Qaa QaI QaR QN QG Qaz Qam QxJ QdX QuA Qcst Qcss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem history_lookup_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yd6 s bs tx key ->Ya s(strlit "addr")key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X(YdN start)s t.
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
{ destruct(Yf5 s bs tx key(proj2(proj2 Ix))Query)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(YdN start)input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
}
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
Theorem history_ext_lookup input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yao ex bs pl rows n bo arr tx log builder msg fence first ->YfR ex tx(YE bs) ->YbZ ex bs tx ->Yak bs tx ->Ya ex(strlit "addr")target ->Yd6 ex bs tx target ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n addr+8<=w2n bs ->read_watch(YdN start)origin bs tx msg fence first addr ex ->read_watch(YdN start)origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run origin addr Above Watch.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yi guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh1 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbZ en bs tx)by exact(YdO ex en _ _ eq_refl Idx).
assert(Key:Yd6 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YKg true ex en tx target eq_refl A)(YDY ex en bs target eq_refl B)). }
destruct(Yf5 en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yao en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQD(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame(YdN start)origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_lookup_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Key Kaddr(conj RMen(conj(Yi9 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y92 input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi9 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yao u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfR u1 tx(YE bs))by exact(Yi9 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame(YdN start)origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yi guestFn_ext_code_of=Yi guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh1 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yh(strlit "get_code")=Some(ps,(Yi guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yao en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycm u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfR en2 tx(YE bs))by exact(Yi9 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yi guestFn_ext_code_of)ex(Yi guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOE input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya4 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame(YdN start)origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame(YdN start)origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame(YdN start)origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End QctG.
Module QctH.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb5 QT Qnm Q8d Qb0 QaJ Qap QAU QbK Qaj QcMC Qrs Qsi QQ Qab Qai QJ Qac Qah Qba6 QcPR Qk7 Qaa QaI QN QG Qam QEs QPe QiK Qau Qcbi Qcca Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcss QctG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QY QRH QaU QVk Q0I QcP2 Qf1 Qx7 Qxo QbU QjI Qao QpP QdX QuA Qcss QctG.
Lemma external_site_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YNK(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->w2n watch+8<=w2n bs ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup)Above Old.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(history_ext_lookup input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key
D Rp U P Lz Floor R C Idx Order Addr Lookup Run o watch Above(watch_frame(YdN start)o bs tx msg fence first watch x en eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End QctH.
Module QctI.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRQ Qb5 QY QT Qpg QU Q8d QPi QcLt Qb0 Qcx QaJ QZ Qap QaF QaU Qsi Qk3 QQ QjI QbRP Qab Qbl Qao QJ Qac Qb9 Qk7 QaI Ql9 QN Qaq Qas QAs Qam QEs QbmJ QPe QiK Qau Qc1N QTS Qcbi QaR Qb6 Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Import QdX QuA Qcss.
Lemma launch_warm_watch(low:word 64->Prop)(o x z:S)q ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt r:mapped x ->YH ev ->YfV x ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YFh(set_locals ls(dec_clock x))ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->read_watch low o bs tx msg fence first q x ->read_watch low o bs tx msg fence first q z.
Proof.
intros Mx Fr Px(addr&Key&Rel)Enter Run Flow Old.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(y:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2y y z ex(proj1 Mx)Run). }
pose proof(YnU x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as Py.
destruct(watch_frame low o bs tx msg fence first q x y eq_refl Old)as(Eq&X&Rt&LowQ&base&len&Held&Cell).
pose proof(proj1(YhQG X y z ev rec addr v bs pl rows n bo arr tx log builder msg fence first Fr Mx Py Rel Key Run X Rt))as Post.
split;[|exists X;split;[exact Post|split;[exact LowQ|exists base,len;auto]]].
refine(eq_trans _ Eq).
destruct Py as(_&_& (Act&_) &_&a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxR y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct Rt as(h&os&fs&ws&Ptr&_&_&_&_&_&_&_&_&_&_&_&Warm&Gr&_&Bounds).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
inversion Warm as[|spec peer specs peers Pair Rest];subst ws.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yx peer))in Slot.
assert(I:List.In peer((os++fs)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Same.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Same)as Id.
subst peer.
destruct(Bounds base len Held)as(Low&Span&Top).
refine(Ygyo y z ev hp a addr v base len Mx Act(conj(Ycg y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
Low Span Top(proj1(Yfk _ _)(proj2(proj1 Gr _ I))_ _ Held)q Cell).
Qed.
End QctI.
Module QctJ.
 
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
Import Q55 QEB QQ QJ QN Qae Qau Qcbi QEG Qxn Qbo QxJ.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import QdX QuA Qcss.
Local Opaque evaluate Yh guestAst.
 
Lemma price_watch {F}(low:word 64->Prop)(s t o:state 64 F)ret bs tx msg fence first q:mapped s ->evaluate(YiW,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Y8 z/\read_watch low o bs tx msg fence first q z) ->read_watch low o bs tx msg fence first q t.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y8 z/\read_watch low o bs tx msg fence first q z).
refine(proj2(Y13 s t ret P M Run _(fun x H=>proj1 H)_ Code)).
- intros x y G D B(A&Eq&owns&R&Tr).
split.
+unfold Y8,YaK in*;rewrite(f_equal snd G:globals y=globals x);exact A.
+split;[now rewrite(f_equal fst G:memory y=memory x)|].
exists owns;exact(conj(YSB x y bs tx msg fence first owns R G D B)Tr).
- intros x y(hp&stop&Frame&Keys&_)
((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) &Eq&owns&R&Tr).
pose proof(tracked_below x low bs tx msg fence first owns hp q R(table_heap_before _ _ _ _ Frame)Tr)as Fit.
pose proof(Ytw x y bs tx msg fence first owns hp stop R Frame)as Post.
destruct Frame as[H T Al[Lo Hi]_ _ _ _ Keep].
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
split.
+exists stop,fp,sp;split.
*unfold YaK;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exact(eq_trans(Keep q Fit)Eq)|exists owns;auto].
Qed.
End QctJ.
Module QctK.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcR Qb5 QY QT Qpg QU Qkh QEB Qax Qb0 QaJ QZ Qap QAU QbK Qaj QgB QcLr QcMC QaU Qrs QcLG Q88 QpP Qsi QQ QbS Qab Qai QbF2 Qao QJ Qac Qah Qba6 QcPQ QcPO Qk7 Qaa QaI QN QG QAs Qam QEs QPe QiK Qau Qad Qcbi Qcbk Qccc Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcss Qcsu QctJ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QbU QjI Qbp Qx7 Qf1 QbcU Q0I QcPP QcP2 QdX QuA Qcss Qcsu QctJ.
Lemma launch_delegation_watch(o:S)watch mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(((op=244 \/op=250) /\Yid op=f0/\mark=Yhd) \/
((op=241 \/op=242) /\YaA op=f0/\mark=Yb0)) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yi f0))e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n watch+8<=w2n bs ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow Above Old.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3g op)outside_price)(functions guestAst)=true/\
excludes_site(Yi3g op)outside_price(before_mark mark(Yi f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(YgV op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3g]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Ylq x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
Ya x(YgV op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(YgcF op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgcV op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgQ mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YNA x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi3U en z ex(proj1 Mx)Run). }
refine(price_watch(YdN start)en z o rv bs tx msg fence first watch Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached YA a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
pose proof(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(Yi5D input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia)
(YnU x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)
(Yis x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|].
exact(history_ext_watch input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig
D(Yn _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body o watch Above(watch_frame(YdN start)o bs tx msg fence first watch x inner eq_refl Old)).
Qed.
End QctK.
Module QctL.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QbXu Qo3 QY QT Qkh Qd2 Qh7 QZ Qap QbU QbK Qye QaU Qgv Qbn QQ QjI Qi2 Qab Qao QJ Qbu Qac Qah QcR3 Qk7 QN QG Qd3 Qam Qau QcR7 QKS Qc1G Qc1J QbbE QNO QSP QbmH Qa5 Qb0 Qcbi QbY0 QTS Qae QU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcss.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma launch_expand_low q(start x t:S)ev rec site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->w2n q+8<=scratchStart ->memory t q=memory x q.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
exact(Low q).
Qed.
Lemma setup_history_watch(start s h pre:S)f0 ev rec r bs tx msg fence first q:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->w2n q+8<=scratchStart ->read_watch(YdN start)s bs tx msg fence first q s ->let Layout:=read_watch(YdN start)s bs tx msg fence first q in(forall site name args,Ydx Yh4 name=true ->name<>strlit "extend_memory" ->YN site name args ->forall x p ls rt out z,reached(YdM(Yi f0))h site x ->Y8D s ev rec(ev+n2w 112)%w x ->Layout x ->QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->Y8D s ev rec(ev+n2w 112)%w z/\Layout z) ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Below Init Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QkL.YeT s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa5.Yds in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand(YdN start)s bs tx msg fence first q x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSX s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8D s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgQ Yhd _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiK5 start x z s site' ev rec args p ls rt out a(proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low q start x z ev rec site' args p ls rt out(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQC O start x z ev rec site' args p ls rt out bs tx msg fence first(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- exact(Writers site name args W Ne Here x p ls rt out z At(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(watch_frame(YdN start)s bs tx msg fence first q s h Eq Init))
(conj(Yem s h ev MG Buf)Ah)).
Qed.
End QctL.
Module QctM.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QdX QuA Qcss QctH QctI QctK QctL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QKS Qb5 QY QT Qkh Q8d Qb0 QaJ QZ Qap QAU Qf1 QbK Qaj QaD QcMC Qbn Qrs QpP QQ QbS Qab Qai QJ Qac Qah QcRj QcRk QcRn QcRp Qk7 Qaa QaI QN QG Qaz QEs QPe QiK Qau Qsi Q8r QccY QccZ Qcbi Qccb Qccd QdX QuA Qcss QctH QctI QctK QctL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma quiet_setup_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n watch+8<=scratchStart ->w2n watch+8<=w2n bs ->read_watch(YdN start)a bs tx msg fence first watch a ->forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->forall pre r,evaluate(YdM(Yi(YaA op)),h)=(r,pre) ->YaX r ->read_watch(YdN start)a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yid op=YaA op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7F input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(setup_history_watch start a h pre _ ev rec r bs tx msg fence first watch Kind M Root Eq Fr Gap Ex Pb Arena Below Init _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(SlotAbove:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiLB input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ SlotAbove)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZ8 a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch(YdN start)a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YQV f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch Yhd input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low(or_introl(conj Lop(conj Lf eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(Ysb a u h x z Yhd _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite<-Lf in At,Root,Cbk.
refine(Y9S input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End QctM.
Module QctN.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb5 QY QT Qpg Q8d QPi QaJ QZ Qap QbU QVD Qrs QQY Qsi QQ QjI Qai Qao QJ Qbu Qac Qk7 QaI QN QG QAs QEs QiK QcO0 Qau QaS Qad Qah Qfa QccX Qcce Qcbi QcPK Qaz Qb0 QxJ Qae Qf1.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QctF QuA Qcss QctM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QpP QaU QcOL QTG QaR QcPL QcPM QcPC Qab QbK Qaj QcNR QcMC QbS Qbk Qd3 Qaa QdX QctF QuA Qcss QctM.
Lemma history_quiet_dispatch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n watch+8<=w2n bs ->read_watch(YdN start)a bs tx msg fence first watch a ->memory u watch=memory a watch.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above Init.
pose proof Init as(_&owns&R&Tr).
pose proof Tr as(Min&_).
pose proof R as(hp&_&_&_&Ptr&_&Max&_).
pose proof(tracked_below a(YdN start)bs tx msg fence first owns hp watch R Ptr Tr)as End.
assert(Below:w2n watch+8<=scratchStart)by(change(w2n hp<=scratchStart)in Max;lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA a(Yi f0)e ->reached QG.entry_call start(Yi f0)e ->Yl e=Yl(YaZ a(n2w op)) ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\Yid op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaZ a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y7F input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6e input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2
Cbk Wm Ne Nw Here). }
apply(YgBa input ctxt s0 k lower a u e e ev rec Yhd(Yi f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6f a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2
Cbk site x0 args p ls rt At0 Here En0). }
assert(Kind:YaA op=guestFn_op_staticcall \/YaA op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Loc:YQ7 ev watch 0)by(right;now rewrite(proj1 WORD_ADD_0)).
assert(Handler:forall h y r,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->evaluate(Yi(YaA op),h)=(r,y) ->Yaf r ->memory y watch=memory a watch).
{ intros h y r At Eq Run Flow.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
pose proof(Yep a h ev rec MG Ex)as Sh.
pose proof(Yem a h ev MG Pb)as Bh.
assert(Ah:Y8 h)by(unfold Y8,YaK in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
assert(Keep:Yj y watch 0=Yj h watch 0).
{ refine(YiFU watch 0 start h y _ ev rec r Kind(proj1 M)Root Mh Fr Gap Loc _ Sh Bh Ah Run Flow _).
- intros pre rr Pre Good;split.
+exact(Yfz0 start h pre h _ ev rec rr Kind(proj1 M)Root Mh Fr Gap(WWcb h _ Kind At Root Eq) (conj(conj Sh(fun _ _=>eq_refl))(conj Bh Ah))Pre Good).
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj1(quiet_setup_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Below Above Init h At Eq pre rr Pre Good)).
- intros en mid flag Inner Live Quiet Generic Good.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
apply(YiFB watch 0 en mid h ev rec flag Me Fr Loc Gap Live Generic Good).
intros ->.
destruct(generic_publication_records input ctxt s0 k lower en mid ev rec D(Yn _ _ _ _ _ _ Site Hit)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Generic))Generic)as(_&child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ _(ex_intro _ h(conj Kind(conj At Inner))))bs tx msg fence first owns R watch Min(ex_intro _ hp(conj Ptr(conj End Max)))). }
unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep. }
refine(Yijc op a u ev rec lower watch _ Fa Ma Fr Gap(YcE a ev rec Ex)Below Body Low _ _).
- destruct Lop as[->| ->];cbn[List.In];auto 8.
- intros h y r At Eq Run _;exact(Handler h y _ At Eq Run Logic.I).
- intros h y exn At Eq Run _.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaK in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena).
destruct(Yfz6 start h y _ ev rec exn Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(WWcb h _ Kind At Root Eq) (Yep a h ev rec MG Ex)(Yem a h ev MG Pb)Ah Run)as((((Ev&Cur&Empty&_) &_) &_) &_).
exact(conj Ev(conj Cur(conj Empty(Handler h y _ At Eq Run eq_refl)))).
Qed.
End QctN.
Module QctO.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe Qjt QbXn QbTk QiA Qar QT QU Qan QaJ QZ Qaj QaD QgB QQ QbS QbO Qab Qai Qao QJ Qb8 Qo6 QSr Qaa QN SiteTracker QG Qad.
Import QcX7 Qcbv QhD QvA QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qct2.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem history_alive_bundle input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf msg fence first target ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\frozen X(YdN start)en z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
assert(Mid:C y/\frozen X(YdN start)en y).
{ pose proof(YBA en x bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Live)as Initial.
destruct Initial as(Rt&item&address&inner& (Place&Cache) &Gaps&Loc0&High&Rows&Sep).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rt)as(Next&Keep).
split;[split;[exact Next|]|exact Keep].
exists item,address,inner;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Sep))))).
- exact(YiTm input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place).
- exact(YgJl input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q Tq;exact(eq_trans(f_equal(fun g=>fst g q)Data)(proj2 Mid q Tq)). }
eapply(YBA y _ bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact(proj1 Mid)].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem history_destruction_alive input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\frozen X(YdN start)x z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaN _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(history_alive_bundle input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w ws X
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Old)Run).
Qed.
End QctO.
Module QctP.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qjt Qhe QbhM QHV Qee Qb6 QiA Qar QT QU Qan QaJ Qaj QaD QgB QQ Qa6 Qs4 Qn5 Qab Qai Qao QJ Qb8 Qac Qo6 QWO QnS Qaa QN SiteTracker QG.
Import QcX8 Q98 QcOi QcPT QhD QSw QaR QxJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcr6.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem history_destruction_getter input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X in
reached QG.entry_call start main sys ->reached main sys opcode h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->mapped h ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X(YdN start)x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
destruct(YiY9 input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first(w2n tx)ws item inner
D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound(conj Rs Pl))as((Rnew&Pnew) &_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpK input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
assert(Query:YiDt y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(Ylf y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya4 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
pose proof(Yhg x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+exact(proj1(YiFs X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry)).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End QctP.
Module QctQ.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbYi QbXV QbYX QT QFt QCZ QU QaD QQ Qa6 Qab QJ QeI QaI QdC Qaz Qbv Qea QlH QaW QCI QbLq QKp QCu QbYe QZk QbYf.
Import ReceiptHistoryRelocationStep QccH.
Open Scope N_scope.
Import QdX QuA Qcqa Qcqf.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Import Parameters.
Import QdX QuA Qcqa Qcqf.
Theorem history_covered_account_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(history_covered_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx8 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QctQ.
Module QctR.
 
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QbXY QbXV Qhe QbXX QZk QCu Qb6 QKp QXe QY QT QFQ QFt QU QNo QaD QQ QgH QQ2 Qab Qbs QJ QeI Qah Qb9 QiI Qi5 Q0V QaI QTW Qas QnQ QaQ Qae Qea QlH QaW Qcp.
Import ReceiptHistoryRelocationStep Q3a.
Open Scope N_scope.
Import panProps.
Import QdX QuA Qcqa Qcqb.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem history_created_transfer_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_transfer_step log s t bs tx msg fence first.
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
{ intros X RX;refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVr z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeZC z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YoX z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YGa s z t tx msg _(YGa z last t tx msg _(YMv last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y5e s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRP s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y5e z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRQ z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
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
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
Qed.
End QctR.
Module QctS.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYj Qhe QbhQ Qbed Qbec QbYX QKp QT QCZ QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QN QdC Qaz Qbv QaQ Qea QlH QaW QCI QbLq.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QccI.
Open Scope N_scope.
Import QdX QuA Qcqa Qcqe QctQ QctR.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem history_created_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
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
pose proof(Yca en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Ygi4 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_created_transfer_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Import Parameters.
Import QdX QuA Qcqa Qcqe QctQ QctR.
Theorem history_readable_transfer_commit {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YoB tx sender \/Ycb z bs tx msg fence first sender) ->
(YoB tx recipient \/Ycb z bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\history_transfer_step log z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(YoB tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgUE z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(history_covered_account_commit z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Ygi5 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(history_created_modify_commit z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QctS.
Module QctT.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qhe QXT Qbf3 Qbf4 QCu Qb6 Qblo QbmS QT QCZ QU QcR Qsq Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb QbM0 Qab Qai QdT Qaf QJ Qb8 Qaa QN Qaq QdC QG Qaz Qbv Qbo Qam QbLq Q1Y QccJ QccK QcOi QxJ QaR.
Open Scope N_scope.
Import QdX QuA QctS Qcqi.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import QdX QuA QctS Qcqi.
Theorem history_transfer_word_region(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\Yb8 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Yb8 en x bs tx msg fence first/\memory x watch=memory en watch).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yfvf en fin P value M(conj Live(conj(fun _ V=>V)eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgRS x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
rewrite(f_equal fst Same:memory y=memory x);exact Word.
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yxy x y bs tx msg fence first hp top Frame X(Own X V)))|].
destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Yc3 x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame watch);[exact Word|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb8 z y bs tx msg fence first/\
forall a,YB msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(YZd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(YeO en z y _ _ _ _ _ Oz Keep)|]].
assert(Q:YiDt z bs tx key).
{ destruct Safe as[Sep|Cr];[now left|right;exact(Ylf z bs tx msg fence first key Cr(proj1(proj2 Tz)))]. }
refine(eq_trans(transfer_getter_tracked input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge key Q Addr(conj(proj1 Tz)(proj1(proj2 Tz)))held(Oz held Input)watch _)Word).
split;[exact KeyEnd|exists base,len;auto].
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _ Own K)]. }
destruct(history_readable_transfer_commit en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&_&Keep).
split;[exact New|split].
+intros X V;exact(proj1(Keep X(Own X V))).
+exact(eq_trans(proj2(Keep held(Own held Input))base len Region Logic.I watch(conj Cell LogEnd))Word).
Qed.
Theorem history_transfer_word(held:word 64->N->Prop)base len watch input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->Y7 en bs tx msg fence first held ->held base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->w2n watch+8<=w2n tx ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\Yb8 en fin bs tx msg fence first/\memory fin watch=memory en watch.
Proof.
intros D start R Root Input Region Cell LogEnd KeyEnd WatchEnd.
exact(history_transfer_word_region held base len watch input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Input Region Cell LogEnd KeyEnd(or_introl WatchEnd)).
Qed.
End QctT.
Module QctU.
 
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
Import QEy Qjt QD4 QCd QOM QOi Qee Qb6 QiA QgK QeH Qar QT Qag QU Qav Qan QaJ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qab Qai Qc9 Qaf Qts QJ Qb8 Qac Qao Qah Qo6 QMk QN7 Qaa QN QdC SiteTracker QG Qaz Qbv.
Import QJj QccL QhD QcI Qaq QaR Qas Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QdX QuA QctT.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem move_placed_word(X:word 64->N->Prop)base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@Yz3 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->Yba start ws ->YtZ log items item ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->Y7 en bs tx msg fence first X ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->Step t/\Y7 t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low Spot EndWatch.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Pro RX Reg Cell Low Spot EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(_&Own&Word).
split;[|exact(conj(Own X RX)Word)].
exact(YiYO input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YLg _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem history_destruction_transfer_region input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN boot watch ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low Spot EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(Gap:YtZ log inner item).
{ intros b0 size0 c size[(-> & ->)|(q&I&Seg)]Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0(or_intror(or_intror Piece))Seg)as Away.
unfold YV in*;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address(w2n tx)kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR(YLP bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After x y eq_refl(conj Rs Pl))
(Ya4 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low Spot EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.
End QctU.
Module QctV.
 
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
Import Qjt QDc QbYO QbkR QbXf QbhV Qee Qb6 QHf QiA Qar QY QT Qag Qcc Qan Qn9 QaJ QfQ QaF Qaj QaD QQ Qa6 QbO Qab Qai QJ Qo6 QMk QcXB Qaa QN Qaq QdC Qas SiteTracker QG.
Import QcXC QhD QbWZ QbkS Qbhd Qac Qao QaR Qae QccE QccM QccN QccO QccP QccR QccS Qb8 QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import QdX QuA QctO QctP QctU.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws(X:word 64->N->Prop)base len(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN boot watch ->YjO s bs tx msg fence first ev ->Y7 s bs tx msg fence first X ->
(forall p len,YcJ s ev p len ->X p len) ->
(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YijT s watch(fun q=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb X)main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Spot Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:tracked X(YdN boot)watch)by(split;[exact Spot|exists base,len;auto]).
change(Yjc z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory s watch).
rewrite<-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(YijW s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Cache Reg Cell Low Spot EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yija input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(YijY input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal
h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End QctV.
Module QctW.
 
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
Import Qjt Qee QHf Qar Qb5 Qko Qfa Qes QaJ QbV QbK Qaj QaD QjB Qrs QQ QbO Qab Qai QJ Qfm Qm4 QccD QccT QccE QlX QHx Qid QyH QhD QvA QeN QaR QN Qaq QdC QG Qae QdX QuA QctV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_destruct_head(sel:word 64->N->Prop)base len watch input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->lower<=clock t ->Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yu3 s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->Yad s ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->YjO s bs tx msg fence first ev ->Ysk s msg ->Yr3 s bs tx msg fence first ->YfG bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->YfM sel s ->
(forall p size,sel p size ->(w2n p+size<=w2n tx \/ (p=msg/\size=176))) ->sel base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->memory t watch=memory s watch.
Proof.
intros D start builder frames U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Stack Owner Head RT Clean Ends Reg Cell LowBase Spot.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybv s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/Yn0 s frames p size).
set(Inv:=fun q:S=>Yjc q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(YijQ s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head _ RT Clean Ends C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I d sz Item;exact(conj(Full ev rec tail Chain p r I d sz Item)(Stack ev rec tail Chain p r I d sz Item)). }
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(EndWatch:(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176))by(unfold YB in Cell;destruct(Ends _ _ Reg)as[PrevBand|[-> ->]];lia).
assert(Below:w2n watch+8<=scratchStart).
{ destruct Tables as(hh&_&_&_&_&_&Max&_&TF&FM&MF&FH&_).
change(w2n hh<=scratchStart)in Max;lia. }
refine(YijU s watch Inv Below(fun x y=>YBA x y bs pl rows n bo arr tx log buf msg fence first ws kb O Before After)YA s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcE s ev rec(proj1 X))Cut(conj Seed eq_refl)_ Run).
refine(history_destruction_cases input ctxt s0 k kb ws O base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work(or_introl Reg)Cell LowBase Spot Log(proj1 Seed)_ EndWatch Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
intros p size Rel;right;exists ev,rec;split;[now left|exact Rel].
Qed.
End QctW.
Module QctX.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaA Qgf Qtv Qee Qfo Qar Qdz QdW Qb0 Qes Qba QbV QaF QbK Qwo Qa1 QaK QbO QjN Qku Qai Qcr QqQ Qce QJ Qac Qah Qm4 QfO QccU QccV Qlz Qms Qjk Qiu Q0Y QlX Qmq Qie Qid Qj3 QkG QcN QiL Qaa QN Qaq Qas QG Qaz Qae QnR Qcu Qad QeZ QoG QaJ QQ Qxr Quz QuJ Qav Qaj Qccf Qab Qa8.
Import QuA Qcp3 QctN QctW QctC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Theorem history_quiet_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->YdN start lo ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->history_paid_creation_words head lower ->history_launch_words lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Yn2 in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a lower M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[exact SpotA|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End QctX.
Module QctY.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qc1K QbNh Qee QY Qnm Qan QaF QbK QgB QG6 Q0I Q7W QZd QcPT QcOi QnS QaI Qxo QKS QPD Qx7 Qb5 QT Qpg QU QPi Qb0 QaJ Qap QAU Qf1 QaU Qrs Qsi QQ Qab QcMF QVk Qai Qao QJ Qac Qah Qaa QN QG Qam QPe QiK Qau Q9F Qcca Q98 Qcbi QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcr6 Qcss QctG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QdX QuA Qcr6 Qcss QctG.
Lemma receipt_lookup_packet_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDt x bs tx key \/Yd6 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg(Old&X&Rx&Track).
pose proof(proj1(YiYa(fun _ _=>False)input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yis x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame(YdN start)o bs tx msg fence first watch x en eq_refl(conj Old(ex_intro _ X(conj Rx Track))))as(_&Y&Ry&Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key(YCV x en _ _ _ K eq_refl eq_refl eq_refl)Arg Ien Y Ry watch Ty). }
assert(Q:YiDt en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnK x en _ _ _ _ eq_refl Tx)(YnK x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhT(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma sender_lookup_packet_watch(o:S)watch input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5j op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma paid_sender_site_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeC op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi88 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysb a u e x z Yb0 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylu bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YaA op=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeC op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->read_watch(YdN start)o bs tx msg fence first watch v ->read_watch(YdN start)o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysb a u e v fin Yb0 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6y site=true).
{ unfold Yi6y;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi79 _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y3f input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yi guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QctY.
Module QctZ.
 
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
Import Qjh Qbe Qc1M Qc1T Qc1G QNO QU Qan Qaj QgB Q3h Qxo QKS Qee QPD Qx7 Qb5 QT Qpg Qkh Qnm QPi Qb0 QaJ QZ Qap QbU QAU Qf1 QbK QaU Quu Qrs QpP Qsi QQ QbS QjI Qab Q7V Q0I Qai Qaf Qao QJ Qac Qah QcXP QcXQ Q9F Qaa QaI QN QG Qam QPe QiK Qau Qad Qcbv Qcbi QxJ QdX QuA Qct2 Qcss.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_alive_read(o:S)watch input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->w2n watch+8<=scratchStart ->read_watch(YdN start)o bs tx msg fence first watch en ->read_watch(YdN start)o bs tx msg fence first watch z.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run Below Old.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yf5 x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(watch_frame(YdN start)o bs tx msg fence first watch en x eq_refl Old)as(Eq&X&Rx&Track).
destruct(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)X Rx)as(Next&Keep).
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(watch_frame(YdN start)o bs tx msg fence first watch last _ _ _);[reflexivity|].
refine(watch_operand(YdN start)o bs tx msg fence first watch y last Below _ _).
- refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
- split;[exact(eq_trans(Keep watch Track)Eq)|exists X;exact(conj Next Track)].
Qed.
Lemma paid_alive_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi f0)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->YaA 241=f0 ->mapped e ->Yl e=Yl(YaZ a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>YfV v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrM(YeC 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeC 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->w2n watch+8<=scratchStart ->read_watch(YdN start)o bs tx msg fence first watch x ->read_watch(YdN start)o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(Ysb a u e x fin Yb0 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylq e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7E input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YV8
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7F _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfp z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YWz 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
intros Below Old.
exact(history_alive_read o watch input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run Below(watch_frame(YdN start)o bs tx msg fence first watch x inner eq_refl Old)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoO(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End QctZ.
Module Qcta.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QdX QuA Qcss QctH QctI QctK.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qxo Qx7 Qb5 QT Qb0 QaJ Qap QbU QAU Qf1 QbK Qaj QaU Qrs Qsi QQ QjI Qab Q0I QVk Qai Qao QJ Qac Qah Qcbi Qccb QccZ Qccd Q9p Qaa QaI QN QG Qaz QPe QiK Qau QdX QuA Qcss QctH QctI QctK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma paid_setup_read_watch watch input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Yad a ev ->Y8 a ->Yao a bs pl rows n bo arr tx log builder msg fence first ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->w2n watch+8<=w2n bs ->forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl a ->forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt out z,reached(YeC op)h site x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->read_watch(YdN start)a bs tx msg fence first watch x ->read_watch(YdN start)a bs tx msg fence first watch z.
Proof.
intros D start U P Site Body Low Lop Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above h Hit Eq site f args W Ne Here x p ls rt out z At Enter Eval Good Lx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(YRh input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yry a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiZi a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as(Setup&Key).
exact(launch_warm_watch(YdN start)a x z watch ev rec bs pl rows n bo arr tx log builder msg fence first args p ls rt out(path_mapped _ _ _ _ Mh At)Fr Setup Key Enter Eval Good Lx). }
destruct(YQV f W Ne Nw)as[->| ->].
2:{ exact(launch_delegation_watch a watch Yb0 input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low(or_intror(conj Lop(conj eq_refl eq_refl)))Mh Eq Fr Gap Ex Arena Lay Links W1 W2
site x args p ls rt out z At Here Enter Eval Good Above Lx). }
destruct(Ysb a u h x z Yb0 _ site _ args p ls rt out lower Hit Body Low At Here Enter Eval)as(Lz&Rp).
refine(external_site_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt out
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Mh At)Enter Eval Good _ Above Lx).
refine(Y3f input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt
D U P Lop Mh Fr Floor Order J Cbk Root At _(or_introl eq_refl)Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia.
Qed.
End Qcta.
Module Qctb.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL Q3h QCV Qxo QbXv Qc1J Qc1G QbbE QKS Qee QNO QSP Qx7 Qb5 QT Qkh Qax Qb0 QaJ Qap QbU QAU Qf1 QbK Qgv Qbn Qrs QpP QQ QjI Qab Q0I Q7o Qai Qao QJ Qac Qah QcXR QcXS QcXT QcP2 QcR7 Qaa QaI QN QG Qd3 QPe QiK Qau Qa5 Qcch Qcci Qccj Qcbi QccY Qaz QPD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import QdX QuA Qcss QctL QctY QctZ Qcta.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_setup_watch watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yi(YaA op))e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(YaZ a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->w2n watch+8<=scratchStart ->w2n watch+8<=w2n bs ->read_watch(YdN start)a bs tx msg fence first watch a ->forall pre r,evaluate(YeC op,e)=(r,pre) ->YaX r ->read_watch(YdN start)a bs tx msg fence first watch pre.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below Above Init pre r Run Flow.
pose proof(YRh input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>read_watch(YdN start)a bs tx msg fence first watch y).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaK in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkL.YeT a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Ykg a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa5.Yds in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypa x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(watch_operand(YdN start)a bs tx msg fence first watch x z Below(proj1 D0)Lx). }
refine(proj2(proj1(YgSY a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8D a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgQ Yb0 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiK5 start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
destruct Lx as(Prev&O&R&Tr).
split.
+exact(eq_trans(launch_expand_low watch start x z ev rec site' args p ls rt out
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good Below)Prev).
+exists O;exact(conj(proj1(YhQC O start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good O R))Tr).
- assert(Wm:Ydx Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaU _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiET x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(Ykg z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+destruct Wm as[Wr|[->|[-> ->]]].
*exact(paid_setup_read_watch watch input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Pb Arena RM Lay Links W1 W2 Above e Rl Fe site name args Wr Ne Here x p ls rt out z At Enter Eval Good Lx).
*destruct(sender_site site)eqn:Yes.
-- exact(paid_sender_site_packet_watch a watch input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt out z At Enter Eval Good Lx).
-- exact(paid_nested_packet_watch a watch input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At Enter out z Eval Good Lx).
*exact(paid_alive_watch a watch input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here x p ls rt out z At Enter Eval Good Below Lx). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(watch_frame(YdN start)a bs tx msg fence first watch a e Eq Init))
(conj(Yem a e ev MG Pb)Ah)).
Qed.
End Qctb.
Module Qctc.
 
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
Import QbW0 QPy QeH QY Qvc Qa7 Qm5 QoD Qm3 Qks QaW QbeD QbeE Qb6 Qai Qbg QbWX QbWZ Qa2 Qxn Qzg Qbo Qfb QbeI QbeJ QRP QgI Qcs Qco Qav QfX Qc9 QvJ QbmW QbeH Qe0 Qci QcR QjA QjW Qaj Qab QdT Qj8 Qw2 Q5J Qaf Qao Qbu Qah QYG Qaa QG QkT QxN Qbk5 Qbk6 QaD QbeF QbeK QFa QI1 QbeG Qblo Qar QT Qag Qe5 Qd2 Qf5 Qcc QZ QbD Qap QaF QbG QaU QQ QdG QJ Qac QN QdC QbAF QlO QxC Qgx Qad QCu Qaq Qae QdX QuA Qan QbyL.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Context(watch:word 64).
Hypothesis WatchLow:w2n YG<=w2n watch.
Hypothesis WatchHigh:w2n watch+8<=w2n msg+176.
Local Abbreviation Both:=(fun x:S=>Ready x/\memory x watch=memory pre watch).
Lemma history_paid_growth(x y:S)hp stop:Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(YghB pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
pose proof(proj1(proj1 R))as(h&_&_&_&Ptr&_&_&_&TF&FM&Top&FH&_).
pose proof(table_heap_before _ _ _ _ H)as Eq.
unfold Yo in Ptr,Eq;rewrite Ptr in Eq;injection Eq as<-.
exact(eq_trans(table_older_words _ _ _ _ H watch ltac:(lia))K).
Qed.
Lemma history_paid_emit input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->YgX x child floor ->Both x ->evaluate(Yi guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOd x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(history_paid_growth x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbI _ _(Ybx(strlit "bs")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbI _ _(Ybx(strlit "ts")10) (Yi guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(YZl input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma history_paid_dispatch input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->YdN start watch ->forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low(Spg&_&KeyW&DigW)site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yhh)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(YghK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
exact(eq_trans(YhLD input ctxt s0 k p en child watch hp watch r y D Root Visit A Fr Spg KeyW DigW Ptr Lim(N.le_refl _)ltac:(lia)Run Flow)(proj2 Init)).
Qed.
Lemma history_paid_data(x y:S):Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(YghG pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(eq_trans(f_equal(fun m=>fst m watch)E)Old).
Qed.
Lemma history_paid_prologue input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->YgX p child floor ->
(forall w,w2n floor<w2n w ->YwM p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both s ->Both t) ->
(forall site args,YN site(strlit "run_precompile")args ->YcF prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
assert(Check:Yeh YGw prologue=true)by(vm_compute;reflexivity).
refine(Yux prologue p Both history_paid_data YGw _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3D f Name)as[->|[->| ->]].
- intros x b ls rt v y At Was Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good Was).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:YgX x child floor).
{ apply(YtJ p x child floor Fr Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yi guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(history_paid_emit input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F(history_paid_data x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
Lemma history_paid_both_frame(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YO0 pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(eq_trans(f_equal(fun u=>memory u watch)E)W).
Qed.
Lemma history_paid_scratch(x y:S)ev rec:Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YdAE ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,YeF ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(YghD pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
transitivity(memory x watch);[|exact Old].
assert(Bound:w2n watch+8<=w2n hp)by lia.
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yz)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;rewrite Eq,Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma history_paid_start(s t:S)ev rec ret:mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->Both z) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YTE _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(history_paid_both_frame z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(history_paid_both_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(history_paid_scratch st u ev rec(history_paid_both_frame z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(history_paid_both_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJV _ _ _ _ R Tail)as(G&W).
refine(history_paid_scratch before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qctc.
Module Qctd.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QEy Qey Qhe QD4 QPB Qb6 QKp QgK QeH Qar QY QT Qag Qav QcR QaJ Qap Qbg QaT QaF Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QaU QQ QbS Qa6 Qab Qai Qbl Qc9 QdT QdG QzQ Qaf Qao Qts QJ Qb8 QhD QvA QN7 Qaa QaR QN Qaq QdC QG Qaz Qbv QmR QJj.
Open Scope N_scope.
Import Qm1 Qla Qas QccL QCd Qee QdX QuA QctT.
Local Abbreviation move:= (Yi guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Import QdX QuA QctT.
Theorem history_switch_word(X:word 64->N->Prop)base len watch builder input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->Y7 en bs tx anchor fence first X ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->w2n watch+8<=w2n anchor+176 ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybv en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Y7 t bs tx anchor fence first X/\memory t watch=memory s watch.
Proof.
intros D start U P Pro RX Region Cell LogEnd LowW EndWatch Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good Qey.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPB.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8j en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycg en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuW en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb8 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
destruct(history_transfer_word_region X base len watch input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient
D At(Preserve X RX)Region Cell LogEnd LowW(or_intror EndWatch)Initial U P Run Time Sponge Sender Recipient(YgW en m _ _ _ _ _ sender Preserve SR)
(YgW en m _ _ _ _ _ recipient Preserve RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(_&Own&Word).
exact(conj(Own X(Preserve X RX))Word).
Qed.
End Qctd.
Module Qcte.
 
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
Import QPh QbeK QbeH QbeG QbfT QbfS QjA QZ Qbg QbG QaV QbfZ Qc1Z Qc1a QCu QKS QNW QFa QCd QPy Qc1b QI1 QNr Qb6 Qar QY QT QaJ Qap QaF Qaj QaU QQ Qab Qai QdG Qao QJ Qb8 Qac Qah QRB QhD QoD Qaa QaR QN QdC QG Qks Qc1c Qccl Qccm QaD Qaq Qad QdX QuA Qctc Qctd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym7 pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yxr pre bs pl rows n bo arr tx log builder msg fence first).
Lemma history_paid_packet(X:word 64->N->Prop)base len watch input ctxt s0 k lower(en t:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo en ->Yy en=Yy pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybo,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YYw pre en bs tx msg fence first ->YhQe en t ->Y7 pre bs tx msg fence first X ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->YdN start watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory en watch.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Ptr&Mode&Args&Keys&Older)Owners Region Cell LogEnd WL WH.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
enough(Out:Ready final/\memory final watch=memory pre watch).
{ rewrite(f_equal fst End:memory t=memory final),(f_equal fst Data:memory en=memory pre).
exact(proj2 Out). }
refine(history_paid_start pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaO _ _ _ _ Pro))as TimeP.
destruct(YgkG pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
assert(Word:memory p watch=memory pre watch).
{ destruct(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
rewrite(f_equal memory E:memory p=memory entry),Older by lia.
now rewrite(f_equal fst Data:memory en=memory pre). }
refine(history_paid_prologue pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Word)Body Flow TimeP _(history_paid_dispatch pre bs pl rows n bo arr tx log builder msg fence first watch(proj1 WL)WH input ctxt s0 k p child D Visit A Fr Low WL)).
- change(YgX(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0f input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good Prev.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
destruct(YgkE pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _
Me Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J)as(H&Te&Je&sender&recipient&From&To&K1&K2).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(eq_trans _(proj2 Prev)).
exact(proj2(history_switch_word X base len watch builder input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit(proj1(proj2 Seed)X Owners)Region Cell LogEnd WL WH Body TimeP A Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgW entry p _ _ _ _ _ sender(Ya4 entry p _ _ _ _ _ E)K1)
(YgW entry p _ _ _ _ _ recipient(Ya4 entry p _ _ _ _ _ E)K2)site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qcte.
Module Qctf.
 
Import Qbg Qab QbS QaF Qks Qc1c QNr QbfI QdC QcNR QcXV Qaa QaV Qah QKS Qao.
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
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Q7E QbfQ Qx7 Qap QaU QpP QaN Qah QcXU QcOL Qkk Qaq Qad Qxo QbfI Qee Qkg Qb5 QY QT Qb0 Qes QaJ QcNR QaF Qf1 QbK Qbn Qrs QQ QbS QbO Qbk Qab QcO6 Qai QJ Qac QcR1 QcXN QcXO QcXX QcPD QcP2 QvE QcR3 QcR2 QO5 QeN Qaa QaI QN QdC QG QiK Qau QcPE Qcck Qccn Qcbi QaR QaD Qaz Qan Qaj QdX QuA Qcss Qctb Qcte.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yh guestAst evaluate dispatcher.
Lemma history_paid_dispatch_word(owns:word 64->N->Prop)b len q input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->Y8 a ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yao a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yi(YaA op))h ->Yl h=Yl(YaZ a(n2w op)) ->forall pre,evaluate(YeC op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybv pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->Y7 a bs tx msg fence first owns ->owns b len ->YB b len q ->w2n q+8<=w2n bs ->YdN start q ->w2n q+8<=w2n msg+176 ->memory u q=memory a q.
Proof.
intros D start U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields R Own InQ JL BL WH.
assert(Base0:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(N.le_trans _ _ _ Base0(proj1 Lay))as Base.
pose proof InQ as(Lo&Hi).
pose proof RM as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
change(w2n Yz)with scratchStart in Lim.
pose proof(proj1(proj1(proj2 Lay)))as KeyFloor.
pose proof BL as WL.
assert(Below:w2n q+8<=scratchStart)by lia.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached YA a(Yi(YaA op))e ->Yl e=Yl a ->QcO6.paid_ready e(YaA op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEX input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YYv e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
enough(Keep:Yj u q 0=Yj a q 0)by(unfold Yj in Keep;now rewrite(proj1 WORD_ADD_0)in Keep).
refine(YiFE q 0 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fetch Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Ready _ _ _).
- right;now rewrite(proj1 WORD_ADD_0).
- intros e Rl Fe pre rr Pre Good.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
split;[exact(proj1(YiEV input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(paid_setup_watch q input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Below ltac:(lia)_ pre rr Pre Good)).
split;[reflexivity|exists owns;split;[exact R|split;[exact WL|exists b,len;auto]]].
- intros e Rl Fe en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
unfold Yj;rewrite(proj1 WORD_ADD_0).
assert(Kind:YaA op=guestFn_op_call \/YaA op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&L).
unfold YeC in Pre;rewrite Pre in RunW;injection RunW as<-;lia. }
destruct(YiEX input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Pre Time)as(Tables&Journal&Key).
pose proof(YYi e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))as TimeEnd.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P TimeEnd Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
pose proof(proj1(YiYi(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
refine(history_paid_packet pre bs pl rows n bo arr tx log builder msg fence first owns b len q input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Rp Own InQ JL WL WH).
unfold Ybo;rewrite Call;exact TimeEnd.
Qed.
End Qctf.
Module Qctg.
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgf Quz Qxo QfL Qee Qdb Qar QT Qdz QuJ QdW Qav Qb0 QaJ FrameIterationWork Qba Qap QbV QaF Qf1 QbK Qaj QoG Qa1 QQ QaK QbO Qje Qku Qai QaE Qcr Qce QJ Qac Qah QfO Qxr Qcco Qccg Qlz Qms Qjk Qiu QeX Qmq Qdt Qj3 QkG QcN QiL Qaa QN Qaq QjE QdC Qas QG Qat Qa8 Qaz Qae QnR Qcu Qau Qad.
Import Qccp.
Import QuA Qcp3 Qctf QctX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yax s.
Let L:=fun s=>G s/\Ycl s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Ye4 dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yo x hp/\w2n hp<=w2n Yz/\
YqI x dir(w2n tx)parts records zones index/\
(forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YB b len a ->memory y a=memory x a).
Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YwX L s a b lower ->reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeK a op ->(w2n op=240 \/w2n op=245) ->evaluate(YA,a)=(None,b) ->lower<clock b ->YdE L s a(lower+1) ->L a ->L b ->Limit a ->
(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\0<Ybj a ev 16) ->Yy a<>Yy s ->Keep a b.
Theorem history_paid_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YdN start lo ->YbY start lower ->YbO bs tx log bo arr floor ->Yi5 head msg owns ->w2n(YE bs)+64<=w2n bo ->
(forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yhj start head bs pl rows n bo arr tx log buf msg fence first L x) ->
(forall c len,sel c len ->owns c len) ->history_creation_words head lower ->history_paid_creation_words lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Spot Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaN _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:Yaz a ev rec)by(change(Yaz(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygb a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya5(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yic a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(Ylc input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(YB6 a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YyM start a(lower+1)M(Qav.Yae _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:Yk0 bs tx msg fence first pre ev).
{ destruct(classic(YsX pre ev rec tail))as[Saved|Missing].
- exact(Yt5 pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yuj head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre)))
(Yuk head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(Yijd start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfP bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)SpotA ltac:(lia)).
Qed.
End History.
End Qctg.
Module Qcth.
 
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
Import QbYj Qhe QXT Qbed Qyf Qbf3 QbYX QbeT Qee QCu Qb6 QeH QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qab Qai QJ Qac Qah Qaa QN QdC QG Qaq Qbo Qae.
Import ReceiptHistoryCoveredTransfer QccJ ReceiptHistoryRelocationStep QccK QaD Qaz QaR QxJ.
Import QdX QuA Qcqa QctQ QctS Qcqi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_indexed_commit input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_modify_state_commit)en ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->history_relocation_step log en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YWs input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:YoB tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(history_covered_account_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(history_created_modify_commit en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Theorem history_nonce_word(X:word 64->N->Prop)base len watch input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Y7 s bs tx msg fence first X ->X base len ->YB base len watch ->w2n watch+8<=w2n bs ->w2n watch+8<=w2n bs ->YdN boot watch ->w2n watch+8<=w2n msg+176 ->memory t watch=memory s watch.
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time RX Reg Cell JL BL WL WH.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Yb8 s z bs tx msg fence first/\
memory z watch=memory s watch).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
pose proof(proj1(proj2 L))as ReadIx.
pose proof(transfer_getter_tracked input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor ca(Ywn bs tx msg fence first g ca Kg ReadIx)Arg(conj(proj1 L)ReadIx)X(Ya4 s g _ _ _ _ _ E X RX)watch(conj WL(ex_intro _ base(ex_intro _ len(conj Reg Cell)))))as W.
assert(Both:Tables z/\Yb8 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0x input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- split;[|rewrite W,(f_equal memory E:memory g=memory s);reflexivity].
exact(YeO s g z _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Keep). }
unshelve epose proof(Yghg s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Wz).
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(history_indexed_commit input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Keep.
pose proof(proj1(Yxy z u _ _ _ _ _ hp top Frame X(Rz X RX)))as Ru.
rewrite(f_equal memory End:memory t=memory last),(proj2(Keep X Ru)base len Reg Logic.I watch(conj Cell JL)).
rewrite(table_older_words _ _ _ _ Frame watch);[exact Wz|].
destruct Live as(h&_&_&_&Ptr&_&_&_&TF&FM&Msg&Fit&_).
pose proof(table_heap_before _ _ _ _ Frame)as Old.
unfold Yo in Ptr,Old;rewrite Old in Ptr;injection Ptr as<-.
lia.
Qed.
End Qcth.
Module Qcti.
 
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QQK Qcy QT Qag QaT Qa7 Qj5 Qbi Qcz Qdu Qaf QJ Qjg QN QG Qm2 Qii Qa4 QlU QdD.
Open Scope N_scope.
Local Fixpoint preceding_calls(p:prog 64):list funname:=if Yd4 p then[]else
match p with|Seq a b|If _ a b=>preceding_calls a++preceding_calls b|While _ b|Dec _ _ _ b=>preceding_calls b|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b|Call _ f _=>[f]
|_=>[]end.
Local Fixpoint preceding_functions fuel seen pending:=match fuel,pending with|S k,f::tail=>if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YcLs f)++tail)
|_,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.
Local Example witness_after_initialization:forallb(cut_entry Yd4 witness_read_suffix before_name)(functions guestAst)=true/\
Yfc Yd4 witness_read_suffix before_name QG.entry_call=true/\
Yfc Yd4 witness_read_suffix before_name(Yi guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example nibble_stable:keeps_key YaH Ys1 Yeo=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque functions keeps_key Qag.entry_ok forallb.
Theorem YjHa input ctxt initial k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_ws_storage_root_of)s ->FLOOKUP(globals s)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Visit.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&st&K&Before&After).
pose proof(Yc4 Yd4 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ Before)as Code.
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After)).
exact(Y3n input ctxt initial k st D Before).
Qed.
End Qcti.
Module Qctj.
 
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaA Qbbv Qbc0 Qbby Qbc1 Qbc2 Qbmw Qxl Qb6 Qbc6 Qfo QbcA Qbc5 QEP Qb9N Qar QT QU QRL Qan QaJ QaF Qaj QaD QgB Quu QQ QbS Qab Qai QJ Qb8 Qgl Qac Qny QhD QqA QnS Qaa QN QnQ QG Qae QdD Qcz.
Open Scope N_scope.
Import QaR QSw QxJ Qb3P QcLf Qcti QdX QuA.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Theorem deploy_checks_word X watch main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye6 s bs 72 20 key ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first X ->tracked X(YdN start)watch ->memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycm s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf62 x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YnK s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgbE x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfp s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4m input ctxt s0 k a D Root)as(bs0&nib&B&Nib&Bound).
pose proof(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&BG&_).
rewrite(f_equal globals Ea:globals a=globals y),BG in B;injection B as<-.
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yij x bs tx msg fence first O X R(Yhg s x _ _ _ _ _ X Ex RX))as Joined.
destruct(YgbA x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&Keep).
assert(T:tracked Both(YdN start)watch).
{ destruct Track as(W&base&len&Reg&Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y(YdN start)bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite(f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep watch watch(conj(N.le_refl _)(proj2 T))), <- (f_equal memory Ea:memory a=memory y).
destruct WL as(Spot&NibW&_).
pose proof(NibW nib(eq_trans(eq_sym(YjHa input ctxt s0 k a D Root))Nib))as Gap.
apply(YDL a b watch q(proj1 Ma));[|exact Read].
exact(YD1 input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
Qed.
End Qctj.
Module Qctk.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfJ Qee QcM0 QcLz QcM9 QaJ Qsi Qa6 QBm QcO4 QZd Q6i Qai QcON QcOj Qaa Qt7 Qbe Qbcb QbcC QHs QSa QbcI QbcH QbcD QyR QY QT QcM6 QbEX Qan QZ Qap Qcd QYH Qbn QQY QpP Qyw QQ QeF Qab Qao QJ Qbu QcOL QN QG Qae Qad QcOM QTG Qcch Qcbi QaR Qaq QaF.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcss QctY.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Import Qax QcG Qc4 Qdx Qc1 Qeu QdX QuA Qcss QctY.
Lemma creation_output_region(h en:S)second msg f args size b(hp:word 64):mapped h ->Yhz4 h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yo en(Yab hp size) ->w2n hp<=w2n Yz ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp/\w2n msg+176<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YjJ(Yky(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCp(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yph YiCp _ h en _ _(proj1 YiCq)
(proj1 M)(proj2 YiCq second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yz)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
Lemma history_creation_pair(h:S)ev rec second msg watch:Yhz4 h msg ->w2n YG<=w2n watch ->w2n watch+8<=w2n msg+176 ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3Q(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply Ygbw;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck h en second _ M Layout Visit)as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi6K e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi6L e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6M x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi&TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.
Lemma history_creation_setup(owns:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yak bs tx ->Yb5 e Yc9 Yc8 YG ->QcM9.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Y7 e bs tx msg fence first owns ->owns base len ->YB base len watch ->YdN start watch ->w2n watch+8<=w2n msg+176 ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhz4 e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0&os&fs&ws&_&_&Max&_&_&_&Mf&Fh&_).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:YQ7 ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(YiCv watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _(history_creation_pair e ev rec d msg watch Msg(proj1 WL)WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiCC input ctxt s0 k lower a u e e ev rec Yjk(Yi guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5s start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(Ysb a u e x z Yjk(Yi guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5r start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBT e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFg ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKy 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylu bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjS e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
destruct(Pass owns RX)as(Y&Ry&Incl).
unfold Yj;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned)Cell)]]].
Qed.
End Qctk.
Module Qctl.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbI QbW4 QZc QHV Qbfb Qee Qar QT Qkd Q9f QcMc Qnm Qan QaJ QbD Qap Qbp QaF Qaj QaD QgB Qbn Qsi QQ Qa6 Qs4 Qn5 Qab QBm Qai Qao QJ Qb8 QcOR Q8i QWO QcPT Qny QhC QnS Qaa QN SiteTracker QG Qam.
Open Scope N_scope.
Import Qcch Qcbi QaR Qaq Qccv Qccw.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qcss QctY Qctk.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QdX QuA Qcss QctY Qctk.
Lemma creation_sender_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->YdR h bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->YN site(strlit "get_account")args ->Yhn(before_mark gc_m1 YbF)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiKG input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8R h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkQ h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8S h x ev Fr Clear)as Outer.
destruct(YBT h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylu bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysb a u h x z gc_m1 YbF site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz Mx Enter Body Fl Floor Index(or_introl(Ywn bs tx msg fence first x addr Key(proj2(proj2 Index))))Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.
Lemma creation_watch_prefix(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(before_mark gc_m1 YbF,h)=(r,t) ->YaX r ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(Yijj a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r YZc(proj1 YiD6)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YZc in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End Qctl.
Module Qctm.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qee Qcf QsL QjF QyR Qkd Q9f Qan QaJ Qap Qbp QaD QaU QCF Qbn QaN QQ Qa6 Qab Qai Qao QJ Qb8 Qac Qah QcOR Qccx QcOQ QhC QN QG QR9.
Open Scope N_scope.
Import QaR Qaq Qccv.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Import QdX QuA Qctl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import QdX QuA Qctl.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).
Lemma creation_watch_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yj9 YKv(YFs arm)yes=true ->
(forall u,reached YbF en yes u ->forall site f args,arm f=true ->YN site f args ->Yhn yes u Live site f args) ->reached YbF en p s ->evaluate(p,s)=(r,t) ->Yaf r ->Live t \/exists m last,reached YbF en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbF en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgK _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDJ _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(Yijf a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(Yijj a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(Yijf a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma creation_watch_first_cut(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbF h YgO m/\P m/\evaluate(YgO,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiD6))_(reached_root _ _)Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma creation_watch_to_nonce(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yak bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbF h YgO m ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site f args,YND f=true ->YN site f args ->Yhn(before_mark gc_m2 YgO)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiD6 as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgO,m)=(v,y) ->YaX v ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(Yijj a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v YND
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r
YPs M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YPs in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(Yijf a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End Qctm.
Module Qctn.
 
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbI Qbe QU7 Qhe Qb6 Qbbl Qar QT QU Qkd Q9f QcLn QcMe QcLl QcLm Qnm Qlx Qan QaJ Qap Qbp Qaj QaD QgB QaU Quu Qsi QQ QbS Qab Qai Qj0 Qao QJ Qb8 Qac QcRO QcRG Qccy Qccz Qo6 QSr Qny QhC Qjq Qaa QN QkC SiteTracker QG.
Open Scope N_scope.
Import QaR Qaq Qccv.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QdX QuA Qct2 Qctm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Import Qcbv QxJ QSw QdX QuA Qct2 Qctm.
Theorem created_alive_word input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->Y7 en bs tx msg fence first X ->tracked X(YdN start)watch ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yi guestFn_is_account_alive)en(Yi guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yis en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ylf x bs tx msg fence first target(Yca en x _ _ _ _ _ _(Ya4 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Kp Kb))eq_refl(proj1 I)X(Yhg en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun g=>fst g watch)Data)Mid).
Qed.
Lemma creation_alive_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->Yhn(before_mark gc_m2 YgO)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKf input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgF _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhT(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfp w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya4 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
rewrite<-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch
D Site Rp U P Lz Floor Index Addr Cx(Yhg w en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y5Y h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall m,reached YbF h YgO m ->Y9E m ev bs tx msg fence first ca ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site args,YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8X input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YND in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(Yijk X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qctn.
Module Qcto.
 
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
Import Parameters.
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbI QbbZ QbZc QU7 Qhe Qbbv Qb6 Qar QT QU Qkd QcLw QcM3 QcLn QcMe QcLl QcLm Qlx Qan Qcx QaJ Qap QS1 Qbp QaF Qaj QaD QgB QaU Quu Qsi QQ QbS Qa6 Qfb Qab Qai Qbl Qj0 Qaf Qao QJ Qb8 Qac Qccu QxJ QSw Q98 QcRP QcRS Qcd0 QWO QcPT Qny QhD Qby QhC Qfc QnS Qjq Qaa QN QkC SiteTracker QG.
Import QdD Qcz QRL.
Open Scope N_scope.
Import QaR Qaq Qccv QdX QuA Qcr6 Qctj Qctn.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_word X watch main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yak bs tx ->Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->YdR en bs pl rows n bo arr tx log builder msg fence first ->Y7 en bs tx msg fence first X ->tracked X(YdN start)watch ->memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya4 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6D input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfp mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YUH mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YKR e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfp en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Ylf e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
pose proof(Yhg en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(YiFs(fun _ _=>False)input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie X RE watch Track)as Held.
rewrite(f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Sys(Yn _ _ _ _ _ _ Sub Post)U P Tail ltac:(lia)Sx Floor Sponge Key(YnK mid x _ _ _ _ eq_refl Bk)Ixx(Yhg mid x _ _ _ _ _ X eq_refl(proj1(P1 X RE)))Track).
Qed.
Lemma creation_deploy_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YgO s ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y9E s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->Yhn(before_mark gc_m2 YgO)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiKl input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ysb a u s x z gc_m2 YgO site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtS YV7)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgF _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QU7.YnY Yi57)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgaC,YgaG in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y7b s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4y s w ev(Yaa(memory s)ev 168)ca M K0 Ev(conj(Ycg s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YWB en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKh input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5f ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKi q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QU7.YnY extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(Yi guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfp x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya4 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeX x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite<-Bundle.
refine(deploy_word X watch YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(Yhg x en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_nonce_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 a bs tx msg fence first X ->X base len ->YB base len watch ->YdN start watch ->w2n watch+8<=scratchStart ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YbF h ->evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y5Y h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjQ h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->
(forall x,reached YbF h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->Yhn gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(YbF,h)=(r,t) ->Yaf r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in
P t \/exists m last,reached YbF h YcT m/\P m/\evaluate(YcT,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D RA Reg Cell WL Below U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End Qcto.
