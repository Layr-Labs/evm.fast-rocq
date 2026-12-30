From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0010 ProofBatch0002 ProofBatch0021 ProofBatch0003 ProofBatch0044 ProofBatch0005 ProofBatch0067 ProofBatch0009 ProofBatch0006 ProofBatch0020 ProofBatch0028 ProofBatch0023 ProofBatch0011 ProofBatch0040 ProofBatch0060 ProofBatch0069 ProofBatch0071 ProofBatch0047 ProofBatch0055 ProofBatch0057 ProofBatch0056 ProofBatch0037 ProofBatch0059 ProofBatch0068 ProofBatch0038 ProofBatch0007 ProofBatch0039 ProofBatch0058 ProofBatch0026 ProofBatch0032 ProofBatch0004 ProofBatch0008 ProofBatch0001 ProofBatch0054 ProofBatch0051 ProofBatch0025 ProofBatch0072 ProofBatch0029 ProofBatch0014 ProofBatch0013 ProofBatch0046 ProofBatch0036 ProofBatch0035 ProofBatch0024 ProofBatch0018 ProofBatch0150 ProofBatch0079 ProofBatch0073 ProofBatch0152 ProofBatch0063 ProofBatch0081 ProofBatch0034 ProofBatch0161 ProofBatch0155 ProofBatch0052 ProofBatch0041 ProofBatch0154 ProofBatch0156 ProofBatch0158 ProofBatch0095 ProofBatch0120 ProofBatch0119 ProofBatch0112 ProofBatch0153 ProofBatch0157 ProofBatch0159 ProofBatch0160 ProofBatch0043 ProofBatch0015 ProofBatch0017 ProofBatch0042 ProofBatch0019 ProofBatch0022 ProofBatch0045 ProofBatch0065 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0092 ProofBatch0066 ProofBatch0126 ProofBatch0138 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0151 ProofBatch0083 ProofBatch0106 ProofBatch0098 ProofBatch0100 ProofBatch0090 ProofBatch0091 ProofBatch0077 ProofBatch0127 ProofBatch0147 ProofBatch0148 ProofBatch0080 ProofBatch0142 ProofBatch0082 ProofBatch0053 ProofBatch0139 ProofBatch0089 ProofBatch0129 ProofBatch0121 ProofBatch0122 ProofBatch0116 ProofBatch0144 ProofBatch0087 ProofBatch0086 ProofBatch0135 ProofBatch0061 ProofBatch0070 ProofBatch0125 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0137 ProofBatch0115 ProofBatch0114 ProofBatch0085 ProofBatch0075 ProofBatch0134 ProofBatch0062 ProofBatch0140 ProofBatch0118 ProofBatch0141 ProofBatch0130 ProofBatch0113 ProofBatch0111 ProofBatch0049 ProofBatch0117 ProofBatch0050 ProofBatch0128 ProofBatch0105 ProofBatch0096 ProofBatch0101 ProofBatch0102 ProofBatch0097 ProofBatch0109 ProofBatch0064 ProofBatch0103 ProofBatch0124 ProofBatch0131 ProofBatch0149 ProofBatch0104 ProofBatch0136.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia List Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
Module QdVQ.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import Qax Qbj QdVL.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb(YaG mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->forall t,reached b(set_locals ls(dec_clock s))target t ->Post t.
Lemma avoid E p:excludes_site mark allow p=true ->visit E p.
Proof.
intros Off s((M&_) &_)t Path;pose proof(YaU _ _ Good _ _ _ _(proj1 M)Off Path);congruence.
Qed.
Lemma YlCE E f args:allow f=true ->on_call E f args.
Proof.
intros Ok s b ls rt((M&_) &_)En t Path.
pose proof(Yer _ _ Good _ _ _ _ _ _(proj1 M)En Ok)as Off.
pose proof(YaU _ _ Good b(set_locals ls(dec_clock s))_ _(proj1 M)Off Path);congruence.
Qed.
Lemma YlCF E a M b:mark(Seq a b)=false ->excludes_site mark allow a=true ->Triple E a M(fun _=>True) ->visit M b ->visit E(Seq a b).
Proof.
intros N A T B s S t Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)].
- congruence.
- inversion C;subst;[exact(avoid E _ A _ S t Tail)|refine(B _ _ t Tail);match goal with H:evaluate _=(None,_)|-_=>exact(proj1(T _ _ _ S H)eq_refl)end].
Qed.
Lemma YlCG E x sh e p c:mark(Dec x sh e p)=false ->
(forall s v h,Sem E s ->eval s e=Some v ->Yo s h ->Den(locals s)h c v) ->clean x c=true ->visit((x,c)::drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N D Cl Next s S t Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail).
eapply Yk6A;[exact S|exact Cl|intros h H;apply D;[exact S|eassumption|exact H]].
Qed.
Lemma YlCH E f args E1 oc x sh p:mark(DecCall x sh f args p)=false ->on_call E f args ->Calls E f args E1 oc ->fresh_name x oc=true ->visit(bind x oc E1)p ->visit E(DecCall x sh f args p).
Proof.
intros N On Cal Cl Next s S t Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[congruence|].
inversion C;subst.
- eapply On;[exact S|eassumption|exact Tail].
- refine(Next _ _ t Tail).
match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>destruct A as(vs&Args&Look&_);destruct(Cal s vs _ _ _ _ _ S Args Look B)as(En&h&H&Ho&D)end.
eapply Yk6J;eassumption.
Qed.
Lemma YlCI E x sh e p:mark(Dec x sh e p)=false ->visit(drop x E)p ->visit E(Dec x sh e p).
Proof.
intros N Next s S t Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&u&C&Tail)];[congruence|].
inversion C;subst;refine(Next _ _ t Tail);eapply Yk6B;exact S.
Qed.
Lemma YlCJ E I g p J rest:mark(Seq(While g p)rest)=false ->excludes_site mark allow(While g p)=true ->withinb I E=true ->ordinary_with_bytes p=true ->ordinary_with_bytes(While g p)=true ->Triple I p J(fun _=>True) ->withinb I J=true ->visit I rest ->visit E(Seq(While g p)rest).
Proof.
intros N Off A Op Ow Tp B Tr.
refine(YlCF _ _ _ _ N Off _ Tr).
intros s t r S Run.
refine(Yk6F s1 hp rows R out Q records zones d0 I g p _ Op Ow _ s t r(Yk6H s1 hp rows R out Q records zones d0 I E s A S)Run).
intros a z r0 Sa Ra;destruct(Tp a z r0 Sa Ra)as(Nm&Rt).
split;[intros Z;exact(Yk6H s1 hp rows R out Q records zones d0 I J z B(Nm Z))|exact Rt].
Qed.
End Encoding.
End QdVQ.
Module QdVR.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import Qax Qbj QdVL QdVP QdVQ QdJW QdVE QdVH.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB).
Local Abbreviation keys:=(Yi guestFn_htab_keys).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys YlCB).
Lemma follow_seq a b(s t:state 64 F):mapped s ->excludes_site YlC1 YlC2 a=true ->reached(Seq a b)s keys t ->exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(q&u&C&Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(YaU _ _ YlC3 _ _ _ _(proj1 M)A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma YlCK E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->Visit((q,Hi 31)::drop q(drop hl E))rest ->Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(Ya2 _ _ _ _ Rch)as[(Bad&_)|(pp&ss&C&Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>pose proof(Yer _ _ YlC3 _ _ _ _ _ _(proj1 M)A eq_refl)as Off;pose proof(YaU _ _ YlC3 b(set_locals ls(dec_clock s))_ _(proj1 M)Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>destruct A as(vs&Args&Look&_);rename B into Body end.
pose proof(YQ _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1&Run1&Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(YQ _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2&Run2&Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _(YQ _ _ _ _ Run2 Mx)eq_refl Rem2)as(u3&Run3&Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N(Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7W s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez&h&H&Ho&_);pose proof(Yk6J s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as<-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(Yk7O s x b ls _ M Look)as(n& ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yi guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(Yk61 u0 z n v M eq_refl Body)as(w& -> &W9)end.
refine(proj1(Yk7V s1 hp rows R out Q records zones d0 E hl q c k N(Seq(write_end q hl N)panLang.Skip)_(fun _=>True)_ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _(or_introl eq_refl)Sub)eq_refl).
+apply Yk7Z;apply t_skip.
+unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End QdVR.
Module QdVS.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import Qax Qbj QdVL QdVP QdVQ QdJW QdVE QdVH.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB).
Lemma YlCL E x:List.In(x,Reads)E ->VisitCall E(strlit "htab_keys")[Var Local x].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&q&Hq& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;injection Args as<-.
refine(YlCC s _ ls b rt M Look _ u Path).
pose proof(read_ready _ _ _ _ _(proj2(proj2 Rd))p q Hq)as(B32&Row&_).
refine(YlBg s hp q M _ B32).
refine(Yeq s1 s hp q Row(Yk5a s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(Yk53 X Y s1 hp acc rows R out Q parts records zones Rd Wc p q c k Hq Seg)(YiS s1 hp q c k Row Seg)C).
Qed.
Lemma YlCM E x y:List.In(x,Stor)E ->VisitCall E(strlit "sorted_keys32")[Var Local x;Var Local y].
Proof.
intros In s b ls rt S(vs&Args&Look&_)u Path;pose proof S as(En&h&H&Ho);destruct(Ho x _ In)as(xv&Lx& (p&r&Hr& ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx in Args;destruct(FLOOKUP(locals s)y)as[tv|]in Args;[|discriminate Args];injection Args as<-.
refine(YlCD s _ tv ls b rt M Look _ u Path).
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_&_& (B32&Row&_) &_).
refine(YlBg s hp r M _ B32).
refine(Yeq s1 s hp r Row(Yk5a s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a Seg C;exact(kept_region s1 hp R out records zones s c k a En(Yk54 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(YiS s1 hp r c k Row Seg)C).
Qed.
End Encoding.
End QdVS.
Module QdVT.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import QdVR QdVP QdVS QdVQ QdVL.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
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
Local Ltac put_with T:=seq ltac:(eapply(Yk6K s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgZ:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6c].
Local Ltac u256_at:=eapply(Yk74 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7X s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|eapply(Yk7Z s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YPV:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac Ycie k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7J;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(YlCG s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YlCE s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);inside.
Lemma YlCN:visit s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB[(strlit "dst",Dst);(strlit "ad",Acct)](Yi guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(Yk73 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6d]).
eapply(YlCF s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(Yk76 s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(eapply YlCM;known)ltac:(eapply Yk7N;known).
vd plus_nine.
eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);[inside|vt].
eapply(YlCJ s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3 _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply Yk6v;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply Yk6q).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with YgZ. add_width. put_with u256_at. add_width. close. YPV. }
{ inside. }
close. close. YPV. }
{ inside. }
eapply(YlCK s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|vt].
vd ltac:(eapply Yk7b;known).
vb ltac:(eapply YlCL;known)ltac:(eapply Yk7E;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yi guestFn_htab_keys)YlCB YlC1 YlC2 eq_refl YlC3);inside.
Qed.
End Encoding.
End QdVT.
Module QdVU.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Ltac member:=apply Yk64;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with|-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yi f)in change(Yi f)with b.
Import Qax Qbj QdVL.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Variable target:prog 64.
Variable Post:state 64 F->Prop.
Variable mark:prog 64->bool.
Variable allow:funname->bool.
Hypothesis Hit:mark target=true.
Hypothesis Good:List.forallb(YaG mark allow)(functions guestAst)=true.
Definition visit E p:=forall s,Sem E s ->forall t,reached p s target t ->Post t.
Definition on_call E f args:=forall s b ls rt,Sem E s ->QJ.entry_call s f args b ls rt ->forall t,reached b(set_locals ls(dec_clock s))target t ->Post t.
Lemma YlCO E I g p J rest:mark(Seq(While g p)rest)=false ->mark(While g p)=false ->excludes_site mark allow rest=true ->withinb I E=true ->ordinary_with_bytes p=true ->Triple I p J(fun _=>True) ->withinb I J=true ->visit I p ->visit E(Seq(While g p)rest).
Proof.
intros Sn Wn Off A Op Tp B V s S t Rch.
destruct(Ya2 _ _ _ _ Rch)as[(Eq&_)|(q&u&C&Tail)];[congruence|].
inversion C;subst.
2:
{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YQ _ _ _ _ Run(proj1(proj1 S)))as M;pose proof(YaU _ _ Good _ _ _ _(proj1 M)Off Tail);congruence end. }
clear C Rch;rename u into s;apply(Yk6H s1 hp rows R out Q records zones d0 I E s A)in S.
remember(clock s)as fuel eqn:Hf;revert s Hf S Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->S Tail.
pose proof(Yk69 s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya2 _ _ _ _ Tail)as[(Eq&_)|(q&u&C&Rest)];[congruence|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/_|-_=>pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;pose proof(YfT p Op _ _ _ Run)as Fl;destruct Alt as[->| ->];[refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);exact(Yk6H s1 hp rows R out Q records zones d0 I J z B(proj1(Tp _ _ _ Sd Run)eq_refl))|contradiction Fl]end.
Qed.
End Encoding.
End QdVU.
Module QdVV.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import Qbj QdEb QdVT QdVU QdVQ QdVL QdVO QdVN QdVP.
Definition YlCP(f:funname):= (YlC4 f||YlC2 f||bool_decide(f=strlit "sorted_keys32"))%bool.
Lemma YhAl:List.forallb(YaG account_mark YlCP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlCQ {F}(en:state 64 F):=YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).
Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->on_call s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs&Args&Look&_)u Reach;pose proof S as(En&h&H&Ho).
destruct(Ho p _ Ip)as(pv&Lp& (d& -> &Bd));destruct(Ho m _ Im)as(mv&Lm& (f&l& -> &Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as<-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> &Ld&La).
pose proof(Yk6g s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yk5b s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as<- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }
destruct(Ya2 _ _ _ _ Reach)as[(_&Eq)|(q&y&C&Tail)].
- subst u;intros x z v At Run;exact(YlCN X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run).
- let k:=eval hnf in(Yi guestFn_bal_encode_account)in change(Yi guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaU account_mark YlCP YhAl a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
End QdVV.
Module QdVW.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qgt.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QJ QlK QdVM.
Section SiteContracts.
Context {F:Type}(root:prog 64)(start:state 64 F).
Theorem body_ok T n f Sp ps body sh:(forall s,reached root start body s ->specs_ok body s T) ->FLOOKUP Yh f=Some(ps,(body,sh)) ->distinct(map fst ps)=true ->
(forall vs w kx kr,List.map snd ps=List.map(shape_of(a:=64))vs ->Sp vs w kx kr ->goes T n body(entry_env ps vs)w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr) ->spec_ok root start f Sp.
Proof.
intros Ts D Nd H ps' body' sh' D' s w vs kx kr At M W L Sh S0 r t k E Nt K.
rewrite D in D';injection D' as<- <- <-.
assert(En:env_is s(entry_env ps vs)).
{ intros x v u A U;enough(Q:FLOOKUP(locals s)x=Some v)by congruence;rewrite L;apply list_env;[|exact A];unfold entry_env;rewrite zip_names;[exact Nd|].
rewrite length_map;pose proof(f_equal(@length _)Sh)as Q;rewrite !length_map in Q;exact Q. }
pose proof(goes_sound body s T n(Ts s At)body s _ w 0 _ _ _ _(reached_root _ _)M En W(H vs w kx kr Sh S0)r t k E Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;destruct Out as(l&w' &_&_&Q);exact Q.
Qed.
Theorem goes_work T d p(s:state 64 F)l n:specs_ok root start T ->reached root start p s ->mapped s ->env_is s l ->
(forall w,YNn s w ->goes T d p l w 0(fun k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n) (fun _ _ k=>k<=n)) ->QcT.YbM s p n.
Proof.
intros Ts At M E H r t k Run Nt K.
pose proof(goes_sound root start T d Ts p s l _ 0 _ _ _ _ At M E(YJf F s) (H _(YJf F s))r t k Run Nt K)as Out;rewrite N.add_0_l in Out.
destruct r as[[]|];cbn[outcome]in Out;try exact Out;try contradiction;[destruct Out as(l' &w' &_&_&Q)|destruct Out as(w' &_&Q)|destruct Out as(l' &w' &_&_&Q)];exact Q.
Qed.
End SiteContracts.
End QdVW.
Module QdVX.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdJ0 QdLq.
Import finite_map alist.
Import QdLj QdLl QdLr QdJW Qad Q4J.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Import QdOx QdVO.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_cap ->kx k) /\forall v w' k,account_out(YGf vs)v k ->kr v w' k.
Definition account_turn:N:=9000010000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::QdOx.count_table.
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with|- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota| |- YkzK _ _ _ _=>unfold YkzK;cbv beta iota end.
Ltac wstep::=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with|- _/\ _=>split end].
Ltac lwalk::=repeat first[third|match goal with|- YkrK _ _ _ _=>unfold YkrK;cbv beta iota| |- account_spec _ _ _ _=>unfold account_spec;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w k) ->goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 w0 a0=>w0=w/\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgZ w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
inside(YgZ w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> &j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrF _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:YkrJ _ _ _|- _=>destruct R as[R|R];[exfalso;lia|apply YkrE in R;pose proof(YkrD _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs)w' k) ->w2n j0=0 ->goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::Ysi va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::Ysi va vt vr vi vc vs/\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j&total' & -> &In&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
pose proof(YkrM _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in*;lia|split;intro G].
+destruct(QdLf.signed_true j _ ltac:(unfold rows_cap,half in*;lia)G)as[G1 G2].
assert(Ei:=Y6y j ltac:(unfold rows_cap,half in*;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in*;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w|- _=>rewrite YkrO in R;pose proof(YkrL _ _ In ltac:(unfold rows_cap in*;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in*;lia]].
+apply Hn;unfold after,rows_cap in*;lia.
Qed.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YxC ->a<=h ->
(forall k,k<=h+Yyh*(YxC+1) ->kx k) ->
(forall i total' w' k,k<=h+10+Yyh*YxC ->kn((strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::Ysi(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=YxC/\a0<=h+Yyh*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold YxC;split;lia].
- intros l0 w2 a0(i&total' & -> &Ir&Co);unfold count_table,QdOx.count_table,list_table,Ysi;reduce.
split;[apply Hx;unfold after,Yyh,YxC,rows_cap in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold YxC,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YxC)by lia.
assert(Ei:=Y6y i ltac:(unfold YxC,rows_cap,half in*;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,YxC,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,Yyh,YxC,rows_cap,get_price in*;lia|]end.
intros j t2 k9 Ck;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,YxC,rows_cap,get_price in*;lia].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,Yyh,YxC,rows_cap,get_price in*;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,Yyh,YxC,rows_cap,get_price in*;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,Yyh,get_price,YxC,rows_cap in*;split;lia].
+apply Hn;unfold after,Yyh,YxC,rows_cap in*;lia.
Qed.
Definition few_encode_cap:N:=account_turn*YxC+account_rate*(YcR+100)+2*account_cap.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YxC ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->goes count_table(Nat.add 60 n) (list_loop 3) (Y5q p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i p:word 64,l0=Y5q p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs/\w2n i<=YxC/\
(p=p0 \/w2n p0<=w2n p<=YcR+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold YxC;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i&p& -> &Ir&Pp&Co);unfold count_table,QdOx.count_table,list_table,Y5q,Ysi;reduce.
assert(Gap:w2n p-w2n p0<=YcR+50)by(destruct Pp as[->|?];lia).
assert(Turn:account_turn*w2n i<=account_turn*YxC)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QdLf.signed_true i _ ltac:(unfold YxC,rows_cap,half in*;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YxC)by lia.
assert(Ei:=Y6y i ltac:(unfold YxC,rows_cap,half in*;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _|- _=>unfold account_out,YGf in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcR in*;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcR in*;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcR in*;destruct Pp as[->|?];lia.
+apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+Yyh*(YxC+1)+2*far_sort_cost+10*YX2.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,far_sort_cost,Yyh,YxC,rows_cap,get_price,YX2,account_turn,account_cap,account_base,account_rate,slot_rate,YcR in*;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgZ w(t+n2w 24)%w)<=YxC) ->
(forall k,k<=few_tail_cap ->kx k) ->goes count_table 150 YJD[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,QdOx.count_table,list_table;rewrite far_sort_literal.
cbv beta iota zeta delta[YJD guestFn_build_block_access_list_rlp Yi panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgZ ?v a=YgZ w a,B:forall x,YgP x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>assert(Few:w2n(YgZ v(t+n2w 24)%w)<=YxC)by(rewrite A;apply Count;rewrite<-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with|- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold Y5q,Ysi,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.
Eval vm_compute in few_tail_cap.
End QdVX.
Module QdVY.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdEM QdEc QJi Qag QJ QdEO.
Import Qw9 Qyn Qzi QdIy QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdLr Q4J Qsz QoP QbR Qat QaE QcS.
Local Opaque source_work.
Local Abbreviation YbM:=(QcT.YbM).
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Import Qdh QzZ QcC Qgh QdJW QdLe QdLs QdOx.
Local Definition sourceBase:N:=2701131776.
Import QdOy QdVN QdVW QdVO QdVX.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,reached YJD s(Yi guestFn_bal_encode_account)en ->YlC6(Yi guestFn_bal_encode_account)en(Yi guestFn_htab_keys)local_rows.
Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")QdVX.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->QdVM.specs_ok YJD s count_table.
Proof. intros A;refine(QdVM.specs_cons _ _ _ _ _(Accounts s A)_).
exact(QdVM.YlC5 _ _ _(QdOx.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YUx s tab(YCT 24)) ->YbM s YJD few_tail_cap.
Proof.
intros Cap M(tab&Name&pos&Slot&Le);rewrite YkzI in Le.
destruct(YkPJ F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs&L&En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QdVW.goes_work YJD s count_table 150 YJD s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm&Wg);destruct Slot as(_&Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite<-Wg,Name in G;injection G as<-.
unfold YgZ;rewrite<-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->YrB X en hp acc rows R out Q ->YDj X Y en hp acc rows R Q parts records zones ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->Yj en bs 8=Word(Yx r8) ->Yj en bs 24=Word(Yx r24) ->YaB en hp r8 ->YaB en hp r24 ->Yau r8=20 ->Yau r24=52 ->
(forall b n,YZ r8 b n ->X b n/\Y b n) ->(forall b n,YZ r24 b n ->X b n/\Y b n) ->Yj en(Yx r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yx r24)24=Word c24 ->w2n c24<=scan_limit ->YbM en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QdEd.Yk7x in*;unfold QdEd.first_part in*.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply YkrY.
apply Y1d;intros sr E1.
pose proof(QdEd.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yx r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QdEd.one_shape _ _ _ E1)))as At1.
apply Y1d;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QdEd.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yx r24)24)=ValWord c24);refine(Yk6Y _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y1d;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as<-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in*.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YWe X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yx r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply YsL;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(Yk7u X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_&_&CBs&_).
pose proof(Yar _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QdEd.Yk7w in*;apply Y1d;intros ar E5.
pose proof(QdEd.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx&_).
change(w2n(n2w 88:word 64))with 88 in*;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yx r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QdEd.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yx r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YZ r8(Yx r8)88)by(unfold YZ,YJ8,YtA;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YB.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx&_).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in*.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YWe X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yx r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yx r8)24=Word c8)by exact Head.
clearbody s5;apply YsL;[apply YkrX|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply YsL;[apply YkrX|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YHm _ _ _ _ A6)as(c6&E6& ->);destruct(YHm _ _ _ _ A7)as(c7&E7& ->).
pose proof(Yk6Y _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as<-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in*.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YWe X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yx r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply YsL;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(Yk7v X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite YkrW;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(YkzN X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.
End Priced.
Eval vm_compute in few_scanned_cap.
End QdVY.
Module QdVZ.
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
Import QN QT QU Qc5 QgA QZ QaL QaY QaB Qay QaG Qri Qbb QbJ Q6a QcJ QfN Qa0 Q4L QY Qak QcX QRm QdS Qag Qae Qad QaP Qaq Qf7 QF4 QtX QatU QWg QWX QXC Qawf QsX QW3.
Import alignment.
Import Qas Qcp QtF Q7e QI9 Q0a Qkt Ql5 QeQ Qfh Qa3 QIE QgZ QjQ.
Import Qf7 QsX QTj Qwa QF4 QtX Qzm Qeo Qbc Q4i QatP Qat1 QbQ Qgh Qiv Qfp Qdy QmF QnH Qlh Qdi QfU QBM QdO QaH QarL Qaf QbN QG QgO Qjf QCg Q1f Qawd.
Import QiN.
Import QN QT QU QY QZ Qad QQ Qae Qac QaG QaL QaY Qaw QaB Qfv Qhv QJ QaP Qaq Qb3 QuP QXA QGA QcQ QYq Qqh QcC Qri QWg Qawe QW3 QWX Q0j.
Import SourceSemantics.
Import extra.
Import QiN QcJ QGA Qhv QaB Qri QXA QuP.
Import Qfp Qawi Qoy Qip Qdk QaS Qp2 QtF.
Import Q8n.
Import Qat QaE Qxa QnU QeP QbM Ql2 QgQ Qg1 QaC Qos Qa5 Qap QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qef Qph Qy3 QLC QOa QaZ Qec QaAi QaB7 Qy5 Qk0 Q3w QaBB Q4Y QjY Qlu Q3d QaB6 QyL QcT Qpm QfF QaCb Q1a Qx4 Q3n QJC Q27 Qjl Q4t QK3 Q4f Q56 Q57 Q7l QLU Q2e Qmc QZV QZQ QaCM Qnb Qlm QaC6 QaCQ Q6n QKb QaBs Q58 QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QTC QabH QaCc QabI Q8j Qs6 QaBS QabG QabJ QTQ QPu QuW Qou QSs QRW QSF Qv2 QSG QyO QLR Qgj QeW QPK QSp QTa Qs1 QSH QTI QaI QTB QgH QaA Qa9 QQL QT6 QTp QCG Qab4 QXt Qab5 QabC QabD QabK QaCd QaCh Qaa1 QYN QabL QabM QaBo Q8R QwP QAQ QOB QZv Q4I QXm QCD QabN QfV Qme Qawj Qawc QaC8 QaCF QJk QMB QaCK QaCL QRf QaCf QX4 Qawb QabO QawY QWT QWU QUi QXl QXx QXu Qo0 QD0 QX7 Qbh Q9u QawX Qaxd QcC QaQ.
Import Qah QcD QaO QbI Qfs QdR Qdd Qbf Qc1 Qlj Qai QbE QgM QfZ Qck Qaa QlG QmD QmE QlI Qiw Qjm Qdn QiU QhS QmC Ql6 QmK Qg8 QkH Ql1 QmM QmN Qma QdB Qnt Qol Qws Qbm QlD QvQ Qsb QfS Qaxe QQe.
Import Qpr.
Import Q7Y QaEd QaE5 QKc QBN.
Import Base.
Import Qlk QjU QsU QMh QQi QVB QVQ QSe Qdq Qfc QarM QaV QcV QSu QVa QUA QWf QYs QaDh QQp QOV QnO QfI Qfw Qew Qax QaE1 Qao Qcl QGn QPf QaX QbC Qaxf QBN Qpr Qaxe.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qaxg Qab QsL Q1K QeE QA6 QbX Qbt ProtectedGlobal.
Import QdP Qaqj Qam QcH Qa2b QaE2 Q3x QaE3 QaER QqF QaES Qa0L QaET QbB QrI Qaxd.
Import Qtl Qa4 QmJ QjL Qhm QZB QZP Qbr QyE Qe8 QaN QaK QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw Qew QgV.
Import Qaxi QdH.
Import list.
Import Qaxj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QauX QkB QzZ Qhz Qdh QG Qfc Qas Qzn QdW Qb6T Qb6S Qb6c Qyc Qjs QQ Qfw QeE.
Import QdAp Qaxk QdAk QdAl QdAm QdAn Qd0 QaC Qvl QxG Qma QdB Qjw Qaxh QarU QdAo QdEM.
Import Qqh QuP QGA QrI Qoh QdEN QpA QwL QBN QC8 QtX Qf7 QF4 QiN QXC QWg QW3 QWX Qpr QQe Qaq.
Import QdEP QdEQ QdER QdET QgG Ql3 Qds Qaw QaO.
Import QdEU QdEV Qac Qou Qih Qa7h Qgh QcC Qfh Qh0 Qad Qae.
Import QdEW QPU QXf Qhv QgG.
Import QdEX Qmb.
Import QdEY QdEZ.
Import QdEa Qcn QbL Qco Qax Qfl QfE QT.
Import QdEb QdVT QdVU QdVQ QdVL QdVN QdVP QdEc QdVV QdVY.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YAx).
Hypothesis Rd:YrB X s1 hp acc rows R out Q.
Hypothesis Wc:YDj X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).
Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yk65 s1 R records).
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
Local Ltac put_with T:=seq ltac:(eapply(Yk6K s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgZ:=eapply(Yk72 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yk6c].
Local Ltac u256_at:=eapply(Yk74 s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(Yk7X s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Yk7Q;discriminate|eapply(Yk7Z s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac YPV:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac Ycie k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply Yk7J;known).
Local Ltac add_step:=add_width.
Local Ltac vt:=lazymatch goal with|-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YlCH s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YlCE s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);inside.
Local Ltac vsq T:=eapply(YlCF s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Yk79;first[apply Yk6d|known]).
vb ltac:(vi)ltac:(eapply Yk7G;known).
vsq ltac:(eapply t_call;eapply Yk7L;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YlCI s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlCJ s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6x;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply Yk6s).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(Yk6I s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(Yk6I s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
YPV. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. YPV. }
{ inside. }
YPV. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk79;first[apply Yk7R|known]).
eapply(YlCG s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(YlCO s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply Yk6x;known).
bind_with ltac:(eapply(Yk7m X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. YPV. }
{ inside. }
vb ltac:(vi)ltac:(eapply Yk6x;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(Yk7m X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yi guestFn_bal_encode_account)YlCQ account_mark YlC4 eq_refl YXn);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M&_& (hp&rows&Q&parts&records&zones&_&Rd&Wc) &_).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(Yk5c X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_&_&_&_&_&H&_&_);exact H|intros x c[]]].
Qed.
End QdVZ.
Module QdVa.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdVO.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcR+60 ->w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcR+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcR+100 ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp/\w2n r+9<=w2n cs<=YcR+100/\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcR in*;lia|rewrite Hc,N.sub_diag;lia]].
- intros l0 w2 a0(j&cs&w1& -> &Fc&Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcR in*;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_|- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVa.
Module QdVb.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdVO QdVa.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp/\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold slots_env,encode_table;rewrite far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcR in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with|- sort_need _=>exact(eq_refl:(0?=40)=Lt)end).
all:idtac "left".
all:norm.
refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+4860000000000000)_ _ _ _ _).
*sums;unfold YcR in*;lia.
*sums;reflexivity.
*numerals;lia.
*intros k9 Hk;apply Hp;numerals;lia.
*idtac "after items";match goal with|- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcR+41)by(sums;unfold YcR in*;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVb.
Module QdVc.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdVO QdVa QdVb.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Local Opaque YsN YZx.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=2000000000200.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1) ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp/\w2n kept<=w2n i<=read_limit/\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i&kept& -> & (Ki&Ic) &Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in*;lia|split;intro G].
+change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in*;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,get_price,read_limit in*;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in*;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in*;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,get_price in*;split;lia].
+apply Hn;[lia|unfold after,read_rate,read_limit in*;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp/\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcR in*;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+wwalk.
all:rewrite ?be_steps_32 in*.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcR in*;lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcR+31 ->w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcR+200) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcR+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(Yfm(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcR+50/\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcR in*;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i&q&w1& -> &Fc&Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcR in*;lia|split;intro G].
+wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVc.
Module QdVd.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdVO QdVa QdVb QdVc.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Ltac needs:=match goal with|- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in*;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcR ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcR+9 ->inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcR+9.
Proof.
intros ->D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcR in*;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcR in*;lia)In)as(El&Et&Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcR in*;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E&T);apply Hr;unfold account_out;rewrite E in*.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcR,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9|- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YkPO p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qgt.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YkPO];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_|- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64|- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcR+9|- goes _ _ _ _ _ ?a0 _ _ _ _=>assert(HP:w2n st9+1<=w2n np<=YcR+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with|- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with|Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end|Seq _ q=>after_loops n q|Dec _ _ _ q=>after_loops n q|DecCall _ _ _ _ q=>after_loops n q|_=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 5(Yi guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 2(Yi guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yi panLang.body]in(after_loops 1(Yi guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->w2n p+9<=w2n q<=YcR+50 ->a<=7160000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcR+9|- _=>let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in*end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->w2n p+9<=w2n q<=YcR+50 ->a<=7131000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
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
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdVd.
Module QdVe.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdVO QdVa QdVb QdVc QdVd.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Local Abbreviation spec_ok F:=(@Qgt.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:w2n(d+n2w 9)%w<YcR ->w2n(d+n2w 9)%w+1<=w2n p<=YcR+9 ->a<=7070000000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in*.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world|- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_cap ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->goes encode_table 200(Yi guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in*.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in*.
match goal with P:YPe _ _|- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>assert(Fp:w2n st9<YcR/\w2n st9+1<=w2n p<=YcR+31)by(plain;split;[assumption|rewrite cursor_add by(unfold YcR in*;lia);lia]);assert(Ha:a<=10000000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt&Pt)Ha.
refine(slots_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 30000000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in*;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=7070000000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in*;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdVe.
Module QdVf.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ Qh0 QoQ Qgt QlK Qw9 Qyn Qzi Qnx QbM QbR QdIy QjZ QdLf QdLg QwV QdLh QdLi QdLj QdLk QdLl QdJ0 QdLq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work Yvy.
Import QdLr QdVO QdVe QdVX QdVN QdVW QdVY QdLs.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->QdVM.spec_ok YJD s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QdVW.body_ok YJD s encode_table 200 _ _ _(Yi guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(Cap u R))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdVf.
Module QdVg.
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
Import QcT Qa1 Qgu QU QcL QT QN QQ QbR Qh0 QoQ Qgt QlK QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim QJu QJB QdJW QdLe Qat QaE QJ QcS QaQ Q4J Qfh Ql7 Qa9 QaH Qas QaI QMV QaD Qip Qaw QY QdAl QdAp QdFD QdLr QdLs Qca QdAm QdEe Qcj QV0 Qae Qav Qbd.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yi guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbM:=(QcT.YbM).
Import QdOy.
 
Import QdVZ QdVf QdVY.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbM s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y1d _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->YbR caller bo arr pl rows n bs cell ->YkAn caller bs low arr ->YbM(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in*.
destruct(YkrB caller bo arr pl rows n bs cell Mc Cat)as(Counts&_).
pose proof Cat as((Gb&Lp&Pb&_) &_& (hq&lg&buf&items&rq&Hq&_&_&_&_&_&All& (Fresh&_) &_) &_).
destruct Ready as(hr&acc&grows&R&out&Q&parts&records&zones&X&Y&Hr&Rd&Wc&Xb&Xl&Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaF]) ->exists r,YaR caller bs row r/\YaB caller hq r/\forall b m,YZ r b m ->X b m/\Y b m).
{ intros row In;destruct(Yk7z caller bs items row All In)as(r&Ir&Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaQ caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaF]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaF]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8& (S8&B8&_) &I8&X8);destruct(Item _ In24)as(r24& (S24&B24&_) &I24&X24).
destruct(Counts _ In8)as(t8&T8&c8&K8&L8);destruct(Counts _ In24)as(t24&T24&c24&K24&L24).
assert(E8:t8=Qas.Yx r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qas.Yx r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YQv X caller en hq acc grows R out Q eq_refl Rd).
- exact(Yjmr X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=880544102319097797163120296.
Lemma few_list_checked:few_scanned_cap=few_list_literal/\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val&Dead).
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _ YcZ(Yav _ _ Ykob Yfy)))).
intros input ctxt s0 k(D& (_&Sites&_) &Arch&Meter&Runs&_)en r t j At Me E Good Work.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ya7 in Work;exact(N.le_trans _ _ _(Ykoa _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs&Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YkrC start en(proj1 M)At)as(caller&args&ls&rt&Enter&En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QdGP.YkFJ input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo&arr&pl&rows&n&cell&Cat&_).
pose proof Cat as(_& (i&hj&key&lg&owner&tab&_&_&Jy&_&_&_&LogBo&BoArr& (Bo&_&_&Fd) &_) &_).
set(low:=n2w(w2n lg+YJ):word 64).
assert(Lw:w2n low=w2n lg+YJ)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yae _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QdVg.
Module QdVh.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIb Qyt QmX Qke QhT QcJA QcJF QdMJ QdMu QdMx QdOi QdMt QdOv QdOw QdOz QdPP QdPm QAN QTz QpJ FrameIterationWork QJ Qek Qel Qe4 Qim.
Open Scope N_scope.
Import QyN QdPn QdPw QdQ3 QdQ9 Qzr QdQt QZy Q2c QdRO QKq QdRt QdLJ QdLE QdLI QdMI QdRu QLQ QdS3 QL0.
Import QdVD QdVH QdVK QdVg.
Definition YlCR:=replaced union_phases AccessCheck YlBx.
Lemma YlCS:YJJ YlCR.
Proof. exact(YC5 _ _ _ union_phases_ok YlC0). Qed.
Definition YlCT:=replaced YlCR AccessList QdVg.few_list_literal.
Lemma YlCU:YJJ YlCT.
Proof. exact(YC5 _ _ _ YlCS QdVg.access_list_few). Qed.
Definition union_quote:=QcJA.clock_quote(YhxB(Yhv0 YlCT)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YV2 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl5Q _ YlCU). Qed.
Print lowered_bound.
Eval vm_compute in(Yhv0 YlCT,QdVg.few_list_literal).
End QdVh.
Module QdVi.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0.
Definition cache_cost:=Eval vm_compute in price_of refreshed guestFn_cache_get_root.
Definition cached:=(strlit "cache_get_root",cache_cost)::refreshed.
Lemma cached_prices_ok:Y2Z cached.
Proof.
refine(YkXx refreshed account_prices_ok[(strlit "cache_get_root",cache_cost)]_);vm_compute;reflexivity.
Qed.
Definition YlCV:N:=Eval vm_compute in match Yl5U table_limit QLj.set_price(over cached)YUT with Some n=>n|None=>0 end.
Lemma YlCW:Yl5U table_limit QLj.set_price(over cached)YUT=Some YlCV/\dead_cost replay<=YlCV.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Local Opaque Yl5U QLj.set_price over YUT YlCV cached.
Theorem YlCX:phase_ok StateRoot YlCV.
Proof.
refine(YbT _ _ _(Yav _ _ Ykoc(Yav _ _ cached_prices_ok(Yav _ _ YkeR(funded_mpt _ Yl5V))))).
intros input ctxt s0 k(Counts&Env&Bw&Fund)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ya7 in Work;exact(N.le_trans _ _ _(Ykoa _ _ en j Z Work)(proj2 YlCW)).
- refine(funded_root_paid replay en table_limit QLj.set_price YUT(over cached)_(Counts en At _)_ _ _ _(proj1 YlCW)en r t j(reached_root _ _)M E Good Work).
+reflexivity.
+lia.
+intros f ps p sh n D Q s1 r1 t1 i As;exact(Env f ps p sh n D Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+intros s1 As;exact(Fund s1(Yn _ _ _ _ _ _ At As)).
Qed.
Print YlCV.
End QdVi.
Module QdVj.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QcIb Qyt QmX Qke QhT QcJA QcJF QdMJ QdMu QdMx QdOi QdMt QdOv QdOw QdOz QdPP QdPm QAN QTz QpJ FrameIterationWork QJ Qek Qel Qe4 Qim.
Open Scope N_scope.
Import QyN QdPn QdPw QdQ3 QdQ9 Qzr QdQt QZy Q2c QdRO QKq QdRt QdLJ QdLE QdLI QdMI QdRu QLQ QdS3 QL0.
Import QdVD QdVH QdVK QdVg QdVh QdVi.
Definition YlCY:=replaced YlCT StateRoot YlCV.
Lemma YlCZ:YJJ YlCY.
Proof. exact(YC5 _ _ _ YlCU YlCX). Qed.
Definition union_quote:=QcJA.clock_quote(YhxB(Yhv0 YlCY)).
Definition lowered_bound:N:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YV2 baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;exact(Yl5Q _ YlCZ). Qed.
Print lowered_bound.
Eval vm_compute in(Yhv0 YlCY,YlCV).
End QdVj.
Module QdVk.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QdJo QnX QdJl Qa6h Qa6q.
 
Definition lean_rate:N:=300000000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YA1 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YG5 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yc7 Yht)sharp_rows.
Definition curves:rows_fun:=known YH1 YJv.
Definition digits:rows_fun:=least base_rows(known(fst QdJx.sharp_state) (snd QdJx.sharp_state)).
Local Abbreviation grown T p:=(grow lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yi guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(grow_ok lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yh f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n) ->YdS lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yh f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdS lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479911.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydi:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydi:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfY(grown base_rows(Yi guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfY(grown base_rows(Yi guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfY(grown base_rows(Yi guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YfY(grown base_rows(Yi guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YfY(grown curves(Yi guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YfY(grown curves(Yi guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YfY(grown curves(Yi guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfY(grown digits(Yi guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490318.
Lemma new_computed:YfY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yh(strlit "pre_alt_bn128_pairing_check")=Some([],(Yi guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yi guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yh(strlit "pre_ecrecover")=Some([],(Yi guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yh(strlit "pre_sha256")=Some([],(Yi guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yh(strlit "pre_ripemd160")=Some([],(Yi guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yh(strlit "pre_p256verify")=Some([],(Yi guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yh(strlit "pre_bls_g1_msm")=Some([],(Yi guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yh(strlit "pre_bls_g2_msm")=Some([],(Yi guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yh(strlit "pre_bls_pairing")=Some([],(Yi guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yh(strlit "pre_modexp")=Some([],(Yi guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque grow walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylv root start Yht Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YH1 YJv YUM YWm)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F QdJx.sharp_state).
{ unfold QdJx.sharp_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarS F)|constructor;[exact(QdJx.mod_row_fine F)|constructor]]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdS lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygv _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygv _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygv _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygv _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygv _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygv _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygv _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygv _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdS lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb3 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
 
Definition pairs_funded:Prop:=forall s,reached root start Yn3 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb3 lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygv _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YHn lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdVk.
Module QdVl.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QUF QWF QwZ Qek Qel QBR QdTn QBj QCv QSj QdVk.
Local Opaque evaluate Yh guestAst evaluate_decls Yk9 Yc7 walk.
Lemma pre_entry {F} root(start:state 64 F)n:Yb3 lean_rate root start run_body n ->YdS lean_rate root start(YhP n).
Proof.
intros P ps body sh D s vs R M H _ _ _.
assert(E:body=run_body)by exact(f_equal body_of(eq_trans(eq_sym D)QGI.run_decl)). subst body.
exact(P s R M H).
Qed.
Lemma funded_check:YfY(Yk9[YhP pre_new]lean_rate Ypw[84;85;240;245]YNX)Yl8r=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem done_rate:YoP Yht ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)lean_rate Yl8r).
Proof.
intro G;refine(YbT _ _ _(Yav _ _ G(Yav _ _ YES done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))]. }
exact(proj2(Yl8p YU s[YhP pre_new]lean_rate Ypw[84;85;240;245]YNX Yl8r
Gm(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _))
(Ygv _ _ funded_check)s t j(reached_root _ _)M Heap E W)).
Qed.
End QdVl.
Module QdVm.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdVk.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea witness_rate root start(QkE.Ycn hot_layers) ->List.Forall(YdS lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QdVl QUF QBR.
Definition split_rows price m:=Yii lean_rate(known m sharp_rows)YgN 200 YTp(hot_rows++Yl8o lean_rate m[YhP price]).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YA1 root start f args out) ->List.Forall(YdS lean_rate root start)R ->YFG lean_rate m R split_all=Some n ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl6T s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YRa(YT2 lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YT2 in Q.
destruct(walk_ok lean_rate _ YgN R root start A(YmH root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote price:=let m:=Yc7 Ypw in YFG lean_rate m(split_rows price m)split_all.
 
Definition done_flat:N:=Eval vm_compute in match dispatch_quote pre_new with Some n=>n|None=>0 end.
Definition done_select:N:=Eval vm_compute in match paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX with Some n=>n|None=>0 end.
Print done_select.
Lemma done_checked:dispatch_quote pre_new=Some done_flat.
Proof. vm_compute;reflexivity. Qed.
Lemma done_select_ok:paid_quote(YaW(Yc7 Ypw)) [(dispatch_name,done_flat)]YfX=Some done_select.
Proof. vm_compute;reflexivity. Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:YdS lean_rate root start(YhP price) ->
(let m:=Yc7 gs in YFG lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(YbU root start)gs ->Yea witness_rate root start(QkE.Ycn hot_layers) ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)q.
Proof.
intros Pre Check G E.
refine(split_cost root start _ _ _(Ylv _ _ _ G)_ Check).
unfold split_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|].
unfold Yl8o;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor;[exact Pre|constructor]].
Qed.
Definition exit_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 Y3c[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)YgN(exit_rows m)200[]Ybu.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Import QdTn.
Definition done_exit:=2+(1+(28+revert_exit_flat)).
Definition finished_rounds price:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff lean_rate s YU price).
Theorem finished_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->finished_rounds done_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _(Yav _ _ Given done_pairs_hold) (Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea witness_rate YU s(QkE.Ycn hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,done_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw pre_new done_flat(QdVl.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(28+revert_exit_flat))eq_refl _).
refine(Yl62 _ s done_select revert_exit_flat _(proj1 M)M H _(N.le_refl _)_ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P done_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdVm.
Module QdVn.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk.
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
Import Qbb Qy2 QT Qaw QU QZ Qay Qap QaC QN QQ Qdr Qak QaG QaL Qbc Qat QaE QhK QaY QaH QY Qa5 QpY QeU QDO QDT QxO QcY QhN Qbk QeP Qmf QcS QaJ Qvo QcJ Qde Qac QbJ QbZ Qxp Qa0.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh QeO Qqk QOU QU QaC QbZ Qde Qxp Qa0 QB5 QZ7 Qlq QC4 Q0g QZU QPj QDF QDS QSj QAN QBC Q07 Q0R QBj QZz QVd Q08 Q09 QdVk.
Open Scope N_scope.
Local Opaque walk known Yc7 YgN.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->Yb3 witness_rate root start p n ->Yb3 lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YgT p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Yea witness_rate root start(QkE.Ycn hot_layers) ->List.Forall(YdS lean_rate root start)hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yh(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 YTp(hot_rows++Ykka lean_rate m).
Lemma split_cost {F} root(start:state 64 F)m R n:
(forall f args out,known m sharp_rows f args=Some out ->YA1 root start f args out) ->List.Forall(YdS lean_rate root start)R ->YFG lean_rate m R split_all=Some n ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)n.
Proof.
intros A B C s Site M H r t k Run Nt W.
destruct(Yl6T s(strlit "op")split_all eq_refl)as(a&Ia&Kn).
destruct(YRa(YT2 lean_rate m R)split_all n a C Ia)as(j&Q&Le).
unfold YT2 in Q.
destruct(walk_ok lean_rate _ YgN R root start A(YmH root start)B 200%nat _ _ _ s Q Site M H Kn r t k Run Nt W)as(Pay&Out).
split;[lia|exact Out].
Qed.
Definition dispatch_quote:=let m:=Yc7 Ypw in YFG lean_rate m(split_rows m)split_all.
 
Definition mark_flat:N:=Eval vm_compute in match dispatch_quote with Some n=>n|None=>0 end.
Print mark_flat.
Lemma mark_checked:dispatch_quote=Some mark_flat.
Proof. vm_cast_no_check(eq_refl(Some mark_flat)). Qed.
Theorem marked_dispatch {F} root(start:state 64 F)gs q:
(let m:=Yc7 gs in YFG lean_rate m(split_rows m)split_all=Some q) ->List.Forall(YbU root start)gs ->Yea witness_rate root start(QkE.Ycn hot_layers) ->Yb3 lean_rate root start(Yi guestFn_op_dispatch)q.
Proof.
intros Check G E.
refine(split_cost root start _ _ _(Ylv _ _ _ G)_ Check).
unfold split_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|].
apply List.Forall_app;split;[exact(hot_valid _ _ E)|exact(Ykkc _ _ _ _ G)].
Qed.
Definition exit_rows m:=Yii lean_rate(known m sharp_rows)YgN 200 Y3c[].
Definition exit_cost m:=walk lean_rate(known m sharp_rows)YgN(exit_rows m)200[]Ybu.
Definition lower_given:=List.app restore_given[(strlit "destroy_storage",YmW)].
Lemma revert_exit_checked:YfY(exit_cost(Yc7 lower_given))revert_exit_flat=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque normal_quote_using Yc7 YaW Ybu walk known YgN.
Lemma revert_exit_paid {F} root(start:state 64 F):List.Forall(YbU root start)lower_given ->Yb3 lean_rate root start Ybu revert_exit_flat.
Proof.
intros G s At M H.
refine(walk_ok lean_rate _ YgN _ root start(Ylv _ _ _ G)
(YmH root start)_ 200%nat _[]_ s(Ygv _ _ revert_exit_checked)At M H _).
- unfold exit_rows;apply Ysc;[exact(Ylv _ _ _ G)|apply YmH|constructor].
- intros x a v A;discriminate A.
Qed.
Definition revert_exit:=2+(1+(mark_select+5)).
Theorem revert_dear:YtU YU(Yi guestFn_destroy_storage)YmW ->YoP Yht ->YF9 lean_rate YU revert_exit.
Proof.
intros Sm Given;refine(YbT _ _ _(Yav _ _(Yav _ _ Given(Yav _ _ Sm scratch_inside_rounds)) (Yav _ _ hot_environment(Yav _ _ Yl6H undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(YbU YU s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Yea witness_rate YU s(QkE.Ycn hot_layers)).
{ intros f ps body rt n D Q;exact(Ylh _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Yea lean_rate YU s(QkE.Ycn[(dispatch_name,mark_flat)])).
{ apply YHG.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite Yke1 in D;injection D as _<- _;exact(marked_dispatch _ _ Ypw mark_flat mark_checked Gm B). }
pose proof(YOl _ _ _ Gm)as Env.
assert(GU:List.Forall(YbU YU s)scratch_given).
{ apply List.Forall_app;split;[exact G|constructor;[|constructor]].
refine(YgH _ _ "htab_union_into" _ _ _(Union s At));vm_compute;reflexivity. }
assert(G2:List.Forall(YbU YU s)new_given).
{ constructor;[|exact G].
refine(YgH _ _ "incorporate_child_on_success" YYa scratch_merge_flat _(scratch_merge_reached _ _ GU(Logs s At))).
vm_compute;reflexivity. }
assert(G3:List.Forall(YbU YU s)restore_given).
{ apply List.Forall_app;split;[exact G2|constructor;[|constructor]].
refine(YgH _ _ "state_restore" _ _ _(Undo s At));vm_compute;reflexivity. }
assert(G4:List.Forall(YbU YU s)lower_given).
{ apply List.Forall_app;split;[exact G3|constructor;[exact(List.Forall_inv Gm)|constructor]]. }
assert(Sq:reached YU s(Seq YfX Ybu) (Ya0 s)).
{ refine(reached_child _ _ _ _ _ _(reached_root _ _) (QJ.dec_run(strlit "done")One(panLang.Const(n2w 0)) (Seq YfX Ybu)s(ValWord(n2w 0))eq_refl eq_refl)). }
refine(dec_at lean_rate s(strlit "done")One(panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq YfX Ybu) (1+(mark_select+5))eq_refl _).
refine(Yl62 _ s mark_select revert_exit_flat _(proj1 M)M H(N.le_refl _)_ _ _).
- vm_compute;discriminate.
- exact(paid_quote_ok _ _ _ _ _ _ _ Env P mark_select_ok _(reached_child _ _ _ _ _ _ Sq(seq_left_run _ _ _))M H).
- intros u L Hu.
exact(revert_exit_paid _ _ G4 u(reached_child _ _ _ _ _ _ Sq(seq_right_run _ _ _ _ L)) (YQ _ _ _ _ L(M:mapped(Ya0 s)))Hu).
Qed.
End QdVn.
Module QdVo.
Import QxY QgR QkW QY Qwe QjT Qc7 QtU QBx Qgq Qjr Qcv QJA Qiq QJK QDn QFz QmG Qyx Qcx QcZ QZ Qap QbV QaF QcM QaX Qbx QbO Qcg QpS QdZ Qkv Qoq QKC QoN QiJ QvL QH8 QqI Qja Qac QWb QWC Qyb QWt QWs.
Import QWD QWE QWc Qby QzV QJL Qmu SiteTracker Qjo QlT Qae Qad.
Import Basic.
Import QcL Qav Qi9 Qam Qpu Qo4 QlE Qis Qit Qtc QlZ QgV Qoa Qni QDR QCk QEw QyV QAq QEO QCa Qjc Qw7 Qtu QcB QgS QuD QXG.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qnk Qkb QmP QHs QAo QiM Qlw Qdb QT QBO QAO Qkf QU Qmo QxX QaJ Qeh QiD Qba Qxu Qak Qaj QaP QGd QBh QBl QaU QoT QQ Qec QS5 QTh QV8 QV9 QU9 QVM QMa QSZ QS6 QNE QWa QVX QUg QS7 Qv7 QHt QJd QiC Qab QjN Qcr QeX QDg QjE QiR Qe7 Qk6 QR1 QTv QTg QmU Qi8 QOf QAP QRD QxE QTM Qlp QMR.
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
Import QmX.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG QG0 QLI QeZ Qey Qfr QkF Qb2 Qul Qvp Qjd Qet Qj6 Qjv Qai Qjj Qej Qer QdF Qh6 Qdt Qv5 Qia Qct QBb QwX QvN Qt3 Qh9 Qi4 QHo QjB QCj Qzu Qwm Qqu QuH Qte QkQ QTr QaM Qnv QGp QlA Qaa QN QUL QNt QQU QRM QUa QXP QUO QuC QUo QBo QCC Qaz QLY QfP Qf9 Qju QaK QbM Qat QaE.
Import Qpn QJ Qbk Qgd QaC QbZ FrameIterationWork QcW Qm9 Qcb QUY.
Import QUX Qa1 QB3 QW8 Qke QhT Qek Qel Qe4 Qim QCf QQI QUE QEQ QRE Qcw QxD Qrv QSo QHp QyI Qch Qc8 Qau QCU Qi1 Qh5 Qa8 QVs Qh4 QV4 QS8 QUP QXb QQ0 QpX QpJ Qao QOA QT2 QdT Qbe QB2 Qwd QdN QhC Qbn Qfg QeO QkE QWR QYA QB5 Qxh QtG QAi Qzo QBi.
Import QAi Qzo QBi.
Open Scope N_scope.
Import ListNotations.
Import QwZ Qqk QAN QBC QTz QWu Q06 QZT QZZ QGy Qh6 Qam.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QY5 QC4 QkE QDF QdVm Q0p.
Theorem system_rated_frames rate cheap dear terminal:139+storage_cheap<=cheap ->139+create_cheap<=cheap ->covered_starts(fun _ _ s0 k=>YRm QG.entry_call(set_clock k s0)rate cheap) ->YF9 rate YU terminal ->covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->mapped s ->has_heap s ->Yff rate s YU dear) ->YF9 rate(Yi guestFn_run_frames) (ledger_total 98 cheap dear terminal YC4(YC4+98)).
Proof.
intros Cs Cc Split Dear Done.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS Split)(Yav _ _(Yav _ _(Yav _ _ Dear Done)YkkF)
(Yav _ _ YcZ(YkjQ _ 3(Yav _ _ YcZ Yfy)))))).
intros input ctxt s0 k((D&Rounds) & ((Row&Fin) &Fund) &Facts&Late&Meter&_).
unfold start_setup in D;unfold YfC in Facts,Late;cbv zeta in Facts,Late.
destruct Facts as(_&_&_&_&Pay&_);destruct Late as(_&Checked&_).
pose proof(YkjP input ctxt s0(k+3)D Meter Checked)as Prem.
refine(ledger_run_frames _ _ YkkB 98 cheap dear terminal rate ltac:(lia)Pay(Ykki input ctxt s0 k rate cheap D Prem Pay Rounds Cs Cc)Row Fin _ _ _ Fund).
intros s t q Me G;exact(YkkC s t q Me G).
Qed.
Import Q3t QDS QBj QCv QBR QdVk QdVn QdVl.
Definition low_total:N:=Eval vm_compute in ledger_total 98 Yl8r done_exit revert_exit YC4(YC4+98).
Theorem low_frames:YoP Yht ->YF9 lean_rate(Yi guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 Yl8r done_exit revert_exit YC4(YC4+98)).
refine(system_rated_frames _ _ _ _ _ _(done_rate G)(revert_dear YES G)(finished_dear YES G));vm_compute;discriminate.
Qed.
End QdVo.
Module QdVp.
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
Import QN QT QcL QG Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S QCt QjZ QbM Qat QQ QJ QeO QkE.
Import QdKN QdKo QpJ QpX QDi QVp QWR QdKr Qek Qke Qni QbH QJ QGI QcB QrK.
Import QdK1 QdKH QxQ Qe4 Qel FrameIterationWork Qxh QwZ QAN QBC QX6 Q3l.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst source_work.
 
Import QTz QJN QpX QdVo QdVk QdUZ QBj QpJ QVp.
Lemma sign_check:YfY(Ykit lean_rate(YkeN Ypw))Ykj1=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque Ykit YkeN.
Theorem delegation_paid_lower:Ykkp ->covered_starts(fun _ _ s0 k=>Yb3 lean_rate QG.entry_call(set_clock k s0) (Yi guestFn_set_delegation)Ykj1).
Proof.
intros O;refine(YbT _ _ _(Yav _ _ O YlAl));intros input ctxt s0 k(G&Clear)s At.
assert(Gm:List.Forall(YbU(Yi guestFn_set_delegation)s)Ypw).
{ constructor;[refine(YgH _ _ "destroy_storage" _ _ _(Clear s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(G s At))]. }
refine(Ykiz(Yi guestFn_set_delegation)s lean_rate(YkeN Ypw)_ Ykj1(Ygv _ _ sign_check)s(reached_root _ _)).
exact(YkeQ _ _ _(YOl(Yi guestFn_set_delegation)s Ypw Gm)).
Qed.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",low_total);(strlit "set_delegation",Ykj1)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjh Yq7)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yjh Yq7)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(YbU root start)Yq7 ->Yb3 lean_rate root start(Yi guestFn_run_frames)low_total ->Yb3 lean_rate root start(Yi guestFn_set_delegation)Ykj1 ->Yea lean_rate root start(Ycn low_rows).
Proof.
intros G R D;refine(Ykig lean_rate root start[] (Yjh Yq7)chain_names(YIb root start Yq7 G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YHG lean_rate root start[(strlit "set_delegation",Ykj1)]_ _ _ _);[refine(YHG lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Yfvx as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjx YGd YEY ->YLF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(YbU QG.entry_call start)Yq7/\Yea lean_rate QG.entry_call start(Ycn low_rows)).
Proof.
intros A C;pose proof(low_frames(YklR(Ykkq YU _ _ A)C))as R.
pose proof(delegation_paid_lower(YklS(Ykkq(Yi guestFn_set_delegation)_ _ A)C))as D.
refine(YbT _ _ _(Yav _ _(Yklj A C)(Yav _ _ R D))).
intros input ctxt s0 k(G&Hr&Hd);cbv zeta;pose proof(Ykld _ _ G)as L;split;[exact L|exact(low_rows_ok _ _ L Hr Hd)].
Qed.
End QdVp.
Module QdVq.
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
Import Qbo QM4 QUu QT0 QbF Qtn Qdz QDp QOm QCR QaA Qkj QcH0 QcGt QED QGe QaP QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QHm Q3B Q6d Qvh QSY Q4j Qa2 ProtectedGlobal QdK Qav Q3C QbP Q4y QgN Qbg Qb3 QT QRc Qah Qtx Q4k QpH Q6z Q5i QaN Qml QnD Qau Qaw Qam QCE Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT Qb2c Qb2N Qc5 Q9D QuU Qb2f Qgo QXD Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QcEQ QcER Qob Qb7 QcES Qw1 Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QcET Qb2u QcFW QpE QcFB QcFN QJP Qmw QbW QcFT QIL QcFk QcFm QcFl QPb Qwu QQN QSS Qqt QD6 QcH2 QcH3 QJp Qur QwI QcH4 QNy Qic QSv QbG Qck Qb38 QcFh QcFn QcH8 QcH9 QbN QQs Q7n QOe Qi0 QcFt QcFv QzP QbXI Qaw4 QdJ QSx QHr QRx QSM QfA QcFw QcFy QcFz QbXC QcFR Qb61 QgJ Qsv QbXF Qao QaF QaD QbXH QcEV QoY QcFP QcFO QP8 QjR QcF8 QcFQ QMX QTk Qdw Q7d QuR QD3 Qmr Qd9 Qda Qay Qbm QeC Qaux QtD Qc0 Qeb QnK QavA QiQ QoX Qd4 QwT Qf6 Qgr QiS Qa3 QDa QaI Qfh Qgg Qc6 Qf0 Qcq Qoy Qak Qgs QfD Qha Qg3 Qeu QcG Qe6 Qfk Qc1 Qdq QaS Qdx Qc4 Qbv Qf3 QbC QbE QfC QaZ Qfy Qf2 QeG Qbw QbL QcU QeB QbQ Qdn Qbj QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq Qcn QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QhJ Qht Qg7 QgX QgY QhM Qhp Qgz QhY QhR Qhh QhV Qhc QhX QhZ QhP QeR Qfx QhL Qex QeS Qev QGa Qfp Qh3 QbIl QcFx QcEG QbWt QdX QhQ QbXD QcA Qq9 QvV QGR QGG QZA QL7 QbJ QcEZ QcEa QcFi QcHA QcEK QcEy QcED QcFS QcFU QcFV QCH QaXP QbWw Qg5 Q6m Q7X Q7M Q1S QcFM QbX4 QbX5 QbWu QOb QGs QbXA Qcw QcFK Qix QfR Qbc QcFg QcFX QoZ Qbt QcHB QcFj QEU QaE Qat Qb62 QWS Qa1 QLG Qb1L.
Import QcHD QcFe Qax QPI Qkh QaX QaT Qbz QoO Qxt Qlg QVE Qbi Qdg Q8h QAm QFg QbXB Q0N QbX6 Q1c QWI QHG Qb0e Qj6 Qek Qel Qe4 Qim QyV QSq QN3 QZw Qb2E Qb2B QuC QyI QdDP Qd78 Qc8 Qch Qcb QdDQ QW9 QfE Qai QaM QdIn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Import QaT Qaa Qqx QdIo QdJT QdJU QdJS QdKO QdKn QTz Q4P QtT QaO QeO QkE QdKN QdKo QpJ QpX QDi Qke Qni QdKy QdL1 QdL7 Qam QbW QbM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QdLD Qcw Qau Qc8 Qax.
 
Import QdVp QdV7 QdLE QdLJ QdLI Qqk QU0 QdMH QdM7 QdKL QdRs QdV8 QGg QdVk.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YsO sys ->Yb3 lean_rate YsO sys YcSq QdV8.system_builder_literal).
Theorem precise_builder_ok:precise_builder.
Proof.
refine(YbT _ _ _ QdV8.system_builder_rate);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YKr witness_rate lean_rate s _ _ _ _ Ms Hs(H sys Root s At Ms Hs)).
- vm_compute;discriminate.
- exact builder_floor.
Qed.
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",QdV8.system_builder_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yjh system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yjh system_list)system_rows YsO with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yjh system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YVc(row_price[] (Yjh system_list)system_rows YsO)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yjh Yq7 low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(YbU QG.entry_call start)Yq7 ->Yea lean_rate QG.entry_call start(Ycn low_rows) ->
(forall sys,reached QG.entry_call start YsO sys ->Yb2 YsO sys merge_program YkmO) ->
(forall sys,reached QG.entry_call start YsO sys ->Yb3 lean_rate YsO sys YcSq QdV8.system_builder_literal) ->Yb3 lean_rate QG.entry_call start YsO system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(YbU YsO x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ YknP(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YknT _ _ _ _ Rx a). }
pose proof(YIb YsO x system_list Gl)as E.
assert(Seed:Yea lean_rate YsO x(Ycn system_seed))by exact(YknY _ _ _ _ _ _ _ YknQ(Builder x Rx) (YknV _ _ _ _ Rx _ _ Rows)).
pose proof(Ykig lean_rate YsO x[] (Yjh system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Ykif lean_rate YsO x[] (Yjh system_list)system_rows YsO system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjx YGd YEY ->YLF ->Yknc ->precise_builder ->YF9 lean_rate YsO system_flat.
Proof.
intros G Bl M B;refine(YbT _ _ _(Yav _ _(low_lists G Bl)(Yav _ _ M B))).
intros input ctxt s0 k((L&Rows) &Mg&Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.
Definition checked_small:N:=Eval vm_compute in Yko3(Yko0 system_flat).
Definition tail_small:N:=Eval vm_compute in Yko3(Yknz checked_small).
Lemma small_computed:YVc(Yko0 system_flat)checked_small=true/\YVc(Yknz checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+QdRs.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+QdRs.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjx YGd YEY ->YLF ->Yknc ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite<-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.
Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjx YGd YEY ->YLF ->Yknc ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D&Facts) &Sys).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
intros u r z j At Mu E Nt W.
pose proof(YkgR _ _ _ _ _ Sys u r z j At Mu(Yknd _ u M B U P At)E Nt W)as Le.
rewrite<-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(YlBQ _ u M B U P At));lia.
Qed.
End QdVq.
Module QdVr.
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
Import Qgu.
Open Scope N_scope.
Import QU.
Import Qdf.
Import Ast.
Import string.
Import panProps.
Import QT QN Qsw Qqj.
Import QaZ Qyv.
Import QkK QlQ.
Local Opaque Yh guestAst.
Import Qh0 Qayg QyL QCW.
Local Opaque evaluate.
Lemma byte_tail {F} i n b:Ya0Y i n 1 b ->forall(s:state 64 F)x z,Ya s i x ->Ya s n z ->clock s<=w2n z-w2n x+clock(snd(evaluate(While(chunk_guard i n 1 false)b,s))).
Proof.
intros(Delta&Keep&Zero&Stores)s x z.
remember(w2n z-w2n x)as j eqn:J;revert s x J.
induction j as[j IH]using(well_founded_induction N.lt_wf_0).
intros s x ->X Z;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
unfold chunk_guard at 1;cbn[eval];rewrite X,Z;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n x)(w2n z))as[More|Done].
2:change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia.
change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(Yo2 i b 1 Delta(dec_clock s)_ X)as D.
pose proof(Yo2 n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YD9 _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
- destruct r;cbn[YuN]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(Ya0T _ _ _ Stores E).
- cbn[YuN]in D,K;rewrite(proj1 WORD_ADD_0)in K.
assert(Step:w2n(x+n2w 1)%w=w2n x+1).
{ rewrite<- (n2w_w2n x)at 1;rewrite word_add_n2w,w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt z);lia]. }
specialize(IH(w2n z-w2n(x+n2w 1)%w)ltac:(rewrite Step;lia)t _ eq_refl D K).
cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma YlCa {F} i n(s:state 64 F):eval s(chunk_guard i n 8 true)=Some(ValWord(n2w 0)) ->exists x z,Ya s i x/\Ya s n z/\ w2n z-w2n x<=7.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybe s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 8)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
rewrite<-(n2w_w2n x),word_add_n2w,w2n_n2w in L.
pose proof(N.Div0.mod_le(w2n x+8) (dimword 64));lia.
Qed.
Lemma branches {F} g p q a b c(s:state 64 F):clock s<=a+clock(snd(evaluate(p,s))) ->
(forall t,evaluate(p,s)=(None,t)->clock t<=b+clock(snd(evaluate(q,t)))) ->clock s<=c+clock(snd(evaluate(q,s))) ->clock s<=N.max(a+b)c+clock(snd(evaluate(Seq(If g p panLang.Skip)q,s))).
Proof.
intros A B C;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]|fs|nm fs]|];try(cbn[snd];lia).
destruct(negb _).
- destruct(evaluate(p,s))as[[r|]t]eqn:E;cbn[snd]in A|-*;[lia|specialize(B t eq_refl);lia].
- rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body];lia.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yjt 32+Yjt 8)+(0+(7+0)))(Yjt 8+(7+0)).
Theorem thin_budget {F} d:Ya2K d ->Ya0e d ->
@Ya2H F(Yi d)thin_ticks.
Proof.
unfold Ya2K,Ya0e. destruct(Y3Z d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_&_&W&B&L)s D. unfold Y4j.
apply Ya19 with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yjt 32+Yjt 8)+(0+(7+0)))(Yjt 8+(7+0))).
unfold scan_suffix;apply branches.
- apply Ya2I;[exact(scan_window _ _ _ wide ltac:(lia))|exact(scan_window _ _ _ medium ltac:(lia))|exact D].
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YQe;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlCa _ _ _ Off)as(x&z&X&Z&Few);apply YQe;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YD9(panLang.Return _)0 eq_refl a). }
- apply YQe;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all:intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlCa _ _ _ Off)as(x&z&X&Z&Few);apply YQe;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YD9(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End QdVr.
Module QdVs.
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
Import Qgu.
Open Scope N_scope.
Import QU.
Import Qdf.
Import Ast.
Import string.
Import panProps.
Import QT QN Qsw Qqj.
Import QaZ Qyv.
Import QkK QlQ.
Local Opaque Yh guestAst.
Import Qh0 Qayg QyL QCW.
Local Opaque evaluate.
Import QdVr.
 
Lemma YlCb {F} i n b:Ya0Y i n 8 b ->forall j(s:state 64 F)x z,Ya s i x ->Ya s n z ->w2n z<w2n(x+n2w(8+8*N.of_nat j))%w ->clock s<=N.of_nat j+clock(snd(evaluate(chunk i n 8 b,s))).
Proof.
intros(Delta&Keep&Zero&Stores)j.
induction j as[|j IH];intros s x z X Z Bound;unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;unfold chunk_guard at 1;cbn[eval];rewrite(Ybe s i _ _ X),Z;cbn[ValWord word_cmp];unfold word_hs;change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 8)%w));rewrite word_lo_w2n;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 8)%w))as[Done|More];cbn[negb];try solve[change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn[negb snd];lia].
- change(w2n z<w2n(x+n2w 8)%w)in Bound;exfalso;exact(N.lt_irrefl _(N.lt_le_trans _ _ _ Bound More)).
- change(bool_decide((n2w 1:word 64)=n2w 0))with false;cbn[negb].
destruct(clock s=? 0)eqn:C;[apply N.eqb_eq in C;lia|apply N.eqb_neq in C].
pose proof(Yo2 i b 8 Delta(dec_clock s)_ X)as D.
pose proof(Yo2 n b 0 Keep(dec_clock s)_ Z)as K.
pose proof(YD9 _ _ Zero(dec_clock s))as Cost.
destruct(evaluate(b,dec_clock s))as[[r|]t]eqn:E.
+destruct r;cbn[YuN]in D;try contradiction;cbn[clock dec_clock set_clock snd]in Cost;cbn[snd];try lia;exfalso;exact(Ya0T _ _ _ Stores E).
+cbn[YuN]in D,K;rewrite(proj1 WORD_ADD_0)in K.
specialize(IH t _ _ D K).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in IH.
replace(8+(8+8*N.of_nat j))with(8+8*N.of_nat(Datatypes.S j))in IH by lia.
specialize(IH Bound);unfold chunk in IH;cbn[clock dec_clock set_clock snd]in Cost;lia.
Qed.
Lemma YlCc {F} i n(s:state 64 F):eval s(chunk_guard i n 32 true)=Some(ValWord(n2w 0)) ->exists x z,Ya s i x/\Ya s n z/\ w2n z<w2n(x+n2w 32)%w.
Proof.
unfold chunk_guard;cbn[eval];intro H.
destruct(FLOOKUP(locals s)n)as[[[z]|fs|nm fs]|]eqn:Z;try discriminate.
destruct(FLOOKUP(locals s)i)as[[[x]|gs|nm' gs]|]eqn:X.
all:try solve[unfold increment in H;cbn[eval extra.OPT_MMAP]in H;rewrite X in H;discriminate].
rewrite(Ybe s i _ _ X)in H;cbn[ValWord word_cmp]in H.
unfold word_hs in H;change(let '(_,_,c,_) :=_ in c)with(negb(word_lo z(x+n2w 32)%w))in H.
rewrite word_lo_w2n in H;destruct(N.ltb_spec(w2n z)(w2n(x+n2w 32)%w))as[L|L];[|discriminate].
exists x,z;split;[exact X|split;[exact Z|]].
exact L.
Qed.
Definition thin_ticks:=Eval vm_compute in N.max((Yjt 32+3)+(0+(7+0)))(Yjt 8+(7+0)).
Theorem thin_budget {F} d:Ya2K d ->Ya0e d ->
@Ya2H F(Yi d)thin_ticks.
Proof.
unfold Ya2K,Ya0e. destruct(Y3Z d)as[parts|]; [|contradiction].
intros[-> [wide[medium[bytes last]]]] (_&Wide&W&B&L)s D. unfold Y4j.
apply Ya19 with(w:=n2w 0); [reflexivity|]. cbv zeta.
change thin_ticks with(N.max((Yjt 32+3)+(0+(7+0)))(Yjt 8+(7+0))).
unfold scan_suffix;apply branches.
- apply YQe;[apply scan_window with(d:=32);[exact wide|lia|exact D]|].
intros t E;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 Wide))))E)as[_ Stop].
destruct(YlCc _ _ _ Stop)as(x&z&X&Z&Off).
exact(YlCb _ _ _ W 3%nat t x z X Z Off).
- { intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(chunk _ _ 32 _,_))as[[r|]u];[discriminate|].
destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 W))))E)as[_ Stop].
apply YQe;[unfold chunk;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Stop;change(bool_decide((n2w 0:word 64)=n2w 0))with true;apply N.le_refl|].
intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlCa _ _ _ Off)as(x&z&X&Z&Few);apply YQe;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YD9(panLang.Return _)0 eq_refl a). }
- apply YQe;[apply scan_window with(d:=8);[exact bytes|lia|exact D]|].
all:intros v Loop;destruct(while_exit _ _ _ _(fun x y=>Ya0T _ x y(proj2(proj2(proj2 B))))Loop)as[_ Off];destruct(YlCa _ _ _ Off)as(x&z&X&Z&Few);apply YQe;[pose proof(byte_tail _ _ _ L v x z X Z);lia|];intros a _;exact(YD9(panLang.Return _)0 eq_refl a).
Qed.
Print thin_ticks.
End QdVs.
Module QdVt.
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
Import Qgu.
Open Scope N_scope.
Import QU.
Import Qdf.
Import Ast.
Import string.
Import panProps.
Import QT QN Qsw Qqj.
Import QaZ Qyv.
Import QkK QlQ.
Local Opaque Yh guestAst.
Import Qh0 Qayg QyL QCW.
Local Opaque evaluate.
Import Qa1 QmB QaE QcL QdVs QbR Qat QQ Qva QGI.
Definition copy:=Eval vm_compute in 38+96*thin_ticks.
Definition zero:=Eval vm_compute in 36+65*thin_ticks.
Lemma YkRw F:@YN2 F(fact "memcpy" copy).
Proof.
refine(Qva.named "memcpy" (Yi guestFn_memcpy)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaEB YI _ _ _ s k(proj1 memory_loop_prices)W).
pose proof(thin_budget _(proj1 checked_memory_routines) (proj1 actual_scans)s D).
change copy with(38+96*thin_ticks);lia.
Qed.
Lemma zero_bound F:@YN2 F(fact "memzero" zero).
Proof.
refine(Qva.named "memzero" (Yi guestFn_memzero)_ _ _);[vm_compute;reflexivity|].
intros s r t k[_ D]E G W.
pose proof(YaEB YI _ _ _ s k(proj2 memory_loop_prices)W).
pose proof(thin_budget _(proj2 checked_memory_routines) (proj2 actual_scans)s D).
change zero with(36+65*thin_ticks);lia.
Qed.
Print copy.
Print zero.
End QdVt.
Module QdVu.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaE QcS Qa1 Qat.
Open Scope N_scope.
 
Theorem ranked_last_work {F} charge g body(inv:state 64 F ->N ->Prop)price final(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
(forall k,source_work charge body(dec_clock s)=Some k ->k<=match r with None|Some panSem.Continue=>price|_=>final end) /\
match r with|None|Some panSem.Continue=>exists m,m<n/\ inv u m|_=>0<n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=final+charge(While g body) + (charge(While g body)+price)*n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ya7 in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaL charge body(dec_clock s))as[j J]. specialize(bound _ J).
rewrite<- Ya7,J in W.
destruct res as[res|];[destruct res|];cbn[Yk8]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&next);destruct(YaL charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
End QdVu.
Module QdVv.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qh0 QbM QaBA QjY Qbc QaO.
Lemma YlCd {F} (s:state 64 F)e v:eval s(LoadByte e)=Some v ->exists x:word 8,v=ValWord(w2w x).
Proof.
cbn[eval];destruct(eval s e)as[[[w]|ps|nm ps]|];try discriminate.
destruct(mem_load_byte _ _ _ _)as[x|];try discriminate;intros[= <-];exists x;reflexivity.
Qed.
Lemma YlCe {F} (s t:state 64 F):evaluate(YGe,s)=(None,t) ->eval s Ya5G=Some(ValWord(n2w 0)).
Proof.
intro E;pose proof E as D;rewrite diff_structure in D.
destruct(YdV _ _ _ _ _ _ D)as(v&u&V&_).
assert(P:exists x y:word 8,v=ValWord(n2w(N.lxor(w2n x)(w2n y)))).
{ unfold Ya5G,probe in V;cbn[extra.OPT_MMAP eval]in V.
destruct(eval s(LoadByte Ya4w))as[a|]eqn:A;[|cbn[eval]in A;rewrite A in V;discriminate V].
destruct(eval s(LoadByte(Op Add[local_arg "b";local_arg "i"])))as[b|]eqn:B;[|cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V;discriminate V].
assert(R:eval s(LoadByte Ya4w)=Some a)by exact A.
cbn[eval extra.OPT_MMAP]in A,B;rewrite A,B in V.
destruct(YlCd _ _ _ R)as[x ->];destruct(YlCd s(Op Add[local_arg "b";local_arg "i"])b B)as[y ->].
exists x,y;change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some v)in V;injection V as<-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x)as U;pose proof(w2n_lt y)as W;change(dimword 8)with 256 in U,W;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
destruct P as(x&y& ->);destruct(decide(x=y))as[->|Ne];[now rewrite N.lxor_nilpotent in V|].
exfalso;exact(YbXy _ _ _(YbY1 _ _ Ne)V E).
Qed.
Lemma YlCf {F}(s t:state 64 F)j:evaluate(YGe,s)=(None,t) ->source_work YI YGe s=Some j ->j<=22.
Proof.
intros E J;rewrite QcS.Ya7,diff_structure in J;cbn[work_layer]in J.
rewrite(YlCe _ _ E)in J.
set(mid:=set_var(strlit "x") (ValWord(n2w 0))s)in*.
assert(Skip:evaluate(If branch_guard Ya5H panLang.Skip,mid)=(None,mid)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(evaluate(panLang.Skip,mid)=(None,mid));rewrite evaluate_eqn;reflexivity. }
unfold mid,set_var in Skip;rewrite Skip in J.
cbn[work_layer]in J.
assert(G:eval mid branch_guard=Some(ValWord(n2w 0)))by reflexivity.
unfold mid,set_var in G;rewrite G in J.
rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[ValWord]in J;rewrite(proj2(bool_decide_spec _)eq_refl)in J.
cbn[negb work_layer Ya5I]in J;injection J as<-;vm_compute;discriminate.
Qed.
End QdVv.
Module QdVw.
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
Import QaZ Q26 QbR QcB QQ Qfi Qat QaE QT QU QoP Qsz QaC QN QYL QaL QcT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qh0 QbM QdVu QdVv.
 
Definition YlCg:=1+Yjt 1.
Theorem YlCh {F}:@Yci F YI(Yi guestFn_htab_first_diff) (236+26*YlCg).
Proof.
intros s r t k M E Ok Work.
replace(236+26*YlCg)with(2+(234+26*YlCg))by lia.
eapply(Yq4(strlit "i")One(Const(n2w 0))_ s t r k(234+26*YlCg));[|exact E|exact Ok|exact Work].
intros z Read u o h Run Good H;injection Read as<-.
set(st:=set_var(strlit "i") (ValWord(n2w 0))s)in*.
replace(234+26*YlCg)with(1+((229+26*YlCg)+4))by lia.
refine((YsL st(While Y9K YGe) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])) (229+26*YlCg)4 _ _)o u h Run Good H).
- intros res fin total Loop Nt W.
set(rank:=fun p:state 64 F=>1+Ya51 p 1).
assert(B:total<=229+26*rank st).
{ refine(ranked_last_work YI Y9K YGe(fun p n=>mapped p/\ n=rank p)22 225 _(rank st)st res fin(conj M eq_refl)Loop Nt total W).
intros p n v out mid(Map& ->)Guard Nz Cl Body GoodBody.
split.
*intros j J;pose proof(YaJx _ 8 _(eq_refl:YaJw YGe 8=Some 225) (Ya4P _ _ Ya5N) (dec_clock p)_ _ _ Map Body GoodBody J)as Exp.
destruct out as[oo|];[destruct oo|];try exact Exp.
all:destruct(Ya5O(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[Nor _];try discriminate;exact(YlCf _ _ _ Body J).
*destruct out as[oo|];[destruct oo|];try solve[unfold rank;lia].
all:destruct(Ya5O(dec_clock p)_ _(proj2 Map)Body ltac:(auto))as[_ Less];exists(rank mid);split;[unfold rank;apply N.add_lt_mono_l;exact Less|split;[exact(YQ _ _ _ _ Body Map)|reflexivity]].
}
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold rank,YlCg;apply N.add_le_mono_l;unfold Ya51,Yjt.
destruct(eval st Ya4w)as[[[w]|xs|nm xs]|];try lia. unfold Ywv;rewrite !N.div_1_r;lia.
- intros mid _ res fin val _ _ Ret;rewrite QcS.Ya7 in Ret;now injection Ret as<-.
Qed.
End QdVw.
Module QdVx.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdJ5 Qyn QdVt QdVw.
Definition setters:=List.fold_left YkRc(List.map strlit["htab_grow";"htab_new_node";"htab_new_leaf";"htab_new_internal"])
(header_table|+ (strlit "memcpy",QdVt.copy) |+ (strlit "htab_first_diff",236+26*YlCg)).
Lemma YlCi F:@Ydt F(YaW setters).
Proof.
assert(C:YlN(strlit "memcpy") [(strlit "dst",One);(strlit "src",One);(strlit "n",One)] (Yi guestFn_memcpy)One)by look_up.
assert(D:YlN(strlit "htab_first_diff") [(strlit "a",One);(strlit "b",One);(strlit "key_len",One)] (Yi guestFn_htab_first_diff)One)by look_up.
unfold setters;apply YkRg.
exact(Ymx _ _ _ _ _ _(Ymx _ _ _ _ _ _(YkTw F)C(YkRw F _ _ _ C))D YlCh).
Qed.
Definition YlCj:=normal_quote_using YkRF(YaW setters) (Yi guestFn_htab_set).
Definition YlCk:=Eval vm_compute in match YlCj with Some v=>v|None=>0 end.
Print YlCk.
Lemma YlCl F:@Yci F YI(Yi guestFn_htab_set)YlCk.
Proof.
refine(YBq _ _(YlCi F)_ _ YkRG _).
vm_compute;reflexivity.
Qed.
End QdVx.
Module QdVy.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
 
Definition restore_list:list(mlstring*N):=[(strlit "htab_set",QdVx.YlCk);(strlit "htab_del",1255862677366)].
Definition restore_pass:=Eval vm_compute in match YdL(listed restore_list)journal_body with Some n=>n|None=>0 end.
Lemma restore_pass_checked:YdL(listed restore_list)journal_body=Some restore_pass.
Proof. vm_compute;reflexivity. Qed.
Definition capped_restore_price:N:=Eval vm_compute in 7+(4+restore_pass)*YbH.
Lemma capped_restore_checked:capped_restore_price=7+(4+restore_pass)*YbH.
Proof. vm_compute;reflexivity. Qed.
Lemma set_declared:FLOOKUP Yh(strlit "htab_set")=Some(params_of(strlit "htab_set"),(Yi guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_declared:FLOOKUP Yh(strlit "htab_del")=Some(params_of(strlit "htab_del"),(Yi guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma del_listed:listed(Ykfq++Ykfo)(strlit "htab_del")=Some 1255862677366.
Proof. vm_compute;reflexivity. Qed.
Theorem restore_lookup_env {F}:@Ydt F(listed restore_list).
Proof.
unfold restore_list;refine(Ykfs _ _ _ _ _ _ _ set_declared(QdVx.YlCl F)).
refine(Ykfs _ _ _ _ _ _ _ del_declared(YLT _ _ _ _ _ del_declared del_listed)).
intros f ps p sh n D Q;discriminate Q.
Qed.
Local Opaque restore_pass restore_list listed YdL YkRK YaW.
Theorem set_loop_bound {F} (s t:state 64 F)r k:mapped s ->evaluate(YFP,s)=(r,t) ->r<>Some TimeOut ->source_work YI YFP s=Some k ->k<=4+(4+restore_pass)*YD3 s.
Proof.
intros M E Good W;refine(Ynt YI journal_guard journal_body(fun st n=>mapped st/\n=YD3 st)restore_pass _(YD3 s)s r t(conj M eq_refl)E Good k W).
intros st n v res u(Map& ->)Guard Nz Pos Run Nt;split.
- intros k' K;exact(Ye8 _ restore_lookup_env _ _ restore_pass_checked(dec_clock st)res u k' Map Run Nt K).
- assert(Positive:0<YD3 st).
{ destruct(YapI st v Guard Nz)as(snap&len&S&L&Less);unfold YD3,Ya in*;rewrite S,L;cbn[ValWord];lia. }
destruct res as[res|];[destruct res|];try exact Positive.
+exfalso;exact(Yiq journal_body eq_refl(dec_clock st)u _ Run).
+exists(YD3 u);split;[exact(YapJ(dec_clock st)u v Map Guard Nz Run)|split;[exact(YQ _ _ _ _ Run Map)|reflexivity]].
Qed.
Theorem restore_work {F} (s t:state 64 F)r k:mapped s ->evaluate(Yi guestFn_state_restore,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Yi guestFn_state_restore)s=Some k ->k<=7+(4+restore_pass)*YD3 s.
Proof.
intros M E Good W;change(evaluate(Seq YFP(panLang.Return(Const(n2w 0))),s)=(r,t))in E.
change(source_work YI(Seq YFP(panLang.Return(Const(n2w 0))))s=Some k)in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W;destruct(evaluate(YFP,s))as[[res|]u]eqn:Loop in E,W.
- injection E as<- <-;rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop Good J);change(1+j<=7+(4+restore_pass)*YD3 s);lia.
- rewrite<-Ya7 in W;destruct(YaL YI YFP s)as(j&J);rewrite J in W;injection W as<-.
pose proof(set_loop_bound _ _ _ _ M Loop ltac:(discriminate)J);change(1+(j+2)<=7+(4+restore_pass)*YD3 s);lia.
Qed.
Lemma remaining_capacity {F}(s:state 64 F)n:FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=YbH ->YD3 s<=YbH.
Proof. intros N Le;unfold YD3;rewrite N;destruct(FLOOKUP(locals s)_)as[[[a]| | ]|];cbn[ValWord];lia. Qed.
Theorem capped_restore {F}(before initial:state 64 F)ticks:let start:=set_clock ticks initial in
evaluate_decls before guestAst=Some initial ->mapped start ->Yb2 QG.entry_call start(Yi guestFn_state_restore)capped_restore_price.
Proof.
intros start Decl M s r t k At _ E Ok W;destruct(Yebf before initial Decl)as(Count&Cap).
destruct(Yeba start(proj1 M)Count)with(p:=Yi guestFn_state_restore)(s:=s)as(n&C&Le).
- intros en Seen _;destruct(YfJ4 start(proj1 M)Cap _ _ Seen)as(live&Check&Room).
apply Room;destruct live;[reflexivity|discriminate Check].
- intros u R _;exact(YfIw start u(proj1 M)R).
- exact At.
- pose proof(restore_work s t r k(path_mapped _ _ _ _ M At)E Ok W)as Bound.
pose proof(remaining_capacity s n C Le)as Room.
rewrite capped_restore_checked;eapply N.le_trans;[exact Bound|apply N.add_le_mono_l,N.mul_le_mono_l;exact Room].
Qed.
Theorem state_restore_covered:Yjx(Yi guestFn_state_restore)capped_restore_price.
Proof.
refine(YbT _ _ _(Yav _ _ YgS YcZ)).
intros input ctxt s0 k(D&Facts);unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
exact(capped_restore _ _ k D M).
Qed.
Print capped_restore_price.
End QdVy.
Module QdVz.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Import QX6.
Import QdKG.
Definition YlCm:=(strlit "htab_set",QdVx.YlCk)::(Ykfq++Ykfo).
Lemma YlCn {F}:@Ydt F(listed YlCm).
Proof.
unfold YlCm;refine(Ykfs _ _ _ _ _ _ _ QdVy.set_declared(QdVx.YlCl F)).
exact YLT.
Qed.
Definition union_step:N:=Eval vm_compute in match YdL(listed YlCm)Ykhb with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:YdL(listed YlCm)Ykhb=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YlCo:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YlCo.
Theorem counted_union_work {F}(s:state 64 F)src count n:mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QcT.YbM s YyL(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))Ykhb).
assert(Exact:QcT.YbM s YyL(union_counted(YGr count))).
{ set(work:=YI loop+(YI loop+union_step)*YGr count).
replace(union_counted(YGr count))with(declaration_work YyL(1+(work+2)))by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YGr count+2)))=14+(4+union_step)*YGr count);lia).
apply(YWn YyL s(1+(work+2)));intros cap A.
pose proof(Ytb _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YHh loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye8 F _ YLT(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(Yaaj entry(strlit "i")(strlit "cap")Ykhb count union_step eq_refl eq_refl eq_refl(@Ye8 F _ YlCn _ _ union_step_checked)M);unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykhk count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in*;lia.
Qed.
End QdVz.
Module QdW0.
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
Import QT QN QU QaY Qak QY QpU Qlk Qay QhO QaZ Qdr QaL QaG QQ Ql2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import QaE3 QdP QaO Qa0 Qds Qb9n QaC Qiw QdR QPf QGr.
Import Parameters.
Import Qda QdSO QdSN QmI Qas Qdy Qfg QeO QcS Qat QaE QJ.
Open Scope N_scope.
Import QdSP QbM Qxa Qdf QcJ QdSW QdST QdKG QX6 QbR Qsw QcT.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YBR.
Theorem scan_credit {F} root(start s:state 64 F)count rate:Yl74 root start ->reached root start union_scan s ->mapped s ->has_heap s ->12<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yff rate s union_scan(QdVz.union_step+4+60798*YGr count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YBR).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\
exists i,Ya st index_key i/\ fuel=Yfa count-Yfa i).
refine(paid_early_exit rate root start scan_guard body Inv 60794 QdVz.union_step _ _ _(YGr count)s A M H _).
- apply Yyu;[vm_compute;reflexivity|].
intros x r t k _;exact(@Ye8 F _ QdVz.YlCn _ _ QdVz.union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(Yiq body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Yfa i<Yfa count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(Yiq body Falls _ _ _ B)|].
pose proof(YhO index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YRD i 1(Yfa count)Lt ltac:(rewrite N.add_0_r;unfold Yfa;apply N.mod_lt;discriminate))as Step.
exists(Yfa count-Yfa(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybi bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End QdW0.
Module QdW1.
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
Import QT QN QU QaY Qak QY QpU Qlk Qay QhO QaZ Qdr QaL QaG QQ Ql2.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import QaE3 QdP QaO Qa0 Qds Qb9n QaC Qiw QdR QPf QGr.
Import Parameters.
Import Qda QdSO QdSN QmI Qas Qdy Qfg QeO QcS Qat QaE QJ.
Open Scope N_scope.
Import QdSP QbM Qxa Qdf QcJ QdSW QdST QdKG QX6 QbR Qsw QcT.
Import lemmas.
Import QdW0 Qv8 Qa0Y Qad.
Definition union_allowance n:=QdVz.union_step+14+60798*n+12*(1+w2n Yz).
Theorem union_credit_work {F}(s:state 64 F)src count n:mapped s ->has_heap s ->Yl74 YyL s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->QcT.YbM s YyL(union_allowance n).
Proof.
intros M H P Src Count Le Small.
set(work:=QdVz.union_step+4+60798*n+12*(1+w2n Yz)).
replace(union_allowance n)with(declaration_work YyL(1+(work+2)))by(unfold union_allowance;change(5+(2+(1+(work+2)))=QdVz.union_step+14+60798*n+12*(1+w2n Yz));unfold work;lia).
apply(YWn YyL s(1+(work+2)));intros cap A.
pose proof(Ytb _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YHh union_scan(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye8 F _ YLT(panLang.Return(Const(n2w 0)))2 eq_refl)].
assert(At:reached YyL s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
assert(Ready:Yff 12 entry union_scan(QdVz.union_step+4+60798*YGr count)).
{ apply(scan_credit YyL s entry count 12 P At M H ltac:(lia));unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
intros r t k E Ok W;destruct(Ready r t k E Ok W)as(B&_).
pose proof(Ykhk count n Le Small).
destruct H as(low&Floor);pose proof(YkgP low entry Floor).
unfold work;lia.
Qed.
Import alignment.
Import QWL QarU Qas Qf6 QdB Qma QkH Qa3 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qad Qae QT QN QawB QawC QaI QBf QPf Ql1 Qax QmI QaMc Qd3W Qap Qiw Qcl QGn QdR.
Import QdSY.
Theorem grouped_union_work {F} (initial s:state 64 F)hp owns dst rows src count n:mapped initial ->reached QG.entry_call initial YyL s ->Ya s(strlit "src")(Yx src) ->Ya s(strlit "dst")(Yx dst) ->List.In src rows ->Yau src=Yau dst ->
(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b m,owns b m ->88<=w2n b/\24<=m/\w2n b+m<=w2n hp) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB s hp dst ->Yc1 s hp owns(dst::rows) ->Yj s(Yx src)24=panSem.Word count ->w2n count<=n ->n<2^63 ->QcT.YbM s YyL(union_allowance n).
Proof.
intros M R Src Dst Peer Width Unique Bounds H A Hi Strong G.
refine(union_credit_work s(Yx src)count n(path_mapped _ _ _ _ M R)_(Yl7H initial s hp owns dst rows src M R Src Dst Peer Width Unique Bounds H A Hi Strong G)Src).
exists 0,hp;split;[exact H|lia].
Qed.
End QdW1.
Module QdW2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Import Qo0 Qeq QdKz QbEA QawT QawS Qb8u Qc58 Qc59 Qb90 Qb8x Qb8y Qb8w Qvv QoX QawP Qd0 Ql1 Qase Qug Q3l QX6 QdKy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation YB3:=(Yi guestFn_htab_union_into).
Import SiteTracker Qaa Qao QdW1 QdL0 QcT.
Lemma direct_credit {F}(initial s:state 64 F)hp owns bs ts arr old others off args ls rt:mapped initial ->reached QG.entry_call initial YB3(set_locals ls(dec_clock s)) ->code s=Yh ->YhE s hp owns bs ts arr old others ->List.In off YZi ->YN(YAs off)(strlit "htab_union_into")args ->QJ.entry_call s(strlit "htab_union_into")args YB3 ls rt ->QcT.YbM(set_locals ls(dec_clock s))YB3(union_allowance inner_limit).
Proof.
intros M Root C T Off(_& <-)En.
destruct(Ykm4 off Off)as(bspec&tspec&Ib&Ob&It&Ot&Wd&_).
pose proof T as(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT).
destruct(Ybn s bs _ old bspec Bind Ib)as(pre&dst&post& -> &Rd).
destruct(TxB tspec It)as(src&Isrc&Rs).
pose proof Rd as((Dd&Sd) &Bd&Std);pose proof Rs as((Ds&Ss) &Bsr&Sts).
rewrite Ob in Sd,Dd;rewrite Ot in Ss,Ds.
pose proof En as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite(YcPc s _ bs off(Yx dst)Bs(conj Dd Sd)),(YcPc s _ ts off(Yx src)Ts(conj Ds Ss))in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,union_decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate Lookup].
lazymatch type of Root with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Fen:Yl en=Yl s)by reflexivity.
assert(Dst:Ya en(strlit "dst")(Yx dst))by reflexivity.
assert(Src:Ya en(strlit "src")(Yx src))by reflexivity.
set(rows:=pre++post++others).
assert(InEq:forall x,List.In x((pre++dst::post)++others) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst).
{ change(YaB(Yl en)hp dst);rewrite Fen;apply ReadyOld;apply List.in_or_app;right;left;reflexivity. }
assert(GrpE:Yc1 en hp owns(dst::rows)).
{ apply(YVF s en hp owns _ Fen);exact(YeZ9 s hp owns _ _ InEq Grp). }
assert(Peer:List.In src rows)by(unfold rows;rewrite !List.in_app_iff;tauto).
assert(Width:Yau src=Yau dst)by(rewrite Bsr,Bd;exact Wd).
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite<-List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.map_app in*;exact I. }
destruct(Ykln s hp owns bs ts arr _ others src T Isrc)as(n&Cell&Le).
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem inner_credit {F}(initial s en:state 64 F)hp owns bs ts arr old o1 dst o2 src n:mapped initial ->reached QG.entry_call initial union_body en ->Yl en=Yl s ->Ya en(strlit "src")(Yx src) ->Ya en(strlit "dst")(Yx dst) ->List.In src(old++o1++o2) ->Yau src=Yau dst ->YaB s hp dst ->YhE s hp owns bs ts arr old(o1++dst::o2) ->Yj en(Yx src)24=panSem.Word n ->w2n n<=inner_limit ->QcT.YbM en union_body(union_allowance inner_limit).
Proof.
intros M Root Fen Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Cell Le.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yo en hp)by(change(Yo(Yl en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yl en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Yc1 en hp owns(dst::rows)).
{ apply(YVF s en hp owns _ Fen);exact(YeZ9 s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yx dst<>Yx q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
exact(grouped_union_work initial en hp owns dst rows src n inner_limit M Root Src Dst Peer Width Unique Bounds Hen Ah Hi ReadyDst GrpE Cell Le eq_refl).
Qed.
Theorem direct_credits {F}(initial x:state 64 F)hp owns bs ts arr old others q c:mapped initial ->reached QG.entry_call initial merge_program x ->YhE x hp owns bs ts arr old others ->Ykm2 q=true ->lreach merge_program x q c ->
(exists off,List.In off YZi/\q=YAs off/\
forall args ls rt,YN q(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YB3 ls rt ->reached QG.entry_call initial YB3(set_locals ls(dec_clock c)) ->QcT.YbM(set_locals ls(dec_clock c))YB3(union_allowance inner_limit)) \/exists y,reached merge_program x YvR y/\Ykm6 owns bs ts arr others y/\lreach YvR y q c.
Proof.
intros M At T N L.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L)))as Cc.
change merge_program with(Yi guestFn_merge_tx_into_block)in At,L|-*.
rewrite installed_union_order in At,L|-*.
destruct(Ykm3(Ykm6 owns bs ts arr others)initial(Ykm7 initial owns bs ts arr others M)YvR YZi x q c(fun _ I=>I)At(ex_intro _ hp(ex_intro _ old T))N L)as[(off&I& -> &h&old2&Tc)|R];[left|right;exact R].
exists off;split;[exact I|split;[reflexivity|]];intros args ls rt Here En.
intros Root;exact(direct_credit initial c h owns bs ts arr old2 others off args ls rt M Root Cc Tc I Here En).
Qed.
End QdW2.
Module QdW3.
Import QYq QaY Qaw Qah Qbe QfI Qbc QxG Qds Qbu Qay QaV QaZY QKN Qda QaX Qsb QaL QA1 QIu QtH QarK Qcl QaT QcP QaCw Qag Qsc QbBS QbC.
Import QcL Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 QbM QgS Qoa Qtu.
Import Qyn QQI QdJk QkZ QbBT Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qbm QaH QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq Qae Qaf Qaa QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 SiteTracker Qet QawQ.
Import QawT QawS Qeo QawU QawK Qfh QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Q7e QmF QnH QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf QuC Qnv Qxi Qyy Qrk Qzt QfQ QwS Qes QAT QXf Qbx QrY Qjk Qie Qad QJ2 QyQ QRY.
Import Qba Qi8 Qlp QbV Qap QkI FrameIterationWork QaK Qa1 QdKv.
Import Qs1 Qdi Qcp Qxm Qt6 QiN Qacy QCX QzO QX6.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QY QxG Qds Qbu Qac Qay QaV QaZY Qbm QKN QaN Qda QaB QaX Qsb QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QaCw Qag Qsc QbBS Qab QbC.
Import QN QT QcL QJ Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
 
Import Qtc QE2 Qtb Qa5g QasB Q4J QDv QX6 Qqx Qa3L.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Qjm QfS QjY Qak Qde QV0 Qb65 Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Import Qo0 Qeq QdKz QbEA QawT QawS Qb8u Qc58 Qc59 Qb90 Qb8x Qb8y Qb8w Qvv QoX QawP Qd0 Ql1 Qase Qug Q3l QX6 QdKy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb8t QY Qb8z QGA QuP QbB Q3x QvQ QdL0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation YB3:=(Yi guestFn_htab_union_into).
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Import QdW1 QdW2.
Lemma miss_credit {F}(initial u2 w2:state 64 F)owns bs ts arr o b flag key src:mapped u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->Yf4k owns bs ts arr o b key src(Yl u2) ->evaluate(miss_arm,u2)=(None,w2) ->forall locals2 dw,mapped initial ->reached QG.entry_call initial YB3(set_locals locals2(dec_clock w2)) ->FLOOKUP(locals w2)(strlit "binner")=Some(ValWord dw) ->FLOOKUP locals2(strlit "dst")=Some(ValWord dw) ->FLOOKUP locals2(strlit "src")=Some(ValWord src) ->QcT.YbM(set_locals locals2(dec_clock w2))YB3(union_allowance inner_limit).
Proof.
intros M2 Lb Ls Arm Br.
pose proof(proj1 M2)as C2.
unfold miss_arm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YV9,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|];[discriminate Br|].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yl x0=Yl u2)by(rewrite Fx;reflexivity).
destruct(Yf4n x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf53 x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
 
assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(Ycw x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YB in Cw;lia. }
destruct(Y00 x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybd x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YZ q c n ->YB c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
 
pose proof(YQ _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yh)by exact(proj1 Mw1).
unfold YeIX in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf52 w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YHN x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YHN w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhc w1(Yx rb)(n2w 20*n2w 8)%w Q).
{ apply(YVq w1 _ _ P Q);[|apply(Y3L x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Yst x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:Yh6 w1(Yx qt)key)by(apply(YeIU x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YCU w1 rb)by exact(YX7 x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf51 w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
intros locals2 dw Mi Ren Ldw Ld Lsr.
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
subst dw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
set(old':=pre++YdD rb new::post).
assert(ReadyD:YaB fs stop dst).
{ apply(Yst w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
destruct(Ykln fs stop owns bs ts arr old' (dst::others)qs T2(or_intror Iqs))as(n&Cell&Le).
exact(inner_credit initial fs _ stop owns bs ts arr old' []dst others qs n Mi Ren eq_refl
ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Cell Le).
Qed.
End QdW3.
Module QdW4.
Import QYq QaY Qaw Qah Qbe QfI Qbc QxG Qds Qbu Qay QaV QaZY QKN Qda QaX Qsb QaL QA1 QIu QtH QarK Qcl QaT QcP QaCw Qag Qsc QbBS QbC.
Import QcL Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 QbM QgS Qoa Qtu.
Import Qyn QQI QdJk QkZ QbBT Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qbm QaH QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq Qae Qaf Qaa QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 SiteTracker Qet QawQ.
Import QawT QawS Qeo QawU QawK Qfh QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Q7e QmF QnH QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf QuC Qnv Qxi Qyy Qrk Qzt QfQ QwS Qes QAT QXf Qbx QrY Qjk Qie Qad QJ2 QyQ QRY.
Import Qba Qi8 Qlp QbV Qap QkI FrameIterationWork QaK Qa1 QdKv.
Import Qs1 Qdi Qcp Qxm Qt6 QiN Qacy QCX QzO QX6.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QY QxG Qds Qbu Qac Qay QaV QaZY Qbm QKN QaN Qda QaB QaX Qsb QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QaCw Qag Qsc QbBS Qab QbC.
Import QN QT QcL QJ Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
 
Import Qtc QE2 Qtb Qa5g QasB Q4J QDv QX6 Qqx Qa3L.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Qjm QfS QjY Qak Qde QV0 Qb65 Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Import Qo0 Qeq QdKz QbEA QawT QawS Qb8u Qc58 Qc59 Qb90 Qb8x Qb8y Qb8w Qvv QoX QawP Qd0 Ql1 Qase Qug Q3l QX6 QdKy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb8t QY Qb8z QGA QuP QbB Q3x QvQ QdL0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation YB3:=(Yi guestFn_htab_union_into).
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Import QdW1 QdW2 QbJ QdW3 QdL1.
Theorem round_credit {F}(initial s:state 64 F)owns bs ts arr o b site c args ls rt:mapped s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->YQk owns bs ts arr o b(Yl s) ->lreach YWP s site c ->YN site(strlit "htab_union_into")args ->QJ.entry_call c(strlit "htab_union_into")args YB3 ls rt ->mapped initial ->reached QG.entry_call initial YB3(set_locals ls(dec_clock c)) ->QcT.YbM(set_locals ls(dec_clock c))YB3(union_allowance inner_limit).
Proof.
intros Map Lo Lb Inv At Call Into;pose proof(proj1 Map)as C.
unfold YWP in At.
destruct(Qeq.lreach_first _ _ _ _ At)as[(-> &_)|(q&u&Edge&Tail)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeIm s _ _ _ C A)as(-> &aw&idx&Ho&Lt&Li)end.
destruct(YeIo _ _ _ _ Tail Call)as((w&G&Nz) &Reach).
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;rename B into Run;try rename fin into u0;rename rv into v end.
assert(Same:Yl u0=Yl en)by exact(YCt(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb8v.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Run(Map:mapped en)).
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf4n x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf4m x0 h owns bs ts arr old others ow Tx Co)as(q1&_&Aq&Rq).
destruct(Yf4l x0 h q1 Rq)as(keys&stride&K&S0);rewrite Aq in K,S0.
assert(Ien:Y7J en ow Src)by exact(Yf4V x0 en ow Src Dm Mm Iv).
destruct(Yf4g en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S0)Ien Run)as[Ev|(key&src&Ev&Psrc&Krow)].
{ exfalso;apply Nz;cbn[YeIk eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE,Ev in G.
cbn in G;injection G as<-;reflexivity. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Ls:FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src]))by(cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ev;reflexivity).
assert(Arm:Yf4k owns bs ts arr o b key src(Yl u)).
{ destruct(Yf4n en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf4o en x0 _ _ Dx Mx Krow)]. }
clearbody u;clear At Tail Edge Run Same Krow Ev.
unfold YKS in Reach.
destruct(Qeq.lreach_first _ _ _ _ Reach)as[(-> &_)|(q2&u1&Edge2&Rest)];[destruct Call as[Bad _];discriminate Bad|].
inversion Edge2;subst.
match goal with A:QJ.entry_call u _ _ _ _ _|-_=>destruct(Yf4q u _ _ _(proj1 Mu)A)as(-> &bw' &key' &Lbw&Ek&Lt2&Lk2)end.
match goal with B:evaluate(_,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(eg:=entry)in B;rename B into Run2;rename fin into g0;rename rv into m end.
assert(Fg:Yl g0=Yl eg)by exact(Yx2 eg g0 _(proj1 Mu)Run2).
match goal with H:shape_of m=Comb _|-_=>destruct(YHR m H)as(f&val&Em)end.
set(z1:=set_var(strlit "m")m(set_locals(locals u)g0))in*.
unfold YeIf in Rest.
destruct(Qeq.lreach_first _ _ _ _ Rest)as[(-> &_)|(q3&u2&Edge3&Rest3)];[contradiction|].
inversion Edge3;subst.
match goal with H:lreach _(set_var _ ?z _)_ _|-_=>set(z2:=set_var(strlit "binner")z z1)in*end.
assert(M2:mapped z2)by exact(YQ _ _ _ _ Run2(Mu:mapped eg)).
assert(F2:Yl z2=Yl u)by(change(Yl g0=Yl u);rewrite Fg;reflexivity).
assert(L2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals z2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold z2,z1;rewrite Y5u by congruence;rewrite Y5u by congruence;reflexivity. }
assert(Lm:FLOOKUP(locals z2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold z2,z1;rewrite Y5u by discriminate;rewrite Yf4u;reflexivity. }
clearbody z2.
destruct(Qeq.lreach_first _ _ _ _ Rest3)as[(-> &_)|(q4&w2&Edge4&Rest4)];[contradiction|].
inversion Edge4;subst.
{ exfalso;exact(YkmH _ _ _ _ _ branch_calls Rest4 Call). }
match goal with H:evaluate(If _ _ _,z2)=(None,w2)|-_=>rename H into Br end.
destruct(Qeq.lreach_first _ _ _ _ Rest4)as[(-> & ->)|(q5&w5&Edge5&_)];[|inversion Edge5].
destruct Call as(_& <-).
pose proof(YQ _ _ _ _ Br M2)as Mw.
destruct(Yf4r w2 _ _ _(proj1 Mw)Into)as(_&dw&sw&Ldw&Es&Ld&Lsrc).
assert(Lw:FLOOKUP(locals w2)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord src])).
{ rewrite(Ybi(strlit "s")(If YPa miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))))eq_refl _ _ _ Br Logic.I),L2 by discriminate;exact Ls. }
assert(sw=src)by(cbn[eval]in Es;rewrite Lw in Es;injection Es as<-;reflexivity);subst sw.
intros Mi Ren.
change(evaluate(If YPa miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m")))),z2)=(None,w2))in Br.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br.
assert(Gd:eval z2 YPa=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0)))by(unfold YPa;cbn[eval];rewrite Lm;reflexivity).
rewrite Gd in Br;destruct(word_cmp Equal f(n2w 0))eqn:Fz.
- refine(miss_credit initial z2 w2 owns bs ts arr _ _(n2w 1)key src M2 _ _ _ Br ls dw Mi Ren Ldw Ld Lsrc);[|rewrite L2 by discriminate;exact Ls|rewrite F2;exact Arm].
rewrite L2,Lu by discriminate;exact Lb.
- change(evaluate(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))),z2)=(None,w2))in Br.
destruct(YcY _ _ _ _ Br)as(zv&EvalZ& ->).
cbn[eval]in EvalZ;rewrite Lm in EvalZ;change(Some(ValWord val)=Some zv)in EvalZ;injection EvalZ as<-.
assert(Edw:dw=val)by(rewrite Yf4u in Ldw;injection Ldw as ->;reflexivity).
subst dw.
assert(Ebw:bw'=bw)by(rewrite Lu in Lbw by discriminate;rewrite Lb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YHN x0 h others v/\~Src v/\v<>Yx q1)in Ov.
destruct(Y00 x0 h owns bs ts arr old others bw Tx Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Values:Yrw x0 bw P).
{ pose proof(Yf4h x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Ov). }
assert(Oven:Yrw eg bw P)by(apply(Yf4s x0 eg bw P);[rewrite Fx,<-Fu;reflexivity|exact Values]).
assert(F1:f=n2w 1).
{ destruct(YK0 eg g0 _ Run2)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YMX eg g0 bw key' val P(proj1 Mu)Lt2 Lk2 Oven Run2)as((q&Iq&Aq2&Bq&Rq2) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(Ykln x0 h owns bs ts arr old others qs Tx Iqs)as(n&Cell&Le).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[Ip|[<-|Ip]];[left;exact Ip|exfalso;apply NSrc;rewrite<-Aq2,Aqs;exact Psrc|right;exact Ip]. }
rewrite Eoth in Tx.
lazymatch type of Ren with reached _ _ _ ?st=>set(en2:=st)in*end.
assert(Fx0:Yl en2=Yl x0)by(change(Yl z2=Yl x0);rewrite F2,Fu;exact(eq_sym Fx)).
refine(inner_credit initial x0 en2 h owns bs ts arr old o1 q o2 qs n Mi Ren Fx0 _ _ Peer ltac:(rewrite Bqs,Bq;reflexivity)Rq2 Tx _ Le).
+unfold Ya;rewrite Aqs;exact Lsrc.
+unfold Ya;rewrite Aq2;exact Ld.
+change(Yj(Yl en2) (Yx qs)24=panSem.Word n);rewrite Fx0;exact Cell.
Qed.
End QdW4.
Module QdW5.
Import QYq QaY Qaw Qah Qbe QfI Qbc QxG Qds Qbu Qay QaV QaZY QKN Qda QaX Qsb QaL QA1 QIu QtH QarK Qcl QaT QcP QaCw Qag Qsc QbBS QbC.
Import QcL Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 QbM QgS Qoa Qtu.
Import Qyn QQI QdJk QkZ QbBT Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qbm QaH QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq Qae Qaf Qaa QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 SiteTracker Qet QawQ.
Import QawT QawS Qeo QawU QawK Qfh QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Q7e QmF QnH QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf QuC Qnv Qxi Qyy Qrk Qzt QfQ QwS Qes QAT QXf Qbx QrY Qjk Qie Qad QJ2 QyQ QRY.
Import Qba Qi8 Qlp QbV Qap QkI FrameIterationWork QaK Qa1 QdKv.
Import Qs1 Qdi Qcp Qxm Qt6 QiN Qacy QCX QzO QX6.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QY QxG Qds Qbu Qac Qay QaV QaZY Qbm QKN QaN Qda QaB QaX Qsb QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QaCw Qag Qsc QbBS Qab QbC.
Import QN QT QcL QJ Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKE Qe4 Qni Qke Qnx.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
 
Import Qtc QE2 Qtb Qa5g QasB Q4J QDv QX6 Qqx Qa3L.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Qjm QfS QjY Qak Qde QV0 Qb65 Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Import Qo0 Qeq QdKz QbEA QawT QawS Qb8u Qc58 Qc59 Qb90 Qb8x Qb8y Qb8w Qvv QoX QawP Qd0 Ql1 Qase Qug Q3l QX6 QdKy.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb8t QY Qb8z QGA QuP QbB Q3x QvQ QdL0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation YB3:=(Yi guestFn_htab_union_into).
Local Abbreviation set_body:=(Yi guestFn_htab_set).
Import QdW1 QdW2 QdW4 QdL1.
Theorem merge_union_credits {F}(initial x:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial merge_program x ->YhE x hp owns bs ts arr old others ->YSW x hp old others Src bs ts bw ow ->Yb2 merge_program x YB3(union_allowance inner_limit).
Proof.
intros M At T S;pose proof(YP _ _(proj1 M)_ _ At)as Cx.
intros u res t k Ru Mu;pose proof(Yn _ _ _ _ _ _ At Ru)as Root;revert res t k.
destruct(Yklx x YB3 u Cx(proj2(proj2 union_shape))Ru)as[L|(site&c&args&ls&rt&L&Here&En& -> &_)];[exfalso;exact(Ykm1 x u L)|].
assert(Ns:Ykm2 site=true)by(destruct site;try reflexivity;contradiction).
destruct(direct_credits initial x hp owns bs ts arr old others site c M At T Ns L)as[(off&_&_&H)|_];[exact(H args ls rt Here En Root)|].
destruct(YkmL initial x hp owns bs ts arr old others Src bw ow site c M At T S Ns L)as[(off&I& ->)|(y&Ry&Sy&Ly)].
{ destruct(direct_credits initial x hp owns bs ts arr old others(YAs off)c M At T Ns L)as[(off2&_&_&H)|(y&Ry& (h&o2&Ty) &Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(tail_entry y _ c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&_&_&_&_& [(E&_)|(v&_&Lw)]);[rewrite merge_stage_shape in E;discriminate E|].
pose proof(Yklp _ _ _ _ _ Lw loop_fields)as X.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute in X;discriminate X. }
destruct(tail_entry y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o&b&Eo&_&Eb&Re& [(-> &_)|(v&Ev&Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(YkmK y owns bs ts arr others Src bw ow o b Sy Eo Eb)as(Io&Ib&Inv0).
destruct(Qb8z.load_word _ _ v Ev)as(v0& ->).
set(e:=set_var(strlit "bouter")b(set_var(strlit "outer")o y))in*.
set(e2:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord v0)e))in*.
assert(R2:reached merge_program x storage_loop e2).
{ refine(Yn _ _ _ _ _ _ Ry(Yn _ _ _ _ _ _ Re _)).
rewrite merge_stage_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(dec_run _ _ _ _ _ _ Ev eq_refl)]|exact(dec_run(strlit "i")One(Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl)]|apply seq_left_run]. }
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M At).
assert(C2:code e2=Yh)by exact(YP _ _ Cx _ _ R2).
assert(Lo2:FLOOKUP(locals e2)(strlit "outer")=Some o)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Lb2:FLOOKUP(locals e2)(strlit "bouter")=Some b)by(unfold e2,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(proj2 YkmM)in Lw.
set(Inv:=fun st:state 64 F=>reached storage_loop e2 storage_loop st/\YQk owns bs ts arr o b(Yl st)).
assert(Body:forall st w,reached storage_loop e2 storage_loop st ->eval st(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock st<>0 ->reached storage_loop e2 storage_body(dec_clock st)).
{ intros st w R G Nz Ck;eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G Nz Ck)]. }
assert(I0:Inv e2)by(split;[apply reached_root|exact Inv0]).
assert(Step:forall a z r w,Inv a ->eval a(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))=Some(ValWord w) ->w<>n2w 0 ->clock a<>0 ->evaluate(storage_body,dec_clock a)=(r,z) ->(r=None \/r=Some panSem.Continue) ->Inv z).
{ intros a z r w(Ra&Ia)G Nz Ck Run Nr.
pose proof(Body a w Ra G Nz Ck)as Rb.
split;[eapply reached_child;[exact Ra|exact(Yvh _ _ _ _(l_wnext _ _ _ _ _ _ G Nz Ck Run Nr))]|].
refine(proj1(YhWM merge_program x owns bs ts arr o b Cx(fun u v r' flag key src Ru=>Yf4x initial owns bs ts arr _ _ M(Qb8y.miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(Yn _ _ _ _ _ _ At Ru))
(dec_clock a)z r(Yn _ _ _ _ _ _ R2 Rb)_ _ Run _ Ia)).
*rewrite(Yf4b e2(dec_clock a)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf4b e2(dec_clock a)_ C2 Rb(or_intror eq_refl));exact Lb2.
*destruct Nr as[-> | ->];exact Logic.I. }
destruct(Ykll _ _ e2 Inv site c I0 Step Lw)as[(-> &_)|(st&w& (Rs&Is) &G&Nz&Ck&Lr)].
+contradiction.
+pose proof(Body st w Rs G Nz Ck)as Rb.
refine(round_credit initial(dec_clock st)owns bs ts arr o b site c args ls rt(path_mapped _ _ _ _ Mx(Yn _ _ _ _ _ _ R2 Rb))_ _ Is Lr Here En M Root).
*rewrite(Yf4b e2(dec_clock st)_ C2 Rb(or_introl eq_refl));exact Lo2.
*rewrite(Yf4b e2(dec_clock st)_ C2 Rb(or_intror eq_refl));exact Lb2.
Qed.
End QdW5.
Module QdW6.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation listing:=(listed(Ykfq++Ykfo)).
Import Qtc QE2 Qtb Qa5g QasB Q4J QDv QX6 Qqx Qa3L.
Open Scope N_scope.
Import QdKy.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
 
Definition merge_callee(x:N)(f:mlstring):option N:=if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 6349299548827 else None.
Definition merge_step:N:=7605162226600.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->f<>strlit "htab_set" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N S;destruct(decide _)as[E|_];[contradiction|].
do 3(destruct(decide _)as[->|_];[injection H as<-;vm_compute;reflexivity|]).
destruct(decide _)as[E|_];[contradiction|discriminate].
Qed.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k/\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m/\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
Definition priced_merge x m:=100+5*x+(merge_step+x)*m.
Section Budget.
Context {F:Type}(s:state 64 F)(n:N).
Lemma priced_env:Yb2 merge_program s YyL n ->@YiD F merge_program s(merge_callee(n)).
Proof.
intros Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as<-|contradiction].
assert(E:p=YyL).
{ assert(D0:FLOOKUP Yh(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YyL,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _<- _;reflexivity. }
subst p;exact Sites.
- destruct(decide(f=strlit "htab_set"))as[->|S].
+vm_compute in D;injection D as<- <- <-.
change(Some 6349299548827=Some k)in P;injection P as<-.
exact(Ye1 _ _ _ _(QdVx.YlCl F)).
+exact(Ye1 _ _ _ _(YLT _ _ _ _ _ D(merge_listing f k _ P N S))).
Qed.
Lemma price_round:Yb2 merge_program s YyL n ->Yb2 merge_program s merge_round(merge_step+n-4).
Proof.
intros Sites;destruct(round_quote(n))as(k&Q&Le).
intros u r t j At M E Good W.
pose proof(YRt merge_program s no_marks _ _ _(priced_env Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma price_stage M:Yb2 merge_program s YyL n ->outer_entries s M ->Yb2 merge_program s merge_stage(20+(merge_step+n)*M).
Proof.
intros Sites Outer u r t k At Map;revert r t k.
assert(Go:QcT.YbM u merge_stage(20+(merge_step+n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+n)in*.
assert(Exact:QcT.YbM u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply Ykhl;intros v V.
destruct(Outer u v At V)as(c& -> &Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply Ykhl;intros z Z;cbn[eval]in Z;injection Z as<-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in*.
assert(Mx:mapped x)by exact Map.
apply(YHh _ finish _ 2 x Mx);[|exact(@Ye8 F _ YLT finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(Ye7n c)Le)].
refine(@Ye7o F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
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
Theorem priced_merge_work M:mapped s ->Yb2 merge_program s YyL n ->outer_entries s M ->QcT.YbM s merge_program(priced_merge n M).
Proof.
intros Map Sites Outer r t j E Good W.
set(k:=20+(merge_step+n)*M).
destruct(program_quote k(n))as(m&Q&Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply YTQ;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as<- <-;exact(price_stage M Sites Outer). }
pose proof(YRt merge_program s(stage_mark k)_ _ _(priced_env Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold priced_merge,k in*;lia.
Qed.
End Budget.
End QdW6.
Module QdW7.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QEU QaE Qat Qah Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h Qcf Qao Qbj QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qax Qmw QGR QTk QGG QP8 Qb1 Qar Qez Qbm Qaw QZA Qc5 QHT Qdg QbE Qmn Qkr QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qgg Qc6 Qdn Qjm QZ QWd Qda QiT QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qn7 QT QU Qca Qan QuR Qmr Qq2 Qai Qc2 QvP QeT QdQ QjR Qae Qay QtJ QNy Qlo QaH Qa3 Qaq QaP QW4 Qi9 QeD Qbp QjF QaV Qck Qac QbN Qkj Qad Qw1 QiB QTl QvE QAV Qaf QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QQb QnM Qqw Qls Qmm Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qaa Qdq Q34 QRJ QQm QcF QbT Qxt Qlg QBL Qbz QaM Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 QfJ QBT QB0 QuA Qfm Qn0 Qcj QlS QyY Qij Qr4 Qqt QRt Q6u QLG Q1V QoO QR5 QNU QNX Q7k Qd3U Qd3S QJM QlZ QgV QE2 Q7I Qa5f Q4J QaR QaW Qa9 Qbq QaQ Qas QaI QdBW QAq QdJX QdJY QaE4 QA5 Qaxx QdJW QwU QsT Qu4 QdJi QdJj Q1n Qd3T Qcnq QdKy QdL2 QdL1 QdL6 Qvv Qb90 Qo0 QCD QXo.
Open Scope N_scope.
Import QdUo QdUn QdU5 QdU6 QdL7 Qfg QdUl QY QlZ QgV.
Import finite_map.
Import mlstring.
Import QdUp QdUq Q3l QX6 Qab.
Import words.
Import QdW5 QdW1 QdW6 QdMF Qel Qe4 Qim QdLE QdMJ Qfg.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls merge_program YkmO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Definition YlCp:N:=Eval vm_compute in priced_merge(union_allowance inner_limit)inner_limit.
Lemma YlCq:priced_merge(union_allowance inner_limit)inner_limit=YlCp.
Proof. vm_compute;reflexivity. Qed.
Theorem YlCr:covered_starts(fun _ _ s0 k=>forall sys s,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys merge_program s ->QcT.YbM s merge_program YlCp).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Ykt6 YcZ Yfy))).
intros input ctxt s0 k(Facts&Seeds)sys s Root At.
unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&_).
destruct(Seeds sys s Root At)as(bs&tx&arr&extra&H&Old&hp&old&others&Src&bw&ow&T&Fc&_).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(merge_union_credits _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as Un.
destruct(YkmN _ s hp _ bs tx arr old others Src bw ow M Site T Fc)as(_&Outer).
rewrite<-YlCq.
exact(priced_merge_work s(union_allowance inner_limit)inner_limit(path_mapped _ _ _ _ M Site)Un Outer).
Qed.
Definition YlCs:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)YsO sys ->Yb2 YsO sys merge_program YlCp).
Theorem YlCt:YlCs.
Proof.
refine(YbT _ _ _ YlCr).
intros input ctxt s0 k H sys Rs s r t j R _ E Good W;exact(H sys s Rs R r t j E Good W).
Qed.
Local Set Printing Width 300.
Print YlCp.
End QdW7.
Module QdW8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbJ QT3 Qvy QUb QUw QUc QUd Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa2i Qa6T Qa5 Qvy Qa0h Qa1b Qa24 QaG Qa5m Qa6U QCG Qa6d QQJ Qa6e Qa6f Qay QZ Qdr.
Import alignment.
Import QA2 Qpm Qbb QtN Qa6C QbM QCt QdP Qdf Qsw Qa0t Qa5B Qa2j.
Import QaN QJ Qa6g Qa6h Qa6j Qak QN Qa2u.
Import Qa6n Qa6k QoK QU QT QQ Qbk Qaa Qah QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ QtN Qa5U QUR Qx8 Qa6e Qa2j Qa5p Qbk Qa5B QU Qa5o Ql4.
Import QcY Qap QjU Qzz QY Qak MessageFields.
Import Qa6o.
Import panSem.
Import QN QT QU Qak QY Qah QQ Qay QaN Qdr Qgd QaY QJ Qsk Ql4 QcY Qab Qa6g Qa6h QoK Qa6p Qa6q.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YlCu:=881.
Theorem YlCv {F} (s t:state 64 F)ev balance q r:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->eval s(Ya9(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord r]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3t,s)=(None,t) ->exists left,memory t(ev+n2w 64)%w=panSem.Word left/\w2n left+pair_fee(w2n q)=w2n balance/\w2n q<=YlCu.
Proof.
intros C Ev Gas QR Fits Cap E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Run&_& ->).
change(match eval s Yb3s with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb3v s q r QR)in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Y05 entry mid ev balance(n2w(pair_fee(w2n q)))ret Ev eq_refl Gas Run)as(left&Cell&Eq)end.
rewrite w2n_n2w,N.mod_small in Eq by exact Fits;exists left;split;[exact Cell|split;[lia|unfold pair_fee in Eq;unfold YlCu;lia]].
Qed.
Lemma YlCw {F} (charge paid at_call:state 64 F)ev balance q rem pc ls rt:code charge=Yh ->FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev) ->eval charge(Ya9(strlit "ev")64)=Some(ValWord balance) ->FLOOKUP(locals charge)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->pair_fee(w2n q)<dimword 64 ->w2n balance<=30002500 ->evaluate(Yb3t,charge)=(None,paid) ->evaluate(length_guard,paid)=(None,at_call) ->entry_call at_call(strlit "bn254_pairing_check")Yb3x pc ls rt ->pc=Yi guestFn_bn254_pairing_check/\Ya(set_locals ls(dec_clock at_call)) (strlit "n_pairs")q/\w2n q<=YlCu.
Proof.
intros C Ev G QR Fit Cap E Guard Entry;pose proof(Yb3y _ _ Guard);subst at_call.
destruct(YlCv _ _ _ _ _ _ C Ev G QR Fit Cap E)as(left&_&_&Bound).
assert(Loc:locals paid=locals charge)by(exact(proj1(Qa0.YxZ _ _ _ _ E))).
destruct Entry as(vs&Args&Look&_).
change(Yb3x)with([panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)]);RField 0(Var Local(strlit "qr"))]:list(exp 64))in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval paid(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 88)])))as[ptr|]eqn:ReadPtr in Args;[|discriminate Args].
assert(Q:eval paid(RField 0(Var Local(strlit "qr")))=Some(ValWord q))by(cbn[eval];rewrite Loc,QR;reflexivity).
rewrite Q in Args;injection Args as<-.
assert(Decl:FLOOKUP Yh(strlit "bn254_pairing_check")=Some([(strlit "pairs",One);(strlit "n_pairs",One)],(Yi guestFn_bn254_pairing_check,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(evaluate_code_invariant _ _ _ _ E),C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Bound]].
Qed.
Definition YlCx {F} (s:state 64 F):=exists ev balance q rem,code s=Yh/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya9(strlit "ev")64)=Some(ValWord balance) /\
FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) /\
pair_fee(w2n q)<dimword 64/\w2n balance<=30002500.
Definition YlCy {F} (s:state 64 F):=forall caller,caller_path Yb4E YAK caller Yn3 s ->exists charge paid,YlCx charge/\evaluate(Yb3t,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Definition YlCz {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
eval s(Ya9(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=30002500.
Lemma YlD0 {F} (s t:state 64 F):Yy t=Yy s ->memaddrs t=memaddrs s ->YlCz s ->YlCz t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yy in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ya9 in Read|-*;cbn[eval]in Read|-*.
rewrite(YdC s _ _ _ Ev)in Read;rewrite(YdC t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem YlD1 {F} (s caller:state 64 F)n:mapped s ->Yb52 s n ->w2n n<=2^32 ->YlCz s ->caller_path Yb4E YAK caller Yn3 s ->exists charge paid,YlCx charge/\evaluate(Yb3t,charge)=(None,paid) /\
evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb54 _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(YlD0 s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb4k;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
Definition YlD2 {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\
memaddrs s(msg+n2w 96)%w/\Yj s msg 96=panSem.Word n/\
memaddrs s(ev+n2w 64)%w/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma YlD3 {F} (s:state 64 F):mapped s ->YlD2 s ->YlCy s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(YlD1 s caller n M).
- exists msg;split;[exact(YeI _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybe st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(YeI _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg/\
Yj s msg 96=panSem.Word n/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=30002500.
Lemma frame_values_preserved {F} (s t:state 64 F):Yy t=Yy s ->frame_values s ->frame_values t.
Proof.
intros Fm(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap);unfold Yy in Fm;injection Fm as Mem Gl.
exists ev,msg,n,gas;unfold Yj in*;rewrite Mem,Gl;auto 8.
Qed.
Theorem YlD4 {F} (s:state 64 F):mapped s ->frame_values s ->YlCy s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWL s(Yfs(strlit "ev")112)_ v(YdC s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0R _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWL st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybe st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb52 s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybe st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb54 _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yy in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5E charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(YlD3 s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End QdW8.
Module QdW9.
Import Base.
Import finite_map.
Import string.
Import words.
Import mlstring.
Import panSem.
Import Qa3b QUd Qa2v Qa3Z QUc QT3 Qa2Z Qa2d Qa24 Qa2u QcB QjZ QbM Qat QbR Qv8 QcT QU Qa9p Qa9y Qa3c QAk Qa3X Qa3W.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbJ QT3 Qvy QUb QUw QUc QUd Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa6V Qa6W Qa6X.
Import alignment.
Import Qa6Y Qa6a Qa6X Qa6b Qa6c Qa6Z Qbp Qa6C QbM QcS QaA1 Qa9s QaA0 Qa6e Qa6d Qa6f Qa6T QCG Qau QSV.
Import Parameters SourceSemantics.
Import Qh0 QaA2 Qa6U Qvy QaL QaJL QtM QaJN QaJM Qad QZ QaJO Qa9z.
Import Base Classical.
Import words alignment.
Import list.
Import asm.
Import SourceSemantics.
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qwx Qw9.
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Import QcB Qa5U QdJl QnX Qbp Qa6A Qa3d Qa69 Qa6C Qa6e QSV Qa9z QdJr QdJs Qa3b.
Open Scope N_scope.
Local Opaque evaluate source_work.
 
Definition YlD5:list step:=[Row 60 "fq_poly_submul" [top;top;(0,2^300);(0,12);(0,12)]].
Definition YlD6:state2:=List.fold_left(take trial_text)YlD5 YkcN.
Definition YlD7:N:=586759.
Example rotate_checked:option_map rc(plan_price trial_text YlD6 420 Yaii[])=Some YlD7.
Proof. vm_compute;reflexivity. Qed.
Lemma YlD8 F:good F YlD6.
Proof. unfold YlD6;apply(plan_good F trial_text(trial_text_ok F));exact(YkcP F). Qed.
Lemma YlD9 {F} (st:state2)n p c:good F st ->option_map rc(plan_price trial_text st n p[])=Some c ->@Yci F YI p c.
Proof.
intros[Env All]B0;unfold plan_price in B0;intros s r t k M E Nt W.
destruct(price _ _ n p[])as[o|]eqn:B;[|discriminate B0];injection B0 as<-.
exact(proj1(price_sound _ _ n F(known_ok F _ _ Env All) (any_loop_ok F trial_text(trial_text_ok F)_ Env)p s[]o M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma YlDA {F}:@Yci F YI Yaii YlD7.
Proof. exact(YlD9 YlD6 420 Yaii YlD7(YlD8 F)rotate_checked). Qed.
Local Opaque YlD7.
Definition YlDB:N:=1+(913789+YlD7).
Definition YlDC:N:=1000+YlDB.
Theorem YlDD {F} (s:state 64 F)a b qb n lead inv v:n<13 ->YaUF lead inv ->YAo a b ->YAo qb a ->YAo qb b ->YbOq s a b qb n lead inv ->FLOOKUP(locals s)(strlit "d0")=Some v ->YZf s a 13 v ->QcT.YbM s YKt YlDB.
Proof.
intros N Inv AB QA QB Ctx Slot Cert;destruct(Yaio s a v Slot Cert)as[fuel Index].
apply(YHh(panLang.While YQH division_iteration)Yaii 913789 YlD7 s(proj1 Ctx)).
- exact(YbPI s a b qb n lead inv fuel 913789 reflected_full_division N Inv AB QA QB Ctx Index).
- exact(@YlDA F).
Qed.
Section Sharp.
Context {F:Type}.
Variable before finish start:N.
Definition YlDE:=YI YMD+(YI YMD+(before+YlDC))*14.
Hypothesis Before:@Yci F YI(before_mark YazN YEo)before.
Hypothesis Finish:@Yci F YI Yb3g finish.
Hypothesis Start:@Yci F YI(before_mark Yb3e Qa6C.inverse_body)start.
Local Opaque YEo YKt YaW YC6 source_work evaluate.
Lemma YlDF(s t:state 64 F)r k:mapped s ->YbOy s ->evaluate(YEo,s)=(r,t) ->r<>Some TimeOut ->source_work YI YEo s=Some k ->k<=before+YlDC.
Proof.
intros M Arrays E Good W.
pose proof Before as Prefix.
destruct(Yb3Q _ _ _ _ inverse_normal_tail s)as[[BE BW]|(u&Path)].
- pose proof(Prefix _ _ _ _ M(eq_trans BE E)Good(eq_trans BW W));unfold YlDC,YlDB in*;lia.
- destruct(Yb3P _ _ _ _ _ Path _ _ E)as(last&Run).
destruct(YaL YI YKt u)as(j&J).
destruct(Yao2 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(Prefix _ _ _ _ M PE ltac:(discriminate)PW)as Paid.
destruct(YbOz _ _ M Arrays Path)as(n&Inputs).
destruct Inputs as(a&b&qb&x&y&tmp&lead&inv&v&Small&Inv&AB&QA&QB&C&D&Deg&_).
pose proof(YlDD u a b qb n lead inv v Small Inv AB QA QB C D Deg r last j Run Good J)as Suffix.
unfold YlDC,YlDB in*;lia.
Qed.
Lemma YlDG(s t:state 64 F)r k:mapped s ->YbPQ s ->evaluate(YMD,s)=(r,t) ->r<>Some TimeOut ->source_work YI YMD s=Some k ->k<=YlDE.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPQ st/\n=1+YWu st).
assert(B:k<=YI YMD+(YI YMD+(before+YlDC))*(1+YWu s)).
{ eapply(Ynt YI YazJ YEo inv(before+YlDC));[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcA7 _ _ _ _ _ _ _ Init)as At.
assert(A:YbOy(dec_clock st))by(apply YbPR;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YlDF(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb02 _ _ _ Run)].
exists(1+YWu u);split.
- pose proof(YbPO(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YWu(dec_clock st)=YWu st).
{ unfold YWu;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YaiN;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YQ _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPT(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold YlDE;pose proof(YazL s);nia.
Qed.
Local Opaque YMD Yb3g.
Lemma YlDH(s t:state 64 F)r k:mapped s ->YbPQ s ->evaluate(Yb3f,s)=(r,t) ->r<>Some TimeOut ->source_work YI Yb3f s=Some k ->k<=1+YlDE+finish.
Proof.
intros M I E NT W;rewrite Yb3h in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(YMD,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaL YI YMD s)as(j&J).
pose proof(YlDG _ _ _ _ M I Loop NT J);rewrite<-!Ya7,J in W;injection W as<-;change(1+j<=1+YlDE+finish);lia.
- destruct(YaL YI YMD s)as(j&J).
pose proof(YlDG _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaL YI Yb3g mid)as(h&H).
pose proof(Finish mid r t h(YQ _ _ _ _ Loop M)E NT H).
rewrite<-!Ya7,J,H in W;injection W as<-;change(1+(j+h)<=1+YlDE+finish);lia.
Qed.
Theorem YlDI(s t:state 64 F)r k:mapped s ->YcAA s ->evaluate(Qa6C.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI Qa6C.inverse_body s=Some k ->k+1<=start+(1+YlDE+finish).
Proof.
intros M Init E NT W;exact(Yb3d _ _ _ _ start(1+YlDE+finish)s r t k Yb3i Start ltac:(lia)
(fun u P Mu r' t' j=>YlDH u t' r' j Mu(Init u P))M E NT W).
Qed.
Theorem YlDJ(s t:state 64 F)r k:mapped s ->evaluate(Qa6C.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YI Qa6C.inverse_body s=Some k ->k+1<=start+(1+YlDE+finish).
Proof.
intros M E NT W;apply(YlDI s t r k M);try assumption.
intros u Path;destruct(YcAI s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YQr List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbPW st u hp Map Ptr Init)as Dom.
assert(Space:Yb2u hp).
{ split;[exact(proj1(YCp _ Dom))|split;[rewrite(YcAK hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YL2 hp Dom)]]. }
refine(YcAC u hp _ Space(Yb3m st u hp(YcAM st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YSF _ _ _ _ _ Init _ _(reached_root Yb2x st))).
Qed.
End Sharp.
Definition YlDK:N:=Eval vm_compute in start_price+(1+YlDE before_price+finish_price).
Print YlDK.
Section Sound.
Context {F:Type}.
Local Opaque YK4 YaW YkcN.
Theorem YlDL:@Yci F YI(Yi guestFn_fq12_inv)YlDK.
Proof.
pose proof(f_equal(fun a=>fst(fst a))straight_checked)as A;pose proof(f_equal(fun a=>snd(fst a))straight_checked)as C;pose proof(f_equal snd straight_checked)as D;cbn[fst snd]in A,C,D.
intros s r t k M E Nt W.
pose proof(YlDJ before_price finish_price start_price(YkcR _ _ _ A) (YkcR _ _ _ C) (YkcR _ _ _ D)s t r k M E Nt W)as L.
change(start_price+(1+YlDE before_price+finish_price))with YlDK in L;lia.
Qed.
End Sound.
End QdW9.
Module QdWA.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qqd Qa5U QdJk QhI Qoe Qgt QjJ QUZ QK1 QdJs QdW9.
Open Scope N_scope.
 
Definition Y1p:=Ykay|+ (strlit "fq12_inv",YlDK).
Lemma YlDM {F}:@Ydt F(YaW Y1p).
Proof.
assert(D:FLOOKUP Yh(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yi guestFn_fq12_inv,One)))by(vm_compute;reflexivity).
exact(Ymx _ _ _ _ _ _ Ykaz D YlDL).
Qed.
Definition YlDN:list row:=Eval vm_compute in List.fold_left(Ykb0 Y1p)Ykb1([]:list row).
Lemma few_computed:list_eqb Ykb4(List.fold_left(Ykb0 Y1p)Ykb1[])YlDN=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YlDO:List.fold_left(Ykb0 Y1p)Ykb1[]=YlDN.
Proof. exact(Ykb6 _ row_same _ _ few_computed). Qed.
Theorem YlDP {F}:List.Forall(row_fine F)YlDN.
Proof. exact(eq_ind _(fun T=>List.Forall(row_fine F)T) (YkbA Y1p Ykb1 YlDM[] (List.Forall_nil _))_ YlDO). Qed.
End QdWA.
Module QdWB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ Qa6g Qa6p Qa6q QU QUZ Qgt QjJ QK1 QdJt.
Local Opaque evaluate Yh source_work.
Import QdW8 QdW9 QdWA.
 
Definition few_pairs:renv:=[(strlit "n_pairs",(0,YlCu))].
Definition few_check_price:N:=7968942534253.
Lemma few_computed:match body_price Y1p YlDN 6000 Yb40 few_pairs with Some o=>rc o=?few_check_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
 
Lemma body_from_known {F} m T n p l k0(s:state 64 F):@Ydt F(YaW m) ->List.Forall(row_fine F)T ->match body_price m T n p l with Some o=>rc o=?k0|None=>false end=true ->mapped s ->knows s l ->YbM s p k0.
Proof.
intros Env All C M K r t k E Nt W;destruct(body_price m T n p l)as[o|]eqn:B;[|discriminate C];apply N.eqb_eq in C;rewrite<-C;unfold body_price in B.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All) (loop_ok F m Env)p s l o M K B r t k E Nt W)).
Qed.
Local Opaque Y1p YlDN body_price price.
Theorem few_check_work {F} (s:state 64 F)q:mapped s ->Ya s(strlit "n_pairs")q ->w2n q<=YlCu ->YbM s Yb40 few_check_price.
Proof.
intros M Q Le.
assert(K:knows s few_pairs).
{ intros x a u A V;unfold few_pairs in A;cbn[rassoc]in A;destruct(Yey x(strlit "n_pairs"))as[->|];[|discriminate A];injection A as<-.
unfold Ya in Q;rewrite Q in V;injection V as<-;apply inside_of;cbn[fst snd];lia. }
exact(body_from_known Y1p YlDN 6000 Yb40 few_pairs few_check_price s YlDM YlDP few_computed M K).
Qed.
Definition few_wrapper_price:N:=YYm+YI YAK+few_check_price+Yb5A.
Theorem few_wrapper_work {F} root(start s:state 64 F):reached root start Yn3 s ->mapped s ->YlCy s ->YbM s Yn3 few_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YI YAK+(few_check_price+Yb5A)).
assert(Suffix:forall u,caller_path Yb4E YAK u Yn3 s ->mapped u ->YbM u YAK suffix).
{ intros u Path Mu.
pose proof(YSF _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(YbM u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3x YSI)
(YI YAK+(few_check_price+Yb5A))).
apply(Yb58 _ _ _ _ _ few_check_price Yb5A _ Mu).
- intros body ls rt Entry.
destruct(YlCw _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact(@Ye8 F _ YaX5 _ _ post_price). }
pose proof(Yb3d _ _ _ _ YYm suffix s r t k checker_cut(@Ye8 F _ YaX5 _ _ prefix_price)ltac:(unfold suffix,Yb5A;lia)Suffix M E NT W).
unfold few_wrapper_price,suffix in*;lia.
Qed.
Theorem few_pairs_work {F} root(start s:state 64 F):reached root start Yn3 s ->mapped s ->frame_values s ->YbM s Yn3 few_wrapper_price.
Proof. intros R M V;exact(few_wrapper_work root start s R M(YlD4 s M V)). Qed.
End QdWB.
Module QdWC.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji QNL.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Definition word_pair(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word n)]=>w2n n<=512|_=>False end.
Definition count_state(p:word 64)w0 m(l:env) (w:world) (a:N):Prop:=exists i,i<=m/\w=w0/\
l=[(strlit "p",ValWord p);(strlit "n",ValWord(n2w i))] /\(forall j,i<=j ->j<m ->Yjl w0 p j=n2w 0) /\a+50*i<=25700.
Theorem count_spec F:@spec_ok F(strlit "digits_len") (tracked word_pair 26000 counted).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQD eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ymh;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[counted]in Hr;rewrite Vm in Hr.
apply(Yfm(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQI by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[lia|intros _;apply Yvx in H1;cbn[word_cmp]in H1;exact(YkQL _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YAJ in H1;exact(YkQM _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[intros _ j Lt;apply Zero;lia|lia]]]]].
Qed.
End QdWC.
Module QdWD.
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
Import QdUD.
Lemma YlDQ w p i c:Yjl(stored w(cell p i)c)p i=c.
Proof. unfold cell,Yjl,YgZ,stored;cbn[wm];destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YlDR p i j:i<=512 ->j<=512 ->i<>j ->cell p i<>cell p j.
Proof.
intros A B H E;unfold cell in E;rewrite !word_mul_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Definition quick_round:N:=170000.
Definition quick_long:N:=513*quick_round+250000.
Definition top_digit(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n/\w2n n<=w2n m/\w2n m<=512) /\Yjl w v(w2n n-1)=t/\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
 
Definition shifting(E:env)c top v vn t n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=n-1/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\wg w=g/\Yjl w v(n-1)=t/\(i<n-1 ->large(Yjl w vn(n-1))).
Definition shifted(E:env)c top m vn n(g:mlstring ->option(panSem.v 64)) (l:env) (w:world) (a:N):Prop:=exists i,i<=m/\l=upd(strlit "i") (ValWord(n2w i))E/\a+c*i<=top/\large(Yjl w vn(n-1)).
Ltac fin Hx:=try(apply Hx;unfold after,quick_long,quick_round in*;lia).
Ltac enter Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;fin Hx|reduce;split;intro G].
Ltac enter' Hx:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply Hx;unfold after,quick_round in*;lia|reduce;split;intro G].
Ltac next_up i:=match goal with|- up_with _ _ _ _ _ _ _ _ _=>exists(i+1);eexists;split;[lia|split;[rewrite(plus_one i);reflexivity|unfold after in*;lia]]end.
Ltac next_down j:=match goal with|- QdTJ.down_with _ _ _ _ _ _ _ _=>exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]end.
Theorem quick_spec F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(quick_table t)40 _ _ _ _ _(Yl9f F t Tp Tl)QdTJ.big_decl eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdTJ.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdTJ.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdTJ.next_word _ _ S2)as(u&v3& -> &S3);destruct(QdTJ.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdTJ.next_word _ _ S4)as(v&v5& -> &S5);destruct(QdTJ.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdTJ.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdTJ.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
assert(Hr':forall v w' k,k<=quick_long ->kr v w' k)by(intros;apply Hr;[assumption|exact I]);clear Hr;rename Hr' into Hr.
rewrite<-(n2w_w2n n),<-(n2w_w2n m);set(nn:=w2n n)in*;set(mm:=w2n m)in*;clearbody nn mm;clear n m;rename nn into n,mm into m.
unfold guestFn_bn_divmnu,quick_table;cbn[Yi body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
-   lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(QdTJ.down_with l(strlit "j") (strlit "k")4100 2200000))end.
{ exists m;eexists;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u' a(j&k' &Le& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
lwalk;fin Hx.
exists(j-1);eexists;split;[lia|split;[reflexivity|unfold after in*;lia]].
+lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
- lwalk;fin Hx.
{ change([ValWord(Yjl w v(n-1))]=[ValWord t]);rewrite Top;reflexivity. }
match goal with Y:_=w/\exists s,_|- _=>destruct Y as(->&s&Eq&Lf);injection Eq as ->end.
assert(N2:2<=n)by(destruct(N.eq_dec n 1)as[->|];[exfalso;vm_compute in First;discriminate First|lia]).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(shifting l 100 60000 v vn t n(wg w)))end.
{ exists(n-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[reflexivity|split;[exact Top|lia]]]]]. }
intros l u1 a(i&Le& -> &Pay&Gu&Tu&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
match goal with S1:wordLang.word_sh ast.Lsl _(w2n(n2w s))=Some ?z|- _=>rewrite small_word in S1 by(unfold wrap;destruct Lf as(_&_&?);lia);apply YkQJ in S1;[subst z|destruct Lf as(_&_&?);lia]end.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|split;[exact Gu|split]]]].
- match goal with|- Yjl(stored _ _ ?c)_ _=t=>change(Yjl(stored u1(cell vn i)c)v(n-1)=t)end;rewrite YkuA by(apply ApartV;lia);exact Tu.
- intros _;match goal with|- large(Yjl(stored _ _ ?c)_ _)=>change(large(Yjl(stored u1(cell vn i)c)vn(n-1)))end.
destruct(N.eq_dec i(n-1))as[->|Ne].
+rewrite YlDQ;change(YgZ u1(v+n2w(n-1)*n2w 8)%w)with(Yjl u1 v(n-1));rewrite Tu;exact(Yl9d t _ s Tl Lf).
+rewrite YkuA by(apply YlDR;lia);apply Big;lia. }
apply YkvG in G;[subst i|unfold wrap;lia];specialize(Big ltac:(lia));clear Tu;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(shifted l 100 120000 m vn n(wg w)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Yjl(stored(stored _ ?X _) ?Y _)_ _)=>assert(EX:X=cell vn 0)by apply Yl9e;assert(EY:Y=cell un m)by reflexivity;rewrite EX at 1;rewrite EY end.
rewrite YkuA by(apply ApartU;lia). rewrite YkuA by(apply YlDR;lia). exact Big. }
clear Le a Pay Big;intros l u2 a(i&Le& -> &Pay&Big);enter Hx.
{ apply more_left in G;[|unfold wrap;lia];lwalk;fin Hx.
exists(i-1);split;[lia|split;[reflexivity|split;[unfold after in*;lia|]]].
match goal with|- large(Yjl(stored _ _ ?c)_ _)=>change(large(Yjl(stored u2(cell un i)c)vn(n-1)))end.
rewrite YkuA by(apply ApartU;lia);exact Big. }
apply YkvG in G;[subst i|unfold wrap;lia];lwalk;fin Hx.
match goal with|-context[(strlit "vtop",panSem.Val(Word ?x))]=>assert(Bv:large x);[|revert Bv;generalize x;intros vtop Bv]end.
{ match goal with|- large(YgZ(stored _ ?X ?c)_)=>assert(EX:X=cell un 0)by apply Yl9e;rewrite EX at 1;change(large(Yjl(stored u2(cell un 0)c)vn(n-1)))end.
rewrite YkuA by(apply ApartU;lia);exact Big. }
rewrite((QdTJ.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(QdTJ.down_with l(strlit "j") (strlit "i")quick_round(513*quick_round+130000)))end.
{ exists(m-n+1);eexists;split;[lia|split;[reflexivity|unfold after,quick_round in*;lia]]. }
clear Pay a;intros l u3 a(j&z&Lej& -> &Pay);enter Hx.
+apply more_left in G;[|unfold wrap;lia].
assert(Room:a+quick_round<=513*quick_round+130000)by(unfold quick_round in*;lia).
assert(Hx':forall k,k<=a+quick_round ->kx k)by(intros;apply Hx;unfold quick_long,quick_round in*;lia).
lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:clear G;match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(Yl9g l(a+6000)))end.
1,3:do 2 eexists;exists true,0;split;[discriminate|split;[apply N.le_0_l|split;[reflexivity|cbv iota;unfold after;lia]]].
all:intros l u4 b(qh&rh&g&tc&Tc&Low& -> &Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try match goal with|L:(if word_cmp Lower ?r(n2w 4294967296)then _ else _)<>n2w 0,L2:(if word_cmp Lower _(?x*_)%w then _ else _)<>n2w 0|- Yl9g _ _ _ _ _=>destruct(Yl9h r vtop tc Bv Tc Low L)as(T1&T2);do 2 eexists;exists true,(tc+1);split;[lia|split;[first[exact T2|rewrite ?(proj1 WORD_ADD_0);exact T2]|split;[reflexivity|unfold after;cbv iota in*;lia]]]
| |- Yl9g _ _ _ _ _=>do 2 eexists;exists false,tc;split;[exact Tc|split;[exact Low|split;[reflexivity|unfold after;cbv iota in*;lia]]]end.
 
all:assert(Cost':b<=a+6000)by lia;clear Cost;rename Cost' into Cost;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_with l(strlit "i") (strlit "k")n 100(a+70000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u5 c(i1&k1&Le1& -> &Cost1);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_up i1).
 
all:assert(Cost1':c<=a+70000)by lia;clear Cost1;rename Cost1' into Cost1;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:try(next_down j).
all:match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_with l(strlit "i") (strlit "k")n 100(a+140000)))end.
1,3:exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]].
all:intros l u6 e(i2&k2&Le2& -> &Cost2);enter' Hx'.
1,3:apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;try solve[apply Hx';unfold after,quick_round in*;lia];try(next_up i2).
all:assert(Cost2':e<=a+140000)by lia;clear Cost2;rename Cost2' into Cost2;clear G;lwalk;try solve[apply Hx';unfold after,quick_round in*;lia].
all:next_down j.
+clear G;lwalk;fin Hx.
rewrite((QdTJ.span_word 512(N.le_refl 512))m n)by(unfold wrap;lia).
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(up_state l(strlit "j")513 60(513*quick_round+170000)))end.
{ exists(m-n+1);split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u4 a(j2&Lj& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx.
match goal with|- goes _ _(While _ _) ?l _ ?a _ _ _ _=>apply(Yfm(up_state l(strlit "i")n 100(513*quick_round+230000)))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]. }
clear Pay a;intros l u5 a(i2&Li& -> &Pay);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
all:exists(i2+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]]. }
clear G;lwalk;fin Hx;apply Hr;unfold after,quick_long,quick_round in*;lia.
Qed.
End QdWD.
Module QdWE.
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
Definition short(vs:list(panSem.v 64)) (_:world):Prop:=YkPi vs<=4096.
Definition YlDS:=tracked short 51000(fun _ _ _ _=>True).
Lemma YlDT F f b r P:r<=96 ->b<=38 ->
@spec_ok F f(guarded fits(fun vs=>scan_steps b r(YkPi vs))P) ->
@spec_ok F f YlDS.
Proof.
intros R B H ps p sh D s w vs kx kr M W L S(A&X&Y).
unfold short in A.
assert(C:scan_steps b r(YkPi vs)<=51000).
{ unfold scan_steps;pose proof(N.mod_lt(YkPi vs)8 ltac:(discriminate)).
refine(N.le_trans _(38+96*(YkPi vs/8+YkPi vs mod 8))_ _ _);[apply N.add_le_mono;[exact B|apply N.mul_le_mono_r;exact R]|lia]. }
refine(H ps p sh D s w vs kx kr M W L S(conj _(conj _ _))).
- unfold fits,wrap;lia.
- intros;apply X;lia.
- intros;apply Y;[lia|exact I].
Qed.
Definition fast_table t:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YlDS);(strlit "memzero",YlDS);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t)quick_long(fun _ _ _ _=>True))].
Lemma YlDU F t:0<w2n t ->w2n t<2^32 ->@specs_ok F(fast_table t).
Proof.
intros A B;apply specs_cons;[apply count_spec|apply specs_cons;[|apply specs_cons;[|apply specs_cons;[exact(quick_spec F t A B)|apply specs_nil]]]].
- exact(YlDT F _ 38 96 _(N.le_refl _) (N.le_refl _) (YkPm F)).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
Qed.
End QdWE.
Module QdWF.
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
Definition YlDV(vs:list(panSem.v 64)) (w:world) (t:word 64):Prop:=match vs with[panSem.Val(Word _);panSem.Val(Word m);panSem.Val(Word v);panSem.Val(Word n);panSem.Val(Word _);panSem.Val(Word _);panSem.Val(Word un);panSem.Val(Word vn)]=>
(0<w2n n/\ w2n n<=512/\ w2n m<=512) /\Yjl w v(w2n n-1)=t/\
(forall i,i<w2n n ->cell vn i<>cell v(w2n n-1)) /\
(forall i,i<=w2n m ->cell un i<>cell vn(w2n n-1))|_=>False end.
Definition fast_price:=quick_long+130000.
Theorem YlDW F t:0<w2n t ->w2n t<2^32 ->@spec_ok F(strlit "bn_mod") (tracked(fun vs w=>YlDV vs w t)fast_price(fun _ _ _ _=>True)).
Proof.
intros Tp Tl;apply(body_ok F(fast_table t)40 _ _ _ _ _(YlDU F t Tp Tl)QdJw.Ykcr eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdTJ.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdTJ.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdTJ.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdTJ.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdTJ.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdTJ.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdTJ.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdTJ.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
unfold guestFn_bn_mod,fast_table,YlDS;cbn[Yi body].
Ltac settle Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|exact I]].
lwalk;try(settle Hx Hr).
- exact Mx.
- apply Yvx in H1;cbn[word_cmp]in H1;rewrite Yq6 in H1;apply N.ltb_lt in H1.
change(w2n(w0*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n w0),word_mul_n2w,small_word by(unfold wrap;lia);lia.
- apply Yvx in H1;cbn[word_cmp]in H1;rewrite Yq6 in H1;apply N.ltb_lt in H1.
change(w2n((n-w0)*n2w 8:word 64)%w<=4096).
rewrite<-(n2w_w2n(n-w0)%w),word_mul_n2w,sub_value by lia;rewrite small_word by(unfold wrap;lia);lia.
- apply YAJ in H1;cbn[word_cmp]in H1;rewrite Yq6 in H1;apply N.ltb_ge in H1.
destruct H0 as(-> &j&E&Le&_);injection E as ->.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
Qed.
End QdWF.
Module QdWG.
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
Definition rooms(a:word 64)H(vs:list(panSem.v 64)):Prop:=match vs with[panSem.Val(Word q);panSem.Val(Word r);_;panSem.Val(Word m);_;panSem.Val(Word n);panSem.Val(Word un);panSem.Val(Word vn)]=>QbFb.YkL a H q(8*w2n m) /\ QbFb.YkL a H r(8*w2n n) /\
QbFb.YkL a H un(8*w2n m+8) /\ QbFb.YkL a H vn(8*w2n n)
|_=>False end.
Theorem YlDX F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->
@spec_ok F(strlit "bn_divmnu") (tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd ps p sh D s w vs kx kr M W L Sh((Few&Space)&Hx&Hr)res u k E Nt K.
pose proof(quick_spec F t Tp Tl ps p sh D s w vs kx(fun v _ j=>j<=quick_long)M W L Sh(conj Few(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof QdTJ.big_decl as B;unfold YlN in B;rewrite B in D;injection D as<- <- <-.
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdTJ.next_word _ _ Sh)as(q&v1& -> &S1);destruct(QdTJ.next_word _ _ S1)as(r&v2& -> &S2);destruct(QdTJ.next_word _ _ S2)as(src&v3& -> &S3);destruct(QdTJ.next_word _ _ S3)as(m&v4& -> &S4);destruct(QdTJ.next_word _ _ S4)as(divisor&v5& -> &S5);destruct(QdTJ.next_word _ _ S5)as(n&v6& -> &S6);destruct(QdTJ.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdTJ.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx)&_);destruct Space as(Q&R&U&V).
rewrite<-(proj1 W'),<-(proj1 W).
refine(QbGD.YfeT s u a _ H(proj1 M)Hd _ E).
refine(QbGE.YfeU a s H(ValWord q) (ValWord r)m n(ValWord un) (ValWord vn) (proj1 M)Hd _ _ _ _ _ _ NM ltac:(lia)_ _ _ _ _).
all:try(rewrite L;reflexivity).
all:try lia.
all:intros z Eq;injection Eq as<-;assumption.
Qed.
End QdWG.
Module QdWH.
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
Definition YlDY a H:=tracked(fun vs w=>short vs w/\ match vs with panSem.Val(Word p)::_=>QbFb.YkL a H p(YkPi vs)|_=>False end)51000(fun _ w _ w'=>wm w' a=wm w a).
Lemma YlDZ F a H:H<dimword 64 ->@spec_ok F(strlit "memcpy") (YlDY a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlDT F _ 38 96 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkPm F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbt.Yaws _ _ _ _ D)as Ch.
pose proof QdJw.copy_decl as B;unfold YlN in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[src]|?|? ?] [|[[len]|?|? ?] [|? ?]]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbFb.YkL a H dst(w2n len))in Space;unfold QbFb.YkL in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbt.Yg3 _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Q5B.YdOI s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
Lemma YlDa F a H:H<dimword 64 ->@spec_ok F(strlit "memzero") (YlDY a H).
Proof.
intros Hd ps p sh D s w vs kx kr M W L Sh((Short&Space)&Hx&Hr)res u k E Nt K.
pose proof(YlDT F _ 36 65 _ ltac:(vm_compute;congruence)ltac:(vm_compute;congruence) (YkPo F)ps p sh D s w vs kx(fun v _ j=>j<=51000)M W L Sh(conj Short(conj Hx(fun _ _ _ B _=>B)))res u k E Nt K)as P.
destruct res as[[]|];try exact P.
destruct P as(w' &W' &C);exists w';split;[exact W'|apply Hr;[exact C|]].
pose proof(Qbt.Yaws _ _ _ _ D)as Ch.
pose proof QdJw.clear_decl as B;unfold YlN in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[dst]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
change(w2n len<=4096)in Short.
change(QbFb.YkL a H dst(w2n len))in Space;unfold QbFb.YkL in Space.
rewrite<-(proj1 W'),<-(proj1 W).
refine(Qbt.Yg3 _ s a(proj1 M)_(_,s)ltac:(constructor)Ch _ _ E).
refine(Qacp.YdBy s dst(w2n len)a _ _ _ _ _).
- unfold Ya;rewrite L;reflexivity.
- unfold Ya;rewrite n2w_w2n,L;reflexivity.
- change(dimword 64)with 18446744073709551616;lia.
- lia.
- lia.
Qed.
End QdWH.
Module QdWI.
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
Import QdWF QdWG QdWH.
Definition YlDb t a H:specs:=[(strlit "digits_len",tracked word_pair 26000 counted);
(strlit "memcpy",YlDY a H);(strlit "memzero",YlDY a H);
(strlit "bn_divmnu",tracked(fun vs w=>top_digit vs w t/\ rooms a H vs)quick_long(fun _ w _ w'=>wm w' a=wm w a))].
Lemma YlDc F t a H:0<w2n t ->w2n t<2^32 ->H<dimword 64 ->@specs_ok F(YlDb t a H).
Proof.
intros A B Hd;apply specs_cons;[apply count_spec|apply specs_cons;[exact(YlDZ F a H Hd)|apply specs_cons;[exact(YlDa F a H Hd)|apply specs_cons;[exact(YlDX F t a H A B Hd)|apply specs_nil]]]].
Qed.
Definition YlDd a H(vs:list(panSem.v 64)):=match vs with[u;m;v;n;r;q;un;vn]=>rooms a H[q;r;u;m;v;n;un;vn]|_=>False end.
Theorem YlDe F t a cap:0<w2n t ->w2n t<2^32 ->cap<dimword 64 ->@spec_ok F(strlit "bn_mod")
(tracked(fun vs w=>YlDV vs w t/\ YlDd a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)).
Proof.
intros Tp Tl Hd;apply(body_ok F(YlDb t a cap)40 _ _ _ _ _(YlDc F t a cap Tp Tl Hd)QdJw.Ykcr eq_refl).
intros vs w kx kr Sh((Few&Space)&Hx&Hr).
(change(List.map snd _)with[One;One;One;One;One;One;One;One]in Sh).
(destruct(QdTJ.next_word _ _ Sh)as(u&v1& -> &S1);destruct(QdTJ.next_word _ _ S1)as(m&v2& -> &S2);destruct(QdTJ.next_word _ _ S2)as(v&v3& -> &S3);destruct(QdTJ.next_word _ _ S3)as(n&v4& -> &S4);destruct(QdTJ.next_word _ _ S4)as(r&v5& -> &S5);destruct(QdTJ.next_word _ _ S5)as(q&v6& -> &S6);destruct(QdTJ.next_word _ _ S6)as(un&v7& -> &S7);destruct(QdTJ.next_word _ _ S7)as(vn&v8& -> &S8)).
destruct v8 as[|? ?];[|discriminate S8];clear Sh S1 S2 S3 S4 S5 S6 S7 S8.
destruct Few as((N1&NM&Mx) &Top&ApartV&ApartU).
destruct Space as(Q&R&U&V).
unfold guestFn_bn_mod,YlDb,YlDY;cbn[Yi body].
Ltac settle_frame Hx Hr:=solve[apply Hx;unfold after,fast_price in*;lia|apply Hr;[unfold after,fast_price in*;lia|congruence]].
lwalk;try(settle_frame Hx Hr).
all:try exact Mx.
all:destruct H0 as(-> &j&E&Le&_);injection E as ->.
all:try(settle_frame Hx Hr).
1-4:apply Yvx in H1;cbn[word_cmp]in H1;rewrite Yq6 in H1;apply N.ltb_lt in H1;rewrite small_word in H1 by(unfold wrap;lia);assert(P:w2n(n2w j*n2w 8:word 64)%w=j*8)by(rewrite word_mul_n2w,small_word by(unfold wrap;lia);reflexivity);assert(T:w2n((n-n2w j)*n2w 8:word 64)%w=(w2n n-j)*8)by(rewrite<-(n2w_w2n(n-n2w j)%w),word_mul_n2w,sub_value,?small_word;unfold wrap in*;try lia;rewrite ?small_word by(unfold wrap;lia);lia).
- change(w2n(n2w j*n2w 8:word 64)%w<=4096);lia.
- change(QbFb.YkL a cap r(w2n(n2w j*n2w 8:word 64)%w));unfold QbFb.YkL in*;lia.
- change(w2n((n-n2w j)*n2w 8:word 64)%w<=4096);lia.
- change(QbFb.YkL a cap(r+n2w j*n2w 8)%w(w2n((n-n2w j)*n2w 8:word 64)%w)).
unfold QbFb.YkL in*;rewrite sum_value;unfold wrap in*;change(dimword 64)with 18446744073709551616 in Hd;lia.
- apply YAJ in H1;cbn[word_cmp]in H1;rewrite Yq6 in H1;apply N.ltb_ge in H1.
rewrite small_word in H1 by(unfold wrap;lia).
cbn[top_digit];rewrite small_word by(unfold wrap;lia).
repeat split;try assumption;try lia;intros i I;apply ApartU;lia.
- cbn[rooms];rewrite small_word by(unfold wrap;lia);unfold QbFb.YkL in*;intuition lia.
Qed.
End QdWI.
Module QdWJ.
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
Local Transparent Yh guestAst.
Lemma YlDf:YlN(strlit "bn_mul") [(strlit "a",One);(strlit "na",One);(strlit "b",One);(strlit "nb",One);(strlit "out",One)] (Yi guestFn_bn_mul)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition mul_inputs x(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word na);_;panSem.Val(Word nb);panSem.Val(Word dst)]=>w2n na<=256/\w2n nb<=256/\
(forall i,i<w2n na+w2n nb ->cell dst i<>x)
|_=>False end.
Definition YlDg x w E n step cap(l:env) (u:world)k:Prop:=up_state E(strlit "i")n step cap l u k/\wm u x=wm w x.
Definition YlDh x w E n step cap(l:env) (u:world)k:Prop:=up_with E(strlit "j") (strlit "carry")n step cap l u k/\wm u x=wm w x.
Lemma next_cell p i j:(cell p i+n2w j*n2w 8)%w=cell p(i+j).
Proof. unfold cell;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w,N.mul_add_distr_r;reflexivity. Qed.
Lemma YlDi x w p c:p<>x ->wm(stored w p c)x=wm w x.
Proof. unfold stored;cbn[wm];destruct(decide _);congruence. Qed.
Definition YlDj:N:=5300000.
Theorem YlDk F x:@spec_ok F(strlit "bn_mul") (tracked(mul_inputs x)YlDj(fun _ w _ u=>wm u x=wm w x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlDf eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[a]|?|? ?] [|[[na]|?|? ?] [|[[b]|?|? ?] [|[[nb]|?|? ?] [|[[dst]|?|? ?] [|? ?]]]]]];try discriminate Sh;clear Sh;destruct Few as(A&B&Away).
rewrite<-(n2w_w2n na),<-(n2w_w2n nb);set(m:=w2n na)in*;set(n:=w2n nb)in*;clearbody m n;clear na nb.
unfold guestFn_bn_mul;cbn[Yi body];unfold YlDj in*.
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(YlDg x w l(m+n)70 40000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after;lia]]|reflexivity]. }
intros l u k((i&Le& -> &Pay) &Same);iterate X.
- rewrite word_add_n2w in G;apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X. split.
+exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
+rewrite YlDi;[exact Same|apply Away;lia].
- clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(YlDg x w l m 20000 5200000))end.
{ split;[exists 0;split;[lia|split;[reflexivity|unfold after in*;lia]]|assumption]. }
clear i Le k Pay Same;intros l u1 k((i&Le& -> &Pay)&Same);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(YlDh x w l n 70(k+19000)))end.
{ split;[exists 0;eexists;split;[lia|split;[reflexivity|unfold after;lia]]|assumption]. }
intros l u2 h((j&cr&Lj& -> &P)&S);rename G into Less;iterate X.
*apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;spend X. split.
-- exists(j+1);eexists;split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlDi;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
*lwalk;spend X. split.
-- exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
-- rewrite YlDi;[exact S|unfold cell in*;rewrite !word_mul_n2w,<-WORD_ADD_ASSOC,word_add_n2w;rewrite<-N.mul_add_distr_r;rewrite<-word_mul_n2w;apply Away;lia].
+lwalk;spend X;apply R;[unfold after in*;lia|exact Same].
Qed.
End QdWJ.
Module QdWK.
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
Definition YlDl:spec:=fun vs w kx kr=>exists a,tracked(mul_inputs a)YlDj(fun _ w _ u=>wm u a=wm w a)vs w kx kr.
Definition YlDm cap:spec:=fun vs w kx kr=>exists t a,0<w2n t/\ w2n t<2^32/\
tracked(fun vs w=>YlDV vs w t/\ YlDd a cap vs)fast_price(fun _ w _ w'=>wm w' a=wm w a)vs w kx kr.
Definition YlDn H:specs:=[(strlit "bn_mul",YlDl);(strlit "bn_mod",YlDm H)].
Lemma YlDo F H:H<dimword 64 ->@specs_ok F(YlDn H).
Proof.
intros Hd;apply specs_cons;[|apply specs_cons;[|apply specs_nil]].
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDk F a ps p sh D s w vs kx kr M W L Sh Spec).
- intros ps p sh D s w vs kx kr M W L Sh(t&a&Lo&Hi&Spec);exact(YlDe F t a H Lo Hi Hd ps p sh D s w vs kx kr M W L Sh Spec).
Qed.
Fixpoint loops_of(p:prog 64):list(prog 64):=match p with|While _ _=>[p]|Seq a b|If _ a b=>List.app(loops_of a) (loops_of b)
|Dec _ _ _ q|DecCall _ _ _ _ q=>loops_of q|_=>[]end.
Definition bit_loop:=List.hd panLang.Skip(loops_of(Yi guestFn_modexp)).
Section Bits.
Variables(vn un q prod r base bd big nbd n md nmd mark bp blen ep elen mp mlen out:word 64).
Definition YlDp i:env:=[(strlit "t",ValWord(n2w i));(strlit "vn",ValWord vn);(strlit "un",ValWord un);(strlit "q",ValWord q);(strlit "prod",ValWord prod);(strlit "r",ValWord r);(strlit "base",ValWord base);(strlit "bd",ValWord bd);(strlit "big",ValWord big);(strlit "nbd",ValWord nbd);(strlit "n",ValWord n);(strlit "md",ValWord md);(strlit "nmd",ValWord nmd);(strlit "mark",ValWord mark);(strlit "bp",ValWord bp);(strlit "blen",ValWord blen);(strlit "ep",ValWord ep);(strlit "elen",ValWord elen);(strlit "mp",ValWord mp);(strlit "mlen",ValWord mlen);(strlit "out",ValWord out)].
Definition x:=cell md(w2n n-1).
Definition args:=[ValWord prod;ValWord(n2w 2*n)%w;ValWord md;ValWord n;ValWord r;ValWord q;ValWord un;ValWord vn].
Variable cap:N.
Variable t:word 64.
Definition YlDq bound(l:env) (w:world)k:Prop:=exists i,i<=8192/\l=YlDp i/\YgZ w x=t/\k+186000000*i<=bound.
Lemma YlDr w j k d tail(kx:N->Prop)kb kn kr:0<w2n t ->w2n t<2^32 ->w2n n<=256 ->(forall i,i<w2n n+w2n n ->cell prod i<>x) ->YlDV args w t ->YlDd x cap args ->j<=8192 ->
(forall a,a<=k+186000000*j+100 ->kx a) ->
(forall u a,YgZ u x=t ->a<=k+186000000*j+100 ->kn(YlDp 0)u a) ->goes(List.app(YlDn cap)tail) (Datatypes.S d)bit_loop(YlDp j)w k kx kb kn kr.
Proof.
intros Lo Hi Np Dis Ready Rooms J X Done.
destruct Ready as(Sizes&Top&A&B).
change(YgZ w x=t)in Top.
unfold bit_loop;cbn[Yi guestFn_modexp body loops_of List.app List.hd YlDn].
apply(Yfm(YlDq(k+186000000*j))).
{ exists j;repeat split;try assumption;lia. }
intros l u a(i&Li& -> &U&Pay).
unfold YlDp;apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;apply X;unfold after;lia|reduce;split;intro G].
- rewrite QdLQ.small_less in G by lia.
assert(0<i)by(destruct i;[exfalso;apply G;reflexivity|lia]).
repeat first[progress lwalk|match goal with| |- YlDl _ _ _ _=>exists x| |- YlDm _ _ _ _ _=>exists t,x;split;[exact Lo|split;[exact Hi|]]end];try solve[apply X;unfold after,fast_price,quick_long,quick_round,YlDj in*;lia].
all:try exact Rooms.
all:try solve[exact(conj Np(conj Np Dis))].
Ltac reload x U:=unfold YgZ;repeat match goal with H:wm ?a x=wm ?b x|- context[wm ?a x]=>rewrite H end;exact U.
all:try solve[refine(conj Sizes(conj _(conj A B)));match goal with|- Yjl ?u _ _=_=>change(YgZ u x=t)end;reload x U].
all:exists(i-1);split;[lia|split;[reflexivity|split;[reload x U|unfold after,fast_price,quick_long,quick_round,YlDj in*;lia]]].
- rewrite QdLQ.small_less in G by lia.
assert(i=0)by(destruct i;[reflexivity|discriminate G]);subst i;apply Done;[exact U|unfold after;lia].
Qed.
End Bits.
End QdWK.
Module QdWL.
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
Import Qad QwV.
Local Transparent Yh guestAst.
Lemma reserve_decl:YlN(strlit "alloc") [(strlit "n",One)] (Yi guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition heap_at w p:=wg w(strlit "heap_ptr")=Some(ValWord p) /\w2n p<=2952790016.
Definition YlDs(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p q,v=ValWord p/\heap_at w p/\heap_at u q/\w2n p+w2n n<=w2n q/\wm u=wm w|_=>False end.
Definition YlDt:=tracked(fun _ w=>exists p,heap_at w p)100 YlDs.
Lemma YlDu F:@spec_ok F(strlit "alloc")YlDt.
Proof.
intros ps body sh D s w vs kx kr M W L Sh((ptr&Ptr&Bound)&Hx&Hr)r t k E Nt K.
pose proof(YY3 F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold YlN in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdU s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg,Ptr in P;injection P as ->.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YJf|apply Hr;[exact Le|]].
exists p,(Yab p n);split;[exact V|split;[exact(conj Ptr Bound)|split]].
- split;[cbn[wg];rewrite Gt,FLOOKUP_UPDATE;reflexivity|exact Hi].
- split;[exact(G Bound)|cbn[wm];congruence].
Qed.
Local Transparent Yh guestAst.
Lemma mark_decl:YlN(strlit "heap_mark") [] (Yi guestFn_heap_mark)One.
Proof. vm_compute;reflexivity. Qed.
Lemma YlDv:YlN(strlit "max") [(strlit "a",One);(strlit "b",One)] (Yi guestFn_max)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition mark_result:=tracked(fun _ _=>True)5(fun _ w _ u=>u=w).
Lemma Yl24 F:@spec_ok F(strlit "heap_mark")mark_result.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil mark_decl eq_refl).
intros vs w kx kr Sh(_&X&R);destruct vs;try discriminate Sh.
unfold guestFn_heap_mark;cbn[Yi body];lwalk;first[apply X;unfold after;lia|apply R;[unfold after;lia|reflexivity]].
Qed.
Definition maximum(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64)u:Prop:=match vs with[panSem.Val(Word a);panSem.Val(Word b)]=>u=w/\exists z,v=ValWord z/\w2n z=N.max(w2n a)(w2n b)
|_=>False end.
Definition YlDw:=tracked(fun _ _=>True)20 maximum.
Lemma max_ok F:@spec_ok F(strlit "max")YlDw.
Proof.
apply(body_ok F[]10 _ _ _ _ _ specs_nil YlDv eq_refl).
intros vs w kx kr Sh(_&X&R).
destruct vs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_max;cbn[Yi body];lwalk;try solve[apply X;unfold after;lia].
all:apply R;[unfold after;lia|split;[reflexivity|eexists;split;[reflexivity|]]].
all:match goal with H:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvx in H;cbn[word_cmp]in H;rewrite Yq6 in H;apply N.ltb_lt in H;lia|H:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAJ in H;cbn[word_cmp]in H;rewrite Yq6 in H;apply N.ltb_ge in H;lia end.
Qed.
End QdWL.
Module QdWM.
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
Import QdJO Qw9 QdIs QaO QcB QbM Qqd QjJ.
Open Scope N_scope.
Import QcB Qa5U QdJl QnX.
Local Opaque evaluate source_work.
 
Definition planbit:list step:=[Row 2 "bit_length64" [(1,255)];Row 1100 "be_top_bit" [top;(0,1024)]].
Definition statebit:state2:=List.fold_left(take trial_text)planbit(YK4,[]).
Import Qbe QNL.
Local Transparent Yh guestAst.
Lemma Yc0J:arithmetic_read_only(arithmetic_reader 2) (Yi guestFn_be_top_bit)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlDx:YlN(strlit "be_top_bit") [(strlit "p",One);(strlit "nbytes",One)] (Yi guestFn_be_top_bit)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition YlDy:rng:=(18446744073709551615,8191).
Lemma YlDz:snd statebit=[(strlit "be_top_bit",([top;(0,1024)],(112651,YlDy)));(strlit "bit_length64",([(1,255)],(78,(1,8))))].
Proof. vm_compute;reflexivity. Qed.
Lemma bit_count F:row_ok F(strlit "be_top_bit") [top;(0,1024)] (112651,YlDy).
Proof.
assert(G:good F statebit).
{ unfold statebit;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@YarS F)|constructor]. }
destruct G as(_&Rows);rewrite YlDz in Rows;exact(List.Forall_inv Rows).
Qed.
Definition exponent:=tracked(fun vs _=>List.Forall2 ranged[top;(0,1024)]vs)112651(fun _ w v u=>ranged YlDy v/\u=w).
Lemma YlE0 F:@spec_ok F(strlit "be_top_bit")exponent.
Proof.
intros ps p sh D s w vs kx kr M W L Sh(A&X&R)r u k E Nt K.
destruct(bit_count F ps p sh D s vs M L Sh A r u k E Nt K)as(Le&Out).
destruct r as[[]|];try exact(X k Le).
exists w;split;[|apply R;[exact Le|split;[exact(Out _ eq_refl)|reflexivity]]].
pose proof YlDx as T;unfold YlN in T;rewrite T in D;injection D as<- <- <-.
pose proof(Ydq _(@YbV F 2)_ Yc0J s u _(proj1 M)E)as P.
unfold Qah.Yy in P;injection P as U G;unfold YNn;rewrite U,G;exact W.
Qed.
End QdWM.
Module QdWN.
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
Lemma shr2 a(z:word 64):wordLang.word_sh ast.Lsr a(w2n(n2w 2:word 64))=Some z ->z=n2w(w2n a/4).
Proof.
intro E;change(Some(word_lsr a 2)=Some z)in E;injection E as<-;rewrite word_lsr_n2w_div;reflexivity.
Qed.
Lemma byte_offset(k:word 64):w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w<=24.
Proof.
set(u:=word_and k _).
assert(B:w2n u<=3).
{ unfold u,word_and;rewrite w2n_n2w;etransitivity;[apply N.Div0.mod_le|].
etransitivity;[apply N.land_le_r|];vm_compute;discriminate. }
rewrite<-(n2w_w2n u),word_mul_n2w,small_word by(unfold wrap;lia);lia.
Qed.
Lemma digit_join(a k y:word 64) (b:word 8):w2n a<2^32 ->wordLang.word_sh ast.Lsl(w2w b:word 64) (w2n(word_and k(word_and(n2w 3)(word_1comp(n2w 0)))*n2w 8)%w)=Some y ->w2n(word_or a(word_or y(n2w 0)))<2^32.
Proof.
intros A S;pose proof(byte_offset k)as L;apply YkQJ in S;[subst y|lia].
pose proof(QdIs.YkRS b)as B.
assert(Y:forall j,j<=24 ->w2n(word_lsl(w2w b:word 64)j)<2^32).
{ intros j J;rewrite Ykut by(unfold radix32;change(2^32)with 4294967296 in*;lia).
pose proof(N.pow_le_mono_r 2 j 24 ltac:(discriminate)J)as P.
change(2^24)with 16777216 in P;change(2^32)with 4294967296;nia. }
unfold word_or;rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4L;[reflexivity|exact A|].
rewrite w2n_n2w;apply(N.le_lt_trans _ _ _(N.Div0.mod_le _ _)).
apply Yb4L;[reflexivity|apply Y;exact L|reflexivity].
Qed.
Definition YlE1 w d n:=forall j,j<n ->w2n(Yjl w d j)<2^32.
Lemma YlE2 w d n i y:i<n ->n<=256 ->YlE1 w d n ->w2n y<2^32 ->YlE1(stored w(cell d i)y)d n.
Proof.
intros I Np S Y j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDQ;exact Y|].
rewrite YkuA by(apply YlDR;lia);apply S;exact J.
Qed.
End QdWN.
Module QdWO.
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
Import QdWN.
Local Transparent Yh guestAst.
Lemma from_decl:YlN(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yi guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
YlE1 u d m/\same_away d m w u/\wg u=wg w|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\
YlE1 u d(if first then i else n) /\same_away d n w u/\wg u=wg w.
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlDi by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlE1 w d i ->YlE1(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDQ;reflexivity|].
rewrite YkuA by(apply YlDR;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yi body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|reflexivity]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|exact Globals]].
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlE2;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|exact Wg]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdWO.
Module QdWP.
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
Local Transparent Yh guestAst.
Lemma YlE3:YlN(strlit "bn_to_be") [(strlit "d",One);(strlit "nd",One);(strlit "out",One);(strlit "nbytes",One)] (Yi guestFn_bn_to_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition encode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;_;_;panSem.Val(Word n)]=>w2n n<=1024|_=>False end.
Lemma YlE4 F:@spec_ok F(strlit "bn_to_be") (tracked encode_args 160000(fun _ _ _ _=>True)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YlE3 eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nd]|?|? ?] [|[[out]|?|? ?] [|[[nb]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
unfold guestFn_bn_to_be;cbn[Yi body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(up_state l(strlit "i")n 120 150000))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros l u k(i&Le& -> &Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
all:exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in*;lia]].
- lwalk;spend X;apply R;[unfold after in*;lia|exact I].
Qed.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlDY a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlDw);
(strlit "alloc",YlDt);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YlDS);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygf 100)].
Definition mod_specs:=List.app(YlDn 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlDn List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlDo F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlDl eq_refl). }
{ exact(YlDo F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlDm 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl24.
- apply max_ok.
- apply YlDu.
- apply from_spec.
- apply QdWC.count_spec.
- apply YlE0.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDZ F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply YlE4.
- apply YkS4.
- apply specs_nil.
Qed.
End QdWP.
Module QdWQ.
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
Import QdWP.
Lemma cell_offset p i:w2n p+8*i<=2952790016 ->w2n(cell p i)=w2n p+8*i.
Proof. intro H;unfold cell;rewrite word_mul_n2w,sum_value,?small_word;unfold wrap;try lia;rewrite ?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlE5 p q i j:w2n p+8*i<w2n q+8*j ->w2n q+8*j<=2952790016 ->cell q j<>cell p i.
Proof. intros A B E;apply(f_equal w2n)in E;rewrite !cell_offset in E by lia;lia. Qed.
Section Layout.
Variables(vn un q prod r base bd big nbd n md nmd:word 64).
Definition arranged:Prop:=0<w2n n/\ w2n n<=w2n nmd/\ w2n nmd<=256/\w2n nbd<=256/\
w2n big=N.max(w2n nbd) (2*w2n n) /\
w2n md+8*w2n nmd+8<=w2n bd/\ w2n bd+8*w2n big+8<=w2n base/\
w2n base+8*w2n n<=w2n r/\ w2n r+8*w2n n<=w2n prod/\
w2n prod+16*w2n n<=w2n q/\ w2n q+8*w2n big+8<=w2n un/\
w2n un+8*w2n big+16<=w2n vn/\ w2n vn+8*w2n n<=2952790016.
Hypothesis A:arranged.
Ltac layout:=unfold arranged in A;destruct A as(N1&N2&N3&N4&N5&D1&D2&D3&D4&D5&D6&D7&D8).
Lemma YlE6:w2n(cell md(w2n n-1))+8<=w2n bd.
Proof. layout;rewrite cell_offset by lia;lia. Qed.
Lemma YlE7 i:i<w2n n+w2n n ->cell prod i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlE5;lia. Qed.
Lemma YlE8 i:i<w2n nbd ->cell bd i<>(cell md(w2n n-1)).
Proof. layout;intro;apply YlE5;lia. Qed.
Lemma YlE9:QbFb.YkL(cell md(w2n n-1))2952790016 r(8*w2n n).
Proof. pose proof YlE6;layout;unfold QbFb.YkL;lia. Qed.
Definition reduce_args p m dst:=[ValWord p;ValWord m;ValWord md;ValWord n;ValWord dst;ValWord q;ValWord un;ValWord vn].
Lemma YlEA p m dst w t:w2n m<=w2n big ->YgZ w(cell md(w2n n-1))=t ->YlDV(reduce_args p m dst)w t.
Proof.
intros M T;layout;split;[lia|split;[exact T|split]].
- intros i I;apply YlE5;lia.
- intros i I;intro E;symmetry in E;refine(YlE5 un vn i(w2n n-1)_ _ E);lia.
Qed.
Lemma YlEB p m dst:w2n m<=w2n big ->w2n bd<=w2n dst ->w2n dst+8*w2n n<=w2n prod ->YlDd(cell md(w2n n-1))2952790016(reduce_args p m dst).
Proof.
pose proof YlE6;layout;intros;cbn[YlDd reduce_args rooms];unfold QbFb.YkL;repeat split;try right;lia.
Qed.
End Layout.
End QdWQ.
Module QdWR.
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
Import QdWP.
Import QdWQ QdWN.
Definition cursor w:=match wg w(strlit "heap_ptr")with Some(panSem.Val(Word p))=>w2n p|_=>0 end.
Lemma YlEC b(v:word 64):w2n b<=1024 ->wordLang.word_sh ast.Lsr(b+n2w 3)%w(w2n(n2w 2:word 64))=Some v ->w2n v=(w2n b+3)/4/\w2n v<=256.
Proof. intros B G;apply shr2 in G;subst v;rewrite sum_value,?small_word;unfold wrap;try lia;change(w2n(n2w 3:word 64))with 3;lia. Qed.
Lemma YlED(n:word 64):w2n n<=256 ->w2n(n2w 2*n)%w=2*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);reflexivity. Qed.
Lemma YlEE(n:word 64):w2n n<=512 ->w2n(n*n2w 8)%w=8*w2n n.
Proof. intro Np;rewrite<-(n2w_w2n n),word_mul_n2w,!small_word by(unfold wrap;lia);lia. Qed.
Lemma plus_eight(n:word 64)i:w2n n<=512 ->i<=16 ->w2n(n*n2w 8+n2w i)%w=8*w2n n+i.
Proof. intros B C;rewrite sum_value,YlEE,?small_word;unfold wrap;try lia;rewrite ?YlEE,?small_word by(unfold wrap;lia);lia. Qed.
Lemma YlEF d n w m:YlE1 w d m ->0<n ->n<=m ->Yjl w d(n-1)<>n2w 0 ->0<w2n(Yjl w d(n-1)) /\w2n(Yjl w d(n-1))<2^32.
Proof.
intros S A B C;split;[|apply S;lia].
destruct(N.eq_dec(w2n(Yjl w d(n-1)))0)as[E|];[exfalso;apply C;rewrite<-E,n2w_w2n;reflexivity|lia].
Qed.
End QdWR.
Module QdWS.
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
Import QdWN QdUD.
Local Transparent Yh guestAst.
Lemma from_decl:YlN(strlit "bn_from_be") [(strlit "p",One);(strlit "nbytes",One);(strlit "d",One)] (Yi guestFn_bn_from_be)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition decode_args(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word n);_]=>w2n n<=1024|_=>False end.
Definition same_away d n w u:=forall x,(forall i,i<n ->cell d i<>x) ->wm u x=wm w x.
Definition decoded(vs:list(panSem.v 64))w(_:panSem.v 64)u:Prop:=match vs with[_;panSem.Val(Word n);panSem.Val(Word d)]=>let m:=(w2n n+3)/4 in
YlE1 u d m/\same_away d m w u/\wg u=wg w/\(0<m ->ordinaryDomain d)|_=>False end.
Definition reading_digits E d w n cnt c cap(first:bool) (l:env) (u:world)k:Prop:=exists i,i<=cnt/\l=upd(strlit "i") (ValWord(n2w i))E/\k+c*(cnt-i)<=cap/\
YlE1 u d(if first then i else n) /\same_away d n w u/\wg u=wg w/\ (0<(if first then i else n) ->ordinaryDomain d).
Lemma again_away d n w u i y:same_away d n w u ->i<n ->same_away d n w(stored u(cell d i)y).
Proof. intros K L x P;rewrite YlDi by(apply P;exact L);exact(K x P). Qed.
Lemma extend_small w d i:i<256 ->YlE1 w d i ->YlE1(stored w(cell d i)(n2w 0))d(i+1).
Proof.
intros L S j J;destruct(N.eq_dec i j)as[<-|Ne];[rewrite YlDQ;reflexivity|].
rewrite YkuA by(apply YlDR;lia);apply S;lia.
Qed.
Theorem from_spec F:@spec_ok F(strlit "bn_from_be") (tracked decode_args 160000 decoded).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil from_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
destruct vs as[|[[p]|?|? ?] [|[[nb]|?|? ?] [|[[d]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh;change(w2n nb<=1024)in Few.
cbn[decoded]in R;rewrite<-(n2w_w2n nb);set(n:=w2n nb)in*;clearbody n;clear nb.
set(m:=(n+3)/4)in*;assert(M:m<=256)by(unfold m;lia).
unfold guestFn_bn_from_be;cbn[Yi body].
Ltac spend X:=try solve[apply X;unfold after in*;lia].
Ltac iterate X:=apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce;split;intro G].
lwalk;spend X.
match goal with S:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply shr2 in S;rewrite word_add_n2w,small_word in S by(unfold wrap;lia);fold m in S;subst z end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(reading_digits l d w m m 70 20000 true))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|split;[intros j J;cbn in J;lia|split;[intros x _;reflexivity|split;[reflexivity|change(0<0 ->ordinaryDomain d);lia]]]]]]. }
intros l u k(i&Le& -> &Pay&Small&Same&Globals&First);iterate X.
- apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply extend_small;[lia|exact Small]|split;[apply again_away;assumption|split;[exact Globals|]]].
destruct(N.eq_dec i 0)as[->|];[|intros;apply First;lia].
intros;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in H;exact H.
- assert(i=m)by(destruct(N.eq_dec i m);[assumption|exfalso;apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6,!small_word in G by(unfold wrap;lia);apply N.ltb_ge in G;lia]).
subst i;clear G;lwalk;spend X.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(reading_digits l d w m n 120 150000 false))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|auto]]]. }
clear k Pay;intros l u1 k(i&Li& -> &Pay&Ready&Out&Wg&Ok);iterate X.
+apply more_up in G;[|unfold wrap;lia|unfold wrap;lia].
lwalk;spend X.
apply shr2 in Sh;rewrite sub_value,?small_word in Sh by(unfold wrap;rewrite ?small_word by(unfold wrap;lia);lia);subst w0.
assert(Lt:(n-1-i)/4<m)by(unfold m;lia).
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|]]].
split;[apply YlE2;[exact Lt|exact M|exact Ready|eapply digit_join;[exact(Ready _ Lt)|exact Sh0]]|split;[apply again_away;assumption|split;[exact Wg|exact Ok]]].
+lwalk;spend X;apply R;[unfold after in*;lia|auto].
Qed.
End QdWS.
Module QdWT.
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
Import Qad QwV.
Local Transparent Yh guestAst.
Lemma reserve_decl:YlN(strlit "alloc") [(strlit "n",One)] (Yi guestFn_alloc)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Import QdWL QdWR.
Lemma YlEG p b:ordinaryDomain p ->w2n b<=4096 ->w2n p+w2n b<=w2n(Yab p b).
Proof.
intros O B;destruct(YkPM p O)as[_ A];unfold YcR in A.
unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n b+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n b+7))8 ltac:(discriminate));lia.
Qed.
Definition YlEH(vs:list(panSem.v 64))w v u:Prop:=match vs with[panSem.Val(Word n)]=>exists p,v=ValWord p/\cursor w=w2n p/\cursor u<=2952790016/\wm u=wm w/\
(cursor w<=2952790016 \/ordinaryDomain p/\ w2n n<=4096 ->w2n p+w2n n<=cursor u)
|_=>False end.
Definition YlEI:=tracked(fun _ _=>True)100 YlEH.
Lemma YlEJ F:@spec_ok F(strlit "alloc")YlEI.
Proof.
intros ps body sh D s w vs kx kr M W L Sh(_&Hx&Hr)r t k E Nt K.
pose proof(YY3 F ps body sh D s w vs kx(fun _ _ k=>k<=100)M W L Sh(conj Hx(fun _ _ _ B _=>B))r t k E Nt K)as P.
destruct r as[[]|];try exact P.
destruct P as(_&_&Le).
pose proof reserve_decl as B;unfold YlN in B;rewrite B in D;injection D as<- <- <-.
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
assert(N0:Ya s(strlit "n")n)by(unfold Ya;rewrite L;reflexivity).
destruct(YdU s t n _(proj1 M)N0 E)as(p&P&G&Hi&V&Mem&Gt).
destruct W as[Wm Wg];rewrite Wg in P.
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YJf|apply Hr;[exact Le|]].
exists p;split;[exact V|].
unfold cursor;cbn[wg wm];rewrite Gt,FLOOKUP_UPDATE,P;cbn[fst snd].
split;[reflexivity|split;[exact Hi|split;[congruence|]]].
intros[C|(O&Bn)];[exact(G C)|exact(YlEG p n O Bn)].
Qed.
Lemma YlEK p u v bytes:YlEH[ValWord bytes]u(ValWord p)v ->cursor u=w2n p/\ (cursor u<=2952790016 \/ordinaryDomain p/\ w2n bytes<=4096 ->w2n p+w2n bytes<=cursor v) /\cursor v<=2952790016/\wm v=wm u.
Proof. intros(q&E&U&C&M&B);injection E as<-;auto. Qed.
End QdWT.
Module QdWU.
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
Import QdWK QdWL QdWM QdWO QwV QdWP QdWS QdWT.
Definition copy_choice:spec:=fun vs w kx kr=>exists a,YlDY a 2952790016 vs w kx kr.
Definition mod_helpers:specs:=[(strlit "heap_mark",mark_result);(strlit "max",YlDw);
(strlit "alloc",YlEI);(strlit "bn_from_be",tracked decode_args 160000 decoded);
(strlit "digits_len",tracked word_pair 26000 counted);(strlit "be_top_bit",exponent);
(strlit "memcpy",copy_choice);(strlit "memzero",YlDS);
(strlit "bn_to_be",tracked encode_args 160000(fun _ _ _ _=>True));(strlit "heap_release",Ygf 100)].
Definition mod_specs:=List.app(YlDn 2952790016)mod_helpers.
Theorem helpers_ok F:@specs_ok F mod_specs.
Proof.
unfold mod_specs;cbn[YlDn List.app].
apply specs_cons;[|apply specs_cons].
{ exact(YlDo F 2952790016 ltac:(reflexivity) (strlit "bn_mul")YlDl eq_refl). }
{ exact(YlDo F 2952790016 ltac:(reflexivity) (strlit "bn_mod") (YlDm 2952790016)eq_refl). }
unfold mod_helpers;repeat apply specs_cons.
- apply Yl24.
- apply max_ok.
- apply YlEJ.
- apply from_spec.
- apply QdWC.count_spec.
- apply YlE0.
- intros ps p sh D s w vs kx kr M W L Sh(a&Spec);exact(YlDZ F a 2952790016 ltac:(reflexivity)ps p sh D s w vs kx kr M W L Sh Spec).
- exact(YlDT F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YkPo F)).
- apply YlE4.
- apply YkS4.
- apply specs_nil.
Qed.
End QdWU.
Module QdWV.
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
Import QdWP QdWQ QdWR QdWU QdWS QdWT.
Local Transparent Yh guestAst.
Lemma mod_decl:YlN(strlit "modexp") [(strlit "bp",One);(strlit "blen",One);(strlit "ep",One);(strlit "elen",One);(strlit "mp",One);(strlit "mlen",One);(strlit "out",One)] (Yi guestFn_modexp)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Definition YlEL(vs:list(panSem.v 64)) (_:world):Prop:=match vs with[_;panSem.Val(Word blen);_;panSem.Val(Word elen);_;panSem.Val(Word mlen);_]=>w2n blen<=1024/\ w2n elen<=1024/\w2n mlen<=1024|_=>False end.
Definition YlEM:N:=1530000000000.
Theorem YlEN F:@spec_ok F(strlit "modexp") (tracked YlEL YlEM(fun _ _ _ _=>True)).
Proof.
apply(body_ok F mod_specs 60 _ _ _ _ _(helpers_ok F)mod_decl eq_refl).
intros vs w kx kr Sh(Few&X&R).
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdTJ.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdTJ.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdTJ.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdTJ.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdTJ.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdTJ.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdTJ.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct Few as(Bl&El&Ml).
unfold guestFn_modexp,mod_specs,mod_helpers,mark_result,YlDw,YlEI,YlDS,exponent,YlEM in*;cbn[Yi body List.app YlDn].
Ltac pay X R:=solve[apply X;unfold after in*;lia|apply R;[unfold after in*;lia|exact I]].
lwalk;try(pay X R).
- exact Ml.
- change(w2n w1<=512);pose proof(YlEC _ _ Ml Sh);lia.
- change(w2n mlen<=4096);lia.
- exact Bl.
- destruct(YlEC _ _ Ml Sh)as(Me&Mlim);destruct(YlEC _ _ Bl Sh0)as(Be&Blim).
destruct H9 as(E9&maxw&Eq9&Max);injection Eq9 as<-;subst w'3.
destruct H6 as(E6&j&Eq6&J&_&Nz);subst w'2.
assert(Cn:w2n w3=j)by(injection Eq6 as ->;apply small_word;unfold wrap;lia).
assert(N1:0<j)by(destruct j;[injection Eq6 as ->;vm_compute in H7;discriminate H7|lia]).
rewrite YlED in Max by lia.
destruct H4 as(Sm&_&G&Ordinary);rewrite<-Me in Sm,Ordinary.
assert(Cur:cursor w'1=cursor w'0)by(unfold cursor;rewrite G;reflexivity).
destruct H25 as(_&Frame&_);rewrite<-Be in Frame.
apply YlEK in H2;destruct H2 as(P2&L2&B2&W2).
apply YlEK in H11;destruct H11 as(P11&L11&B11&W11).
apply YlEK in H13;destruct H13 as(P13&L13&B13&W13).
apply YlEK in H15;destruct H15 as(P15&L15&B15&W15).
apply YlEK in H17;destruct H17 as(P17&L17&B17&W17).
apply YlEK in H19;destruct H19 as(P19&L19&B19&W19).
apply YlEK in H21;destruct H21 as(P21&L21&B21&W21).
apply YlEK in H23;destruct H23 as(P23&L23&B23&W23).
rewrite !plus_eight in L2,L11,L19,L21 by lia.
rewrite YlEE in L13,L15,L23 by lia.
rewrite YlEE,YlED in L17 by(rewrite ?YlED by lia;lia).
match type of L2 with ?P ->_=>assert(Init:P)by(right;split;[apply Ordinary;lia|lia]);specialize(L2 Init)end.
match type of L11 with ?P ->_=>assert(Next:P)by(left;lia);specialize(L11 Next)end.
specialize(L13(or_introl B11)).
specialize(L15(or_introl B13)).
specialize(L17(or_introl B15)).
specialize(L19(or_introl B17)).
specialize(L21(or_introl B19)).
specialize(L23(or_introl B21)).
assert(A:arranged w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1)by(unfold arranged;repeat split;lia).
set(dig:=Yjl w'1 w2(w2n w3-1)).
assert(Good:0<w2n dig/\w2n dig<2^32)by(unfold dig;rewrite Cn;apply(YlEF _ _ _ _ Sm N1 J(Nz N1))).
set(addr:=cell w2(w2n w3-1)).
assert(Top:YgZ w'11 addr=dig).
{ unfold YgZ;rewrite Frame by(exact(YlE8 _ _ _ _ _ _ _ _ _ _ _ _ A)).
rewrite W23,W21,W19,W17,W15,W13,W11;reflexivity. }
exists dig,addr;split;[exact(proj1 Good)|split;[exact(proj2 Good)|]].
apply conj;[split|].
+exact(YlEA _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 _ _ ltac:(lia)Top).
+exact(YlEB _ _ _ _ _ _ _ _ _ _ _ _ A w6 w4 w7 ltac:(lia)ltac:(lia)ltac:(lia)).
+split;intros;[apply X;unfold after,fast_price,quick_long,quick_round in*;lia|].
assert(Ns:w2n w3<=256)by lia.
assert(Rclear:QbFb.YkL addr 2952790016 w8(8*w2n w3))by exact(YlE9 _ _ _ _ _ _ _ _ _ _ _ _ A).
assert(Lt:2*w2n w3<=w2n w5)by lia.
clear P2 L2 B2 W2 P11 L11 B11 W11 P13 L13 B13 W13 P15 L15 B15 W15 P17 L17 B17 W17 P19 L19 B19 W19 P21 L21 B21 W21 P23 L23 B23 W23.
unfold fast_price,quick_long,quick_round in H2.
lwalk;try(pay X R).
*constructor;[apply QjJ.top_all|constructor;[apply QjJ.inside_of;cbn[fst snd];lia|constructor]].
*change(w2n(w3*n2w 8)%w<=4096);rewrite YlEE by lia;lia.
*exact Ml.
*exact Ml.
*exists addr;unfold YlDY;open_tracked.
-- split;[change(w2n(w3*n2w 8)%w<=4096);rewrite YlEE by lia;lia|].
change(QbFb.YkL addr 2952790016 w8(w2n(w3*n2w 8)%w));rewrite YlEE by lia;exact Rclear.
-- intros;pay X R.
-- intros;lwalk;try(pay X R).
destruct H9 as(Bits&Eq);subst w'3.
change(18446744073709551615<=w2n w13 \/w2n w13<=8191)in Bits.
assert(Steps:w2n w13<=8192).
{ destruct Bits;[|lia].
pose proof(Ymh w13)as Hi;unfold wrap in Hi.
assert(E:w13=n2w 18446744073709551615)by(rewrite<-(n2w_w2n w13);f_equal;lia).
rewrite E in H11;vm_compute in H11;discriminate. }
assert(T12:YgZ w'12 addr=dig)by(unfold YgZ;rewrite H15,H4;exact Top).
rewrite<-(n2w_w2n w13).
refine(YlDr w12 w11 w10 w9 w8 w7 w6 w5 w4 w3 w2 w1 w0 bp blen ep elen mp mlen out 2952790016 dig w'12(w2n w13)_ 46 mod_helpers _ _ _ _(proj1 Good) (proj2 Good)Ns(YlE7 _ _ _ _ _ _ _ _ _ _ _ _ A)_ _ Steps _ _).
++exact(YlEA _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 _ _ ltac:(rewrite YlED by lia;lia)T12).
++exact(YlEB _ _ _ _ _ _ _ _ _ _ _ _ A w9(n2w 2*w3)%w w8 ltac:(rewrite YlED by lia;lia)ltac:(unfold arranged in A;lia)ltac:(unfold arranged in A;lia)).
++intros;pay X R.
++intros;unfold YlDp;lwalk;try(pay X R);exact Ml.
Qed.
End QdWV.
Module QdWW.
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
Local Opaque evaluate Yh guestAst source_work YK4 YaW length_state.
Import QdJx QdTK QdWV.
Definition sizes:list rng:=[top;(0,1024);top;(0,1024);top;(0,1024);top].
Definition YlEO:row:=(strlit "modexp",(sizes,(YlEM,top))).
Lemma YlEP F:row_fine F YlEO.
Proof.
refine(Ykcn F(strlit "modexp")sizes YlEM top _).
intros ps p sh D s w vs kx kr M W L Sh(A&X&R).
refine(YlEN F ps p sh D s w vs kx kr M W L Sh(conj _(conj X(fun v u k B _=>R v u k B(top_all v))))).
pose proof mod_decl as B;unfold YlN in B;cbn[fst snd]in D;rewrite B in D;injection D as<- <- <-.
unfold sizes in A.
change(List.map snd _)with[One;One;One;One;One;One;One]in Sh.
destruct(QdTK.next_word _ _ Sh)as(bp&vs1& -> &Sh1).
destruct(QdTK.next_word _ _ Sh1)as(blen&vs2& -> &Sh2).
destruct(QdTK.next_word _ _ Sh2)as(ep&vs3& -> &Sh3).
destruct(QdTK.next_word _ _ Sh3)as(elen&vs4& -> &Sh4).
destruct(QdTK.next_word _ _ Sh4)as(mp&vs5& -> &Sh5).
destruct(QdTK.next_word _ _ Sh5)as(mlen&vs6& -> &Sh6).
destruct(QdTK.next_word _ _ Sh6)as(out&vs7& -> &Sh7).
destruct vs7;[|discriminate Sh7];clear Sh Sh1 Sh2 Sh3 Sh4 Sh5 Sh6 Sh7.
destruct(next_range _ _ _ _ A)as(_&A1);destruct(next_range _ _ _ _ A1)as(B1&A2).
destruct(next_range _ _ _ _ A2)as(_&A3);destruct(next_range _ _ _ _ A3)as(E1&A4).
destruct(next_range _ _ _ _ A4)as(_&A5);destruct(next_range _ _ _ _ A5)as(M1&A6).
apply Ykcs in B1,E1,M1;cbn[YlEL];lia.
Qed.
Definition YlEQ:state2:=List.fold_left(take trial_text) (List.firstn 11 sharp_plan) (YK4,[YlEO]).
Lemma YlER F:good F YlEQ.
Proof.
unfold YlEQ;apply(plan_good F trial_text(trial_text_ok F)).
split;[exact(@Qa5U.YarS F)|constructor;[apply YlEP|constructor]].
Qed.
End QdWW.
Module QdWX.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QdJo QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Definition lean_rate:N:=3200000000000000.
Definition rows_fun:=mlstring ->list rng ->option(N*rng).
Definition least(A B:rows_fun):rows_fun:=fun f args=>match A f args,B f args with Some x,Some y=>Some(if fst x<=?fst y then x else y)|Some x,None=>Some x|None,o=>o end.
Definition holds {F} root(start:state 64 F) (T:rows_fun):Prop:=forall f args out,T f args=Some out ->YA1 root start f args out.
Lemma least_holds {F} root(start:state 64 F)A B:holds root start A ->holds root start B ->holds root start(least A B).
Proof.
intros Ha Hb f args out Q;unfold least in Q;destruct(A f args)as[x|]eqn:X;destruct(B f args)as[y|]eqn:Y;try discriminate Q;
[destruct(_<=? _)|..];injection Q as<-;first[exact(Ha _ _ _ X)|exact(Hb _ _ _ Y)].
Qed.
Lemma fine_rows {F} root(start:state 64 F)T:rows_ok T F ->holds root start T.
Proof. intros H f args out Q ps body sh D s vs _;exact(H f args out Q ps body sh D s vs). Qed.
Definition no_loops:renv ->exp 64 ->prog 64 ->option N:=fun _ _ _=>None.
Lemma no_loops_hold {F} root(start:state 64 F):YG5 root start no_loops.
Proof. intros l e q n Q;discriminate Q. Qed.
Definition base_rows:rows_fun:=known(Yc7 Yht)sharp_rows.
Definition curves:rows_fun:=known YH1 YJv.
Definition digits:rows_fun:=least base_rows(known(fst YlEQ) (snd YlEQ)).
Local Abbreviation grown T p:=(tier lean_rate T no_loops 100[]p).
Definition run_body:prog 64:=Yi guestFn_run_precompile.
Lemma grown_paid {F} root(start:state 64 F)T p n:holds root start T ->grown T p=Some n ->forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n.
Proof.
intros H Q s Re M Hp;exact(Yl8n lean_rate T no_loops root start H(no_loops_hold root start)100%nat p[]n s Q Re M Hp(knows_none F s)).
Qed.
Definition body_of(o:option(list(mlstring*shape)*(prog 64*shape))):prog 64:=match o with Some(_,(p,_))=>p|None=>panLang.Skip end.
Lemma row_from {F} root(start:state 64 F)f p n:FLOOKUP Yh f=Some([],(p,One)) ->
(forall s,reached root start p s ->mapped s ->has_heap s ->Yff lean_rate s p n) ->YdS lean_rate root start(f,([],n)).
Proof.
intros D P ps body sh D' s vs Re M Hp _ _ _.
assert(E:body=p)by exact(f_equal body_of(eq_trans(eq_sym D')D)).
clear D D';subst body;exact(P s Re M Hp).
Qed.
Lemma grown_holds {F} root(start:state 64 F)T f p n:FLOOKUP Yh f=Some([],(p,One)) ->holds root start T ->grown T p=Some n ->YdS lean_rate root start(f,([],n)).
Proof. intros D H Q;exact(row_from root start f p n D(grown_paid root start T p n H Q)). Qed.
Definition modexp_paid:N:=14854561479910.
Definition grown_names:list(mlstring*N):=[(strlit "pre_ecrecover",127);(strlit "pre_sha256",175);(strlit "pre_ripemd160",175);(strlit "pre_p256verify",127);
(strlit "pre_bls_g1_msm",4773);(strlit "pre_bls_g2_msm",4775);(strlit "pre_bls_pairing",2454);(strlit "pre_modexp",modexp_paid)].
Definition grown_rows:list Ydi:=List.map(fun a=>(fst a,([],snd a)))grown_names.
Definition pair_row:Ydi:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Lemma check_ecrecover:YfY(grown base_rows(Yi guestFn_pre_ecrecover))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_sha:YfY(grown base_rows(Yi guestFn_pre_sha256))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_ripemd:YfY(grown base_rows(Yi guestFn_pre_ripemd160))175=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_p256:YfY(grown base_rows(Yi guestFn_pre_p256verify))127=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g1:YfY(grown curves(Yi guestFn_pre_bls_g1_msm))4773=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_g2:YfY(grown curves(Yi guestFn_pre_bls_g2_msm))4775=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_pairs:YfY(grown curves(Yi guestFn_pre_bls_pairing))2454=true. Proof. vm_compute;reflexivity. Qed.
Lemma check_modexp:YfY(grown digits(Yi guestFn_pre_modexp))modexp_paid=true. Proof. vm_compute;reflexivity. Qed.
 
Definition pre_new:N:=735866798490317.
Lemma new_computed:YfY(walk lean_rate base_rows no_loops(pair_row::grown_rows)200[]run_body)pre_new=true. Proof. vm_compute;reflexivity. Qed.
Lemma pair_decl:FLOOKUP Yh(strlit "pre_alt_bn128_pairing_check")=Some([],(Yi guestFn_pre_alt_bn128_pairing_check,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma pair_floor:floor_ok(Yi guestFn_pre_alt_bn128_pairing_check)=true.
Proof. vm_compute;reflexivity. Qed.
Ltac declared:=vm_compute;reflexivity.
Lemma decl_ecrecover:FLOOKUP Yh(strlit "pre_ecrecover")=Some([],(Yi guestFn_pre_ecrecover,One)). Proof. declared. Qed.
Lemma decl_sha:FLOOKUP Yh(strlit "pre_sha256")=Some([],(Yi guestFn_pre_sha256,One)). Proof. declared. Qed.
Lemma decl_ripemd:FLOOKUP Yh(strlit "pre_ripemd160")=Some([],(Yi guestFn_pre_ripemd160,One)). Proof. declared. Qed.
Lemma decl_p256:FLOOKUP Yh(strlit "pre_p256verify")=Some([],(Yi guestFn_pre_p256verify,One)). Proof. declared. Qed.
Lemma decl_g1:FLOOKUP Yh(strlit "pre_bls_g1_msm")=Some([],(Yi guestFn_pre_bls_g1_msm,One)). Proof. declared. Qed.
Lemma decl_g2:FLOOKUP Yh(strlit "pre_bls_g2_msm")=Some([],(Yi guestFn_pre_bls_g2_msm,One)). Proof. declared. Qed.
Lemma decl_pairs:FLOOKUP Yh(strlit "pre_bls_pairing")=Some([],(Yi guestFn_pre_bls_pairing,One)). Proof. declared. Qed.
Lemma decl_modexp:FLOOKUP Yh(strlit "pre_modexp")=Some([],(Yi guestFn_pre_modexp,One)). Proof. declared. Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Lemma base_hold:holds root start base_rows.
Proof. exact(Ylv root start Yht Given). Qed.
Lemma curves_hold:holds root start curves.
Proof. exact(fine_rows root start curves(known_ok F YH1 YJv YUM YWm)). Qed.
Lemma digits_hold:holds root start digits.
Proof.
refine(least_holds root start _ _ base_hold(fine_rows root start _ _)).
assert(G:good F YlEQ).
{ exact(YlER F). }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Lemma grown_hold:List.Forall(YdS lean_rate root start)grown_rows.
Proof.
unfold grown_rows,grown_names;cbn[List.map fst snd].
repeat apply List.Forall_cons;[..|apply List.Forall_nil].
- exact(grown_holds root start _ _ _ _ decl_ecrecover base_hold(Ygv _ _ check_ecrecover)).
- exact(grown_holds root start _ _ _ _ decl_sha base_hold(Ygv _ _ check_sha)).
- exact(grown_holds root start _ _ _ _ decl_ripemd base_hold(Ygv _ _ check_ripemd)).
- exact(grown_holds root start _ _ _ _ decl_p256 base_hold(Ygv _ _ check_p256)).
- exact(grown_holds root start _ _ _ _ decl_g1 curves_hold(Ygv _ _ check_g1)).
- exact(grown_holds root start _ _ _ _ decl_g2 curves_hold(Ygv _ _ check_g2)).
- exact(grown_holds root start _ _ _ _ decl_pairs curves_hold(Ygv _ _ check_pairs)).
- exact(grown_holds root start _ _ _ _ decl_modexp digits_hold(Ygv _ _ check_modexp)).
Qed.
Lemma run_from R n:List.Forall(YdS lean_rate root start)R ->walk lean_rate base_rows no_loops R 200[]run_body=Some n ->Yb3 lean_rate root start run_body n.
Proof.
intros Rs Q s Re M H;refine(walk_ok lean_rate base_rows no_loops R root start base_hold(no_loops_hold root start)Rs 200 run_body[]n s Q Re M H _).
intros x a u Bad;discriminate Bad.
Qed.
 
Definition pairs_funded:Prop:=forall s,reached root start Yn3 s ->mapped s ->frame_values s.
Theorem run_precompile_paid:pairs_funded ->Yb3 lean_rate root start run_body pre_new.
Proof.
intro V;refine(run_from _ _(List.Forall_cons _ _ grown_hold) (Ygv _ _ new_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YHn lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdWX.
Module QdWY.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Import QJB Qfg QMe QDi QLj QAG QxQ QJ Qaa QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8 Qn2 QrK Qxh Qgt QOU Qlq QeO Qde.
Import words.
Import QPj QyP QdJo QnX QdJl Qa6h Qa6q QdWW QdTM QdWX QdW8 QdWB.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst source_work.
 
Definition few_row:Ydi:=(strlit "pre_alt_bn128_pairing_check",([],few_wrapper_price)).
Definition few_pre:N:=38104495843993.
Eval vm_compute in walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body.
Lemma few_computed:YfY(walk lean_rate base_rows no_loops(few_row::grown_rows)200[]run_body)few_pre=true. Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(YbU root start)Yht.
Definition pairs_funded:Prop:=forall s,reached root start Yn3 s ->mapped s ->frame_values s.
Theorem few_precompile_paid:pairs_funded ->Yb3 lean_rate root start run_body few_pre.
Proof.
intro V;refine(run_from root start Given _ _(List.Forall_cons _ _(grown_hold root start Given)) (Ygv _ _ few_computed)).
refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YHn lean_rate s _ _ pair_floor M H(few_pairs_work root start s Re M(V s Re M))).
Qed.
End Prices.
End QdWY.
Module QdWZ.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw QdW8.
Local Opaque evaluate Yh guestAst.
 
 
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bn254_pairing_check")p|_=>false end.
Example pair_marked:pair_mark Yn3=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_alt_bn128_pairing_check"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s Yn3 e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yh ->excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yn1 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_alt_bn128_pairing_check").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykj name,s)=(None,t) ->False.
Proof.
unfold Ykj;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykj name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykj name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Ykj in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXP _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgF _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgF _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXP _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgF _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match Yn3 with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yh ->reached Yn3 s Yn3 e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfi _ _ _ _ C Edge)as Cu.
destruct Yn3 eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yh ->frame_values s ->pairs_ok YN1 s.
Proof.
intros C V;refine(pairs_lexical[check_name]YN1 s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=Yn3)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yh)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdWZ.
Module QdWa.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWZ QkT Qj8 QaU QacO Qbu Qbe Qah QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_alt_bn128_pairing_check").
Example YksI:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YksI as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YN1)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yh ->
(forall p,reached Yj1 entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yj1 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yj1 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdWa.
Module QdWb.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWZ QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdWa QSw QbfS QbfT QvF Q1j QYG Qee QdW8.
Local Opaque evaluate Yh guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yj1 entry ->late_run lower Yj1 entry ->YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyw entry child cr msg ->reached Yj1 entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yj1,entry)))).
{ destruct(evaluate(Yj1,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0f input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgX en child(cr+n2w 103)%w).
{ apply(YtJ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgX x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtJ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YW7 input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTL input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfK z Yj1 entry/\reached Yj1 entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd8(w2n cr)(globals entry) /\YgX entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfK z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfK z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yj1)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqo op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGE op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YtJ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfK z ->late_run lower YfK z ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybv op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb8 z p bs tx msg fence first).
{ exact(YeO z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydu cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKH cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgW p entry);[intros Ow;apply Yhg;exact(eq_sym Ep)|exact(YgW z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdWb.
Module QdWc.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdWZ QdWa QdWb QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yi guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybo s c x ->YN c(strlit "start_child")a ->exists v,reached Ybo s message_site v/\lreach message_site v c x/\YA3 call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybo s)as Root;rewrite begin_generic_shape in L;change(reached Ybo s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEX(Dec(strlit "msg")One(Ya9(strlit "ev")112)YaoW)))s)in Root.
destruct(YlZ _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMt y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlZ _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiO.YRn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya9(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YU5(snd YxK))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoy _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybo s(snd YxK)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlZ _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yh)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yh)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEX=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybi key YEX Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qth.child_msg_site,Ybo in L;rewrite Yaow in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YQy en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAg v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Yl8w v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAf en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaot en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yh ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfK(YjB e) ->pairs_ok YfK(YjB e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxc _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap1 e K))in Run;injection Run as<-.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybo g YfK z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfK z) ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybo g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbN _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjB e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjB e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjB e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YL2;rewrite<-(proj2 Mx);exact Dm0. }
unfold Ybz;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF6 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNV;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo g ->late_run lower Ybo g ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydu cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgW g z _ _ _ _ _ sender Pass Sender)(YgW g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdWc.
Module QdWd.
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
Import Qxo QNW Qb5 QPZ QO5 Qm3 Qbf QiK QcXx QdRB.
Import QmH QCV Q0H QSP Qa5.
Import QOZ QuE Q5T QPD Qx7 Qh5 QbU Qbg Qf1 QjI Qcr QcXu QDt QvA Qi1 Qks Qae Qad Qd0 QDf Q2Q QaC Ql3 QsL QAB QjF QkU Qqi Qkh Qav QCF QfZ QcRV QR9 QnT QcV9 QQZ QaA QU7 Qbbl QcLn QcLl QcLm Qnm QgB QcRO QcRG QcVB QcVC QSr QkC.
Import QcXh QbI QZc Qyf QeH QEJ QcMn Qsi QbS Qfb QcRT QcVE QcOg QhC Qas QcXi QdQg QdQf QdQb QdQc QdQZ QdQU QdQe QdQd QcOQ Q9f QcLW Qla QcVD QcOR QcOU QcOh QcNX QcMe QB9 QdQh QdQi Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI.
Import QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes QaJ FrameIterationWork QbZ QbV Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7.
Import Qea Qaf Qao QKS QDe Qdo QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QdQk Qpe QX6 Q3l QjK Qli.
Import QbD QdQj QdQs QdRF QdRG QdC Q3Z Qm1 Q7E QNr QJc QEe Qjq Qeq QvE QyT QEC QVt QHO QZ Qby QhN Qkx Qam QhK QdZ QkT QacO Qbu Qbe Qah QB2 Qce Qqv QeF QbsH QyR Qe0 Qbp Qe7 Qcx Qe3 QnY Qo5 Qadw QAs QOn QbsB Qj0 QbsE Qcf QKY Qwd QbsI Qbde Qbdd QbdP Qa53 QaN QbK Qau Qa8 Qf9 Qkg QyW QID QdTW QdTX.
Open Scope N_scope.
Import ListNotations.
Import QbsI Qxo Qq9 QcIj QcXZ Qk7 QNn QcaF QcaD QcaH QcaM QbsB QbsU Q2c QdTY QdTZ.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition bounded_inputs(g:S):=exists size gas,Ya g(strlit "gas")gas/\Ya g(strlit "in_size")size/\w2n size<=2^32/\w2n gas<=30002500.
Lemma start_view(s h:S)ev rec:Yl h=Yl s ->Yaz s ev rec ->Yad s ev ->Y8 s ->Ydw s ev ->YlW s ev rec h.
Proof.
intros Eq Ex Buf Ar Al.
refine(YHX s s h ev rec(f_equal(@Yy _)Eq)_).
exact(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Buf Ar))Al).
Qed.
Lemma same_spendable(s h:S)ev:Yl h=Yl s ->spendable h ev=spendable s ev.
Proof. intro Eq;unfold spendable,Ybj,Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). Qed.
Theorem paid_inputs op(start s h:S)ev rec c x args b ls rt:(op=241 \/op=242) ->mapped start ->reached QG.entry_call start(Yi(YaA op))h ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Ydw s ev ->spendable s ev<=30000002 ->YifZ h(YaA op)ev rec ->
(forall o node a0,YN node(strlit "get_account")a0 ->Y6R(YeC op)h o ev rec node(strlit "get_account")a0) ->lreach(Yi(YaA op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Eq Fr Gap Ex Buf Ar Al Cap Writes Getter L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Yl9J op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Yl9L op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Yl9H pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&Fv&_&Gas&Len).
assert(Path':caller_path Yb0 tgt v(Yi(YaA op))h).
{ replace Yb0 with(Yl97 op)by(destruct Op as[->| ->];reflexivity);exact Path. }
destruct(Yifi s h start op ev rec v tgt Op Eq Buf Ar M At Fr Gap Ex Writes Getter Al Path')as(_&a0&b0&c0&d0&gas' &_&Fv' &Paid).
rewrite Fv in Fv';injection Fv' as<-.
exists(Yhk i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
Theorem quiet_inputs op(start s h:S)ev rec c x args b ls rt:(op=244 \/op=250) ->mapped start ->reached QG.entry_call start(Yi(YaA op))h ->mapped s ->Yl h=Yl s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->Ydw s ev ->spendable s ev<=30000002 ->YifQ h(YaA op)ev rec ->lreach(Yi(YaA op))h c x ->YN c(strlit "generic_call")args ->QJ.entry_call x(strlit "generic_call")args b ls rt ->bounded_inputs(set_locals ls(dec_clock x)).
Proof.
intros Op M At Ms Eq Fr Gap Ex Buf Ar Al Cap Writes L Here Enter.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Op4:call_op op)by(unfold call_op;tauto).
destruct(Yl9J op h c x args Op4 L Here)as(pay&v&tgt&Path&Lv&Shape).
pose proof(start_view s h ev rec Eq Ex Buf Ar Al)as View.
destruct(Yl9L op s h v tgt ev rec Op4 Mh Fr Gap View ltac:(rewrite(same_spendable s h ev Eq);exact Cap)Path)as(i&j&m&n&Size&Fit).
destruct(Yl9H pay v c x args b ls rt i j m n Shape(YP _ _(proj1 Mh)_ _(cut_path_reaches _ _ _ _ _ Path))Size Lv Here Enter)as(gas&_&Fx&Gas&Len).
assert(Start:caller_path Yhd(Y4u(Yi(YaA op)))x(Yi(YaA op))h).
{ assert(Which:exists d,op=quiet_op d)by(destruct Op as[->| ->];[exists true|exists false];reflexivity).
destruct Which as(d& ->).
destruct(Yl4T d)as(Cut&N1&Free&_).
destruct(cut_state(Yn8[strlit "generic_call"])Yhd ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(Yi(YaA(quiet_op d)))_ h c x Cut Free(Yxc[strlit "generic_call"]_ _ _ Here eq_refl)L)as(w&pre&In&Cp&_).
destruct(YgU _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&l0&r0&val&t&_&_&_&_&Tail)].
- destruct d;exact Cp.
- exfalso;exact(YgF _ _ _ _ _ _ Tail Here N1). }
assert(Before:forall y,caller_path Yty(request_site(YOa(Yi(YaA op))))y(Yi(YaA op))h ->YlW s ev rec y/\spendable y ev+2<=spendable s ev).
{ intros y Py;destruct(YifU s h op ev rec y Op Eq Buf Ar Ms Fr Gap Ex Writes Al Py)as(V&P);split;[exact V|lia]. }
pose proof(Yl93 start s h x op ev rec gas Op M At Fr Gap
Before Start Fx)as Paid.
exists(Yhk i j m n),gas;split;[exact Gas|split;[exact Len|split;[exact Fit|lia]]].
Qed.
End QdWd.
Module QdWe.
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
Import Qxo QNW Qb5 QPZ QO5 Qm3 Qbf QiK QcXx QdRB.
Import QmH QCV Q0H QSP Qa5.
Import QOZ QuE Q5T QPD Qx7 Qh5 QbU Qbg Qf1 QjI Qcr Qbu QcXu QDt QvA Qi1 Qks Qae Qad Qd0 QDf Q2Q QOn QaC Ql3 Qcf QsL QAB QjF Qkg QkU Qqi Qkh Qav QCF QaN QfZ QcRV QR9 QnT QcV9 QQZ QaA QU7 Qbbl QcLn QcLl QcLm Qnm QgB QcRO QcRG QcVB QcVC QSr QkC.
Import QcXh QbI QZc Qyf QeH QEJ QcMn Qsi QbS Qfb QcRT QcVE QcOg QhC Qas QcXi QdQg QdQf QdQb QdQc QdQZ QdQU QdQe QdQd QyR QcOQ Q9f QcLW Qla Qbp QcVD QcOR QcOU QcOh QcNX QcMe QB9 QdQh QdQi Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI.
Import QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QdQk Qpe QX6 Q3l QjK Qli.
Import QbD QdQj QdQs QdRF QdRG QdC Q3Z Qm1 Q7E QNr QJc QEe Qj0 Qjq Qeq Qbe QvE QyW QyT QEC QVt.
Open Scope N_scope.
Import ListNotations.
Import Q4T QcaP QcaH QbsI Qxo Qe7 Qf9 QID QdWZ QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(YaA op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let builder:=BuilderKeyBuffer buf in
Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEc s tx ->Ydw s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,reached QG.entry_call start Ybo g ->(forall r t,evaluate(Ybo,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g) ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YVr cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=YaA op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yi f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yifl input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYs o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yi f0)h Ybo en)by exact(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yi f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb0(Yi f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybv pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaK;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yep s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Yl3t s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl4O input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl3w cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl4P input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYi h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yi0 pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yep pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaK;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdWe.
Module QdWf.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdWZ QdWc QdWe QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached YA s(Yi(YaA op))h ->Yl h=Yl s ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Yl3u s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yn0 s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaN _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdWf.
Module QdWg.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTd QdWc QdTS Qbsg Qbsf Qa59 QHO QD7 QdWZ QdWa QdWb QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiC en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yht4 en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yl9O en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiC z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1W p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymd g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdWg.
Module QdWh.
Import byte.
Import Qjt QOM QOi QiA QMk QDc QLB QhC QpQ QdN Qbn Qbe QEy QD4 QPB QKp QgK QxR Qb7 Qa6 Qc9 QdT QzQ Qts QN7 Qaq Qbv QmR QOF QGq QPq QNm QMf QcZ QiZ Qgp Qo1 QiW Qkl Qxv Qx9 QQF Qbo QOy QPh QOz QQT QI1 Qty QbD QAZ QPn QDe QRy Qny QRz QRA QRs QRB QaW Qug QNg QOj Qbm QRQ QRd QxN QJj Qmv Qa2 Qmy Qao QaL QaG QqA QvA QCd.
Import QFa QSc Q2m Qqi Qk5 QPc Q2L Qth QcH MessageFields.
Import Qaw Qa4 QeD Qa5 QpL Qgk QaZ QMK Qyf QQG QBp QRw QO1 QNP QB9 QeH Qkd QQg QIo QEJ QQa QR2 QyZ Qvc Qm5 QjX QBm QDh QbJ QT3 Qvy QUb QUw QUc QUd QRT Qom Ql8 QaO QkU QuB Qjq QtM QqV Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Q3T QbH Qix QRg Qdk QfR QJe QQQ QaN Qbp QbU QfI Qbt Qgy QaY QuG Qby Qe3 QNn QGz QhI QNj QnT QuE Qhe Qxo QNW QNr Qkg Qbg Qf1 Qrs QPZ QvE QDt QO5 Qm3 Qks Qbf QiK.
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
Import QuO Qp6 Qtv Qfa Qn9 QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QpG QjB QzC Qwn Qgf QeI QdC QBU Qwf Qlz QrJ QfO Qm4 QrC Qvf Qr6 QuS QrS Qfo QaA Qb5 Qhr Qdz QoG Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qq0 QuV Qu8 QtC Qj3 QkG QkN QhQ QtS Qsy Qra QrY QuZ QrA QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw Qkq Qad Qap QiJ QfQ Qu5 QlT QjT.
Import Qja SiteTracker QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX.
Import QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 QU Qbk Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre QrN QeX QtR QoH Qn4.
Import QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD.
Import QvX QvY Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2.
Import Qde QpK Qcg QAj QzB QBI QzR QBy IRBackCapBuilderShift.
Import QjK Qli QAh Qdo Qh8 Quz QfM Qee Qb6 Qar.
Import Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai.
Import QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV QyT QTF QOn Qk7 QjI Qcc QDf QkC Qb0 QyW Qj0 QAC Qzr.
Import QHO QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2c QdWZ QdWg QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yi(YaA(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yep x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeX h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl4T b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybo)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybo g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybo,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywe input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:YaA(quiet_op b)=guestFn_op_staticcall \/YaA(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(YaA(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yar _ _(proj2 active_writer_table)(YdM(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymd g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFY(quiet_op b)y vs Ybo ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Yez input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdWh.
Module QdWi.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdWZ QdWc QdWe QaJ QcaE Q2c QdWd QdWh QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached YA s(Yi(YaA(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yi(YaA(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yep x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YifT input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdWi.
Module QdWj.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdWZ QdWa QdWb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qix Qav QfR Qj1 Qbp Qax Qcw QTF QG2 Qkd QyZ QBp QRw QyW QdQj QdWc QdTh QdW8.
 
Local Abbreviation creation_calls:=(Yn8[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcT=Some Y5g/\
excludes_site(Yn8[strlit "start_child"])(fun _=>true)(before_mark message_mark YcT)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark Yl4)(functions guestAst)=true/\
forallb(YaG message_mark Yjn)(functions guestAst)=true/\excludes_site message_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbF g c x ->YN c(strlit "start_child")args ->exists m,reached YbF g YcT m/\lreach YcT m c x.
Proof.
intros L Here.
pose proof(Yxc[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxc[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbF gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgO gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghr=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghr extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YbF g0 ->lower<=clock x ->lreach YbF g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yn8[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcT _ g c x Cut Free(Yxc[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y5g in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkO message_mark start v Y5g lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yl9R en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YU1 in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdWj.
Module QdWk.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWZ QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdWa QU Qak QyW QjK QdTX QaN Qbp Q9P Qrl QaO Qaw QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuR Ykq.
Definition ca_body:=match Ykq with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yn8[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya9(strlit "ev")112)after_msg) /\
Ykq=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykq/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgF _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlZ _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdC en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yxc[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykq s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Yl92 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykq(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlZ _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybe v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFB _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgF _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgF _ _ _ _ _ _ In Here No).
Qed.
End QdWk.
Module QdWl.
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
Import Qak QaY Qbem QkY Qb0 QcOY QFu QxW Qah Qbm QcN7.
Import QFa QOy QPh QOz QQT QI1 Qee Qb6 Qty QT Qag Qc7 Qci QjA Qan QbD Qbg QaF QbG QbS QAZ Qaf QRy Qny QRz QRA QRs QRB QhD QvA QdC Qae Qbf QaW.
Import Qdo QuE Qhe Qyf Qbf2 QKS QeH Qar QY Qgw QU QcLK QIo QcLc QyZ QaJ QZ Qap Qaj QaD QrR Quu QQ QcOZ Qab Qai QAn QJ Qb8 Qac QPn QcRE QcRF QDe Q8i QcXq QcOa QDh Qaa QN QkC QG QNi Qaz Qau Qm1 Qla Qas QcXr.
Import QbeY QbeZ SiteTracker Qjq Qj0 Qax Qao QdG Qsi QyW QdQj QRT QdQl QdQm QSc QdQn QdQo QdQp QdQq QdQr QX6 Q3l QjK Qli Qug QJj QcR QCd QqA QRd.
Open Scope N_scope.
Import ListNotations.
Import QbfS QdQs QdWZ QdWa QdWb QdWk QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->QJ.entry_call w(strlit "start_child")YfzQ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhV w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbem.create_args=Some vs)in A.
cbn[Qbem.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yi guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YjB en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9W s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YnG w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDX w s msg Frame Seed Launch)as Start.
destruct(YVj s bs pl rows n bo arr tx log builder msg fence first Start(Yfp w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yi guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxc _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgF _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Ygi s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y69 en0 z).
{ apply Yghx;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Ygi,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Ygi Yi guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiZ z(strlit "csnap"::YfI)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfI ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4b s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl3o input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(Yg6 e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl3p bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl3r bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeX s ev rec(proj1(proj1(Yg6 e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl3q cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXH input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yi guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YnG z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(YeO z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydu cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKH cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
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
assert(LateE:late_run lower(Yi guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdWl.
Module QdWm.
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
Import QuE Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 Qla Qas QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI QdC QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo Qm1 QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QyW QdQk QdQs Qpe QX6 Q3l QjK Qli.
Open Scope N_scope.
Import ListNotations.
Import QbS QyT QdWZ QdWj QdWl Qav QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->Yl e=Yl a ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(Yfj d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yfj d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbF)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbN _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXS d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl3H root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl3Q input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3D cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdX a pre en bs tx Eq Spre))].
refine(conj(Yg6 e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfp pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yim a pre en _ _ _ _ _ _ Pass(Yon pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbF en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzQ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdWm.
Module QdWn.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT.
Open Scope N_scope.
Import QdWZ QdWm QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(Yfj d)h ->Yl h=Yl s ->pairs_ok(Yfj d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjQ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yn0 s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdWn.
Module QdWo.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw QdW8.
Local Opaque evaluate Yh guestAst.
 
 
Definition blue_pair:=Yi guestFn_pre_bls_pairing.
Definition pair_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "msg") &&hasc(strlit "bls_pairing_exec")p|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "pre_bls_pairing"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yh ->excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yn1 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
 
Local Abbreviation check_name:=(strlit "pre_bls_pairing").
Lemma leaf_never_falls {F}(s t:state 64 F)name:evaluate(Ykj name,s)=(None,t) ->False.
Proof.
unfold Ykj;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(panLang.Call _ _ _,s))as[[o|]u];[discriminate|].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=? _);discriminate.
Qed.
Lemma arm_falls {F} i name(s u:state 64 F):evaluate(If(pre_guard i)(Ykj name)panLang.Skip,s)=(None,u) ->u=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s(pre_guard i))as[[[w]|fs|nm fs]|];try discriminate.
destruct(negb _);[intro E;destruct(leaf_never_falls _ _ _ E)|rewrite evaluate_eqn;cbn[evaluate_body];congruence].
Qed.
Fixpoint last_free p(plan:pre_plan p):bool:=match plan with Last q=>negb(hasc check_name q)|Arm _ _ _ r=>last_free _ r end.
Lemma leaf_site {F} name(s x:state 64 F)c a:lreach(Ykj name)s c x ->YN c check_name a ->x=s.
Proof.
intros L Here;unfold Ykj in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&_&Bad)]];[contradiction Here| |].
- destruct(YXP _ _ _ _ In)as[(_& ->)|(b&v&Down&_)];[reflexivity|inversion Down].
- exfalso;exact(YgF _ _ _ _ _ _ Bad Here eq_refl).
Qed.
Lemma arm_site {F} p(plan:pre_plan p):last_free p plan=true ->forall(s x:state 64 F)c a,lreach p s c x ->YN c check_name a ->x=s.
Proof.
induction plan as[p|i name tail rest IH];cbn[last_free];intros Free s x c a L Here.
- apply negb_true_iff in Free;exfalso;exact(YgF _ _ _ _ _ _ L Here Free).
- unfold YaVb in L;destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(u&Run&Tail)]];[contradiction Here| |].
+destruct(YXP _ _ _ _ In)as[(-> &_)|(b&v&Down&Later)];[contradiction Here|].
inversion Down;subst;match type of Later with context[if ?g then _ else _]=>destruct g end;[exact(leaf_site _ _ _ _ _ Later Here)|].
exfalso;exact(YgF _ _ _ _ _ _ Later Here eq_refl).
+rewrite<-(arm_falls _ _ _ _ Run);exact(IH Free _ _ _ _ Tail Here).
Qed.
Example route_free:last_free _ YaVc=true.
Proof. vm_compute;reflexivity. Qed.
 
Example wrapper_inside:match blue_pair with Dec _ _ _ q=>excludes_site pair_mark apart q|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yh ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfi _ _ _ _ C Edge)as Cu.
destruct blue_pair eqn:Shape;try discriminate In.
inversion Edge;subst.
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu In Tail)as Bad;rewrite<-Shape in Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yh ->frame_values s ->pairs_ok YN1 s.
Proof.
intros C V;refine(pairs_lexical[check_name]YN1 s C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En e In.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(arm_site _ YaVc route_free _ _ _ _ L Here)as ->.
assert(b=blue_pair)as ->by(rewrite(Qci.entry_body s _ _ _ _ _ C En);reflexivity).
rewrite(wrapper_once _ _(C:code(set_locals ls(dec_clock s))=Yh)In).
exact(frame_values_preserved s _ eq_refl V).
Qed.
End QdWo.
Module QdWp.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWo QkT Qj8 QaU QacO Qbu Qbe Qah QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile") ||bool_decide(f=strlit "pre_bls_pairing").
Example YksI:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YksI as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YN1)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yh ->
(forall p,reached Yj1 entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yj1 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yj1 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdWp.
Module QdWq.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWo QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdWp QSw QbfS QbfT QvF Q1j QYG Qee QdW8.
Local Opaque evaluate Yh guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yj1 entry ->late_run lower Yj1 entry ->YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyw entry child cr msg ->reached Yj1 entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yj1,entry)))).
{ destruct(evaluate(Yj1,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0f input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgX en child(cr+n2w 103)%w).
{ apply(YtJ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgX x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtJ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YW7 input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTL input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfK z Yj1 entry/\reached Yj1 entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd8(w2n cr)(globals entry) /\YgX entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfK z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfK z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yj1)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqo op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGE op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YtJ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfK z ->late_run lower YfK z ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybv op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb8 z p bs tx msg fence first).
{ exact(YeO z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydu cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKH cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgW p entry);[intros Ow;apply Yhg;exact(eq_sym Ep)|exact(YgW z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdWq.
Module QdWr.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdWo QdWp QdWq QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yi guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybo s c x ->YN c(strlit "start_child")a ->exists v,reached Ybo s message_site v/\lreach message_site v c x/\YA3 call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybo s)as Root;rewrite begin_generic_shape in L;change(reached Ybo s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEX(Dec(strlit "msg")One(Ya9(strlit "ev")112)YaoW)))s)in Root.
destruct(YlZ _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMt y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlZ _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiO.YRn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya9(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YU5(snd YxK))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoy _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybo s(snd YxK)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlZ _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yh)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yh)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEX=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybi key YEX Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qth.child_msg_site,Ybo in L;rewrite Yaow in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YQy en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAg v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Yl8w v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAf en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaot en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yh ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfK(YjB e) ->pairs_ok YfK(YjB e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxc _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap1 e K))in Run;injection Run as<-.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybo g YfK z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfK z) ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybo g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbN _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjB e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjB e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjB e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YL2;rewrite<-(proj2 Mx);exact Dm0. }
unfold Ybz;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF6 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNV;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo g ->late_run lower Ybo g ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydu cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgW g z _ _ _ _ _ sender Pass Sender)(YgW g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdWr.
Module QdWs.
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
Import Qxo QNW Qb5 QPZ QO5 Qm3 Qbf QiK QcXx QdRB.
Import QmH QCV Q0H QSP Qa5.
Import QOZ QuE Q5T QPD Qx7 Qh5 QbU Qbg Qf1 QjI Qcr Qbu QcXu QDt QvA Qi1 Qks Qae Qad Qd0 QDf Q2Q QOn QaC Ql3 Qcf QsL QAB QjF Qkg QkU Qqi Qkh Qav QCF QaN QfZ QcRV QR9 QnT QcV9 QQZ QaA QU7 Qbbl QcLn QcLl QcLm Qnm QgB QcRO QcRG QcVB QcVC QSr QkC.
Import QcXh QbI QZc Qyf QeH QEJ QcMn Qsi QbS Qfb QcRT QcVE QcOg QhC Qas QcXi QdQg QdQf QdQb QdQc QdQZ QdQU QdQe QdQd QyR QcOQ Q9f QcLW Qla Qbp QcVD QcOR QcOU QcOh QcNX QcMe QB9 QdQh QdQi Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI.
Import QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QdQk Qpe QX6 Q3l QjK Qli.
Import QbD QdQj QdQs QdRF QdRG QdC Q3Z Qm1 Q7E QNr QJc QEe Qj0 Qjq Qeq Qbe QvE QyW QyT QEC QVt.
Open Scope N_scope.
Import ListNotations.
Import Q4T QcaP QcaH QbsI Qxo Qe7 Qf9 QID QdWo QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(YaA op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let builder:=BuilderKeyBuffer buf in
Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEc s tx ->Ydw s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,reached QG.entry_call start Ybo g ->(forall r t,evaluate(Ybo,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g) ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YVr cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=YaA op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yi f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yifl input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYs o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yi f0)h Ybo en)by exact(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yi f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb0(Yi f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybv pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaK;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yep s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Yl3t s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl4O input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl3w cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl4P input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYi h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yi0 pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yep pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaK;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdWs.
Module QdWt.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdWo QdWr QdWs QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached YA s(Yi(YaA op))h ->Yl h=Yl s ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Yl3u s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yn0 s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaN _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdWt.
Module QdWu.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTd QdWr QdTS Qbsg Qbsf Qa59 QHO QD7 QdWo QdWp QdWq QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiC en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yht4 en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yl9O en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiC z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1W p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymd g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdWu.
Module QdWv.
Import byte.
Import Qjt QOM QOi QiA QMk QDc QLB QhC QpQ QdN Qbn Qbe QEy QD4 QPB QKp QgK QxR Qb7 Qa6 Qc9 QdT QzQ Qts QN7 Qaq Qbv QmR QOF QGq QPq QNm QMf QcZ QiZ Qgp Qo1 QiW Qkl Qxv Qx9 QQF Qbo QOy QPh QOz QQT QI1 Qty QbD QAZ QPn QDe QRy Qny QRz QRA QRs QRB QaW Qug QNg QOj Qbm QRQ QRd QxN QJj Qmv Qa2 Qmy Qao QaL QaG QqA QvA QCd.
Import QFa QSc Q2m Qqi Qk5 QPc Q2L Qth QcH MessageFields.
Import Qaw Qa4 QeD Qa5 QpL Qgk QaZ QMK Qyf QQG QBp QRw QO1 QNP QB9 QeH Qkd QQg QIo QEJ QQa QR2 QyZ Qvc Qm5 QjX QBm QDh QbJ QT3 Qvy QUb QUw QUc QUd QRT Qom Ql8 QaO QkU QuB Qjq QtM QqV Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Q3T QbH Qix QRg Qdk QfR QJe QQQ QaN Qbp QbU QfI Qbt Qgy QaY QuG Qby Qe3 QNn QGz QhI QNj QnT QuE Qhe Qxo QNW QNr Qkg Qbg Qf1 Qrs QPZ QvE QDt QO5 Qm3 Qks Qbf QiK.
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
Import QuO Qp6 Qtv Qfa Qn9 QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QpG QjB QzC Qwn Qgf QeI QdC QBU Qwf Qlz QrJ QfO Qm4 QrC Qvf Qr6 QuS QrS Qfo QaA Qb5 Qhr Qdz QoG Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qq0 QuV Qu8 QtC Qj3 QkG QkN QhQ QtS Qsy Qra QrY QuZ QrA QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw Qkq Qad Qap QiJ QfQ Qu5 QlT QjT.
Import Qja SiteTracker QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX.
Import QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 QU Qbk Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre QrN QeX QtR QoH Qn4.
Import QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD.
Import QvX QvY Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2.
Import Qde QpK Qcg QAj QzB QBI QzR QBy IRBackCapBuilderShift.
Import QjK Qli QAh Qdo Qh8 Quz QfM Qee Qb6 Qar.
Import Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai.
Import QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV QyT QTF QOn Qk7 QjI Qcc QDf QkC Qb0 QyW Qj0 QAC Qzr.
Import QHO QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2c QdWo QdWu QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yi(YaA(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yep x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeX h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl4T b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybo)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybo g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybo,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywe input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:YaA(quiet_op b)=guestFn_op_staticcall \/YaA(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(YaA(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yar _ _(proj2 active_writer_table)(YdM(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymd g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFY(quiet_op b)y vs Ybo ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Yez input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdWv.
Module QdWw.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdWo QdWr QdWs QaJ QcaE Q2c QdWd QdWv QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached YA s(Yi(YaA(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yi(YaA(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yep x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YifT input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdWw.
Module QdWx.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdWo QdWp QdWq.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qix Qav QfR Qj1 Qbp Qax Qcw QTF QG2 Qkd QyZ QBp QRw QyW QdQj QdWr QdTh QdW8.
 
Local Abbreviation creation_calls:=(Yn8[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcT=Some Y5g/\
excludes_site(Yn8[strlit "start_child"])(fun _=>true)(before_mark message_mark YcT)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark Yl4)(functions guestAst)=true/\
forallb(YaG message_mark Yjn)(functions guestAst)=true/\excludes_site message_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbF g c x ->YN c(strlit "start_child")args ->exists m,reached YbF g YcT m/\lreach YcT m c x.
Proof.
intros L Here.
pose proof(Yxc[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxc[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbF gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgO gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghr=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghr extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YbF g0 ->lower<=clock x ->lreach YbF g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yn8[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcT _ g c x Cut Free(Yxc[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y5g in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkO message_mark start v Y5g lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yl9R en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YU1 in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdWx.
Module QdWy.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdWo QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdWp QU Qak QyW QjK QdTX QaN Qbp Q9P Qrl QaO Qaw QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuR Ykq.
Definition ca_body:=match Ykq with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yn8[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya9(strlit "ev")112)after_msg) /\
Ykq=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykq/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgF _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlZ _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdC en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yxc[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykq s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Yl92 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykq(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlZ _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybe v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFB _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgF _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgF _ _ _ _ _ _ In Here No).
Qed.
End QdWy.
Module QdWz.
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
Import Qak QaY Qbem QkY Qb0 QcOY QFu QxW Qah Qbm QcN7.
Import QFa QOy QPh QOz QQT QI1 Qee Qb6 Qty QT Qag Qc7 Qci QjA Qan QbD Qbg QaF QbG QbS QAZ Qaf QRy Qny QRz QRA QRs QRB QhD QvA QdC Qae Qbf QaW.
Import Qdo QuE Qhe Qyf Qbf2 QKS QeH Qar QY Qgw QU QcLK QIo QcLc QyZ QaJ QZ Qap Qaj QaD QrR Quu QQ QcOZ Qab Qai QAn QJ Qb8 Qac QPn QcRE QcRF QDe Q8i QcXq QcOa QDh Qaa QN QkC QG QNi Qaz Qau Qm1 Qla Qas QcXr.
Import QbeY QbeZ SiteTracker Qjq Qj0 Qax Qao QdG Qsi QyW QdQj QRT QdQl QdQm QSc QdQn QdQo QdQp QdQq QdQr QX6 Q3l QjK Qli Qug QJj QcR QCd QqA QRd.
Open Scope N_scope.
Import ListNotations.
Import QbfS QdQs QdWo QdWp QdWq QdWy QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->QJ.entry_call w(strlit "start_child")YfzQ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhV w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbem.create_args=Some vs)in A.
cbn[Qbem.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yi guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YjB en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9W s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YnG w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDX w s msg Frame Seed Launch)as Start.
destruct(YVj s bs pl rows n bo arr tx log builder msg fence first Start(Yfp w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yi guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxc _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgF _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Ygi s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y69 en0 z).
{ apply Yghx;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Ygi,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Ygi Yi guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiZ z(strlit "csnap"::YfI)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfI ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4b s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl3o input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(Yg6 e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl3p bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl3r bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeX s ev rec(proj1(proj1(Yg6 e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl3q cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXH input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yi guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YnG z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(YeO z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydu cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKH cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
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
assert(LateE:late_run lower(Yi guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdWz.
Module QdX0.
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
Import QuE Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 Qla Qas QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI QdC QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo Qm1 QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QyW QdQk QdQs Qpe QX6 Q3l QjK Qli.
Open Scope N_scope.
Import ListNotations.
Import QbS QyT QdWo QdWx QdWz Qav QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->Yl e=Yl a ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(Yfj d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yfj d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbF)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbN _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXS d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl3H root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl3Q input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3D cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdX a pre en bs tx Eq Spre))].
refine(conj(Yg6 e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfp pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yim a pre en _ _ _ _ _ _ Pass(Yon pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbF en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzQ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdX0.
Module QdX1.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT.
Open Scope N_scope.
Import QdWo QdX0 QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(Yfj d)h ->Yl h=Yl s ->pairs_ok(Yfj d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjQ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yn0 s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdX1.
Module QdX2.
Import Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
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
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import Qde QgC Qey QbO QbV Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU Qar.
Import FrameIterationWork.
Import Qbk.
Import Qba Qnu Qau Qcw QcM Qlw QoU Qh8 Qk9 QdE QkJ QaJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qa1 QbZ Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QbK QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh QJ Qac Qil Qb4 QmL Qct Qaa Qat Qd3 QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qaj Qta QQ Qai Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR.
Import panSem.
Import Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qaj QQ Qh2.
Import QaJ Qde FrameIterationWork QbZ QpK Qcg.
Import QAj QzB QBI QAC QzR.
Open Scope N_scope.
Import QBy Qli.
Import QfP Qe7 Qf9 Qa8 Qf1 QzR QzB QAC QpK SiteTracker QHO QjK Q2c Qzr IRBackCapBuilderShift Qt7.
Import Qa6h QdWB QdWX QdWY QdWo QdTQ QdTR QdWt QdWw QdX1 QdW8.
Local Opaque evaluate Yh guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition opcode_pairs(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof f)h).
Lemma metered_dispatch(x s:S):YkE x ->Yl s=Yl x ->forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002.
Proof.
intros(base&credit& (Pot&ev0&rec&Act&_&Al&_) &Few)Eq ev Ev.
assert(ev0=ev)as ->.
{ unfold YF in Act;rewrite(f_equal(@globals 64 _)Eq:globals s=globals x)in Ev;rewrite Ev in Act;injection Act as Act;exact(eq_sym Act). }
pose proof(Yl8u x ev credit Act Pot)as Low.
split;[apply(YrN x s ev Al);now rewrite(f_equal(@memory 64 _)Eq:memory s=memory x)|].
unfold spendable,Ybj,Yj in*;rewrite(f_equal(@memory 64 _)Eq:memory s=memory x);lia.
Qed.
Lemma paid_pairs_covered op f k:(op=241 \/op=242) ->bodyof f=Yi(YaA op) ->opcode_pairs f k.
Proof.
intros Op B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ Yr1 Yl8v))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(paid_round_pairs op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma quiet_pairs_covered b f:bodyof f=Yi(YaA(quiet_op b)) ->opcode_pairs f(quiet_op b).
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ Yr1 Yl8v))).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets&Meters)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&Fetch&Hit&Eq)Whole.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(quiet_round_pairs b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Whole(metered_dispatch x s(Meters head x Hd Pre On Late)Begin)Fetch Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Lemma creation_pairs_covered(d:bool)f k:bodyof f=Yfj d ->opcode_pairs f k.
Proof.
intros B;unfold opcode_pairs,opcode_place;rewrite B.
refine(YbT _ _ _(Yav _ _ covered_ground_holds Yr1)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq)_.
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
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
Example round_closed:forallb(Yws(List.map fst launch_codes)pair_mark round_apart)(functions guestAst)=true/\excludes_site pair_mark round_apart YU=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem late_pairs:covered_starts(fun _ _ s0 k=>Yjg 3 s0 k ->forall h t,reached QG.entry_call(set_clock k s0)YU h ->evaluate(YU,h)=(None,t) ->pairs_ok YU h).
Proof.
pose proof(covered_list(fun c _ _ s0 r=>Yjg 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->fst(evaluate(YA,s))=None ->pairs_ok(bodyof(fst c))h)_ launch_pairs)as All.
refine(YbT _ _ _(Yav _ _ covered_ground_holds(Yav _ _ stopped_rounds All))).
intros input ctxt s0 r((D&C0&_) &Stopped&Codes)E h t At Done0.
set(start:=set_clock r s0)in*.
destruct(YAC start h C0 At)as(head&x&Hd&Pre&On&Eh).
assert(Ch:code h=Yh)by exact(YjC start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
intros e0 He0.
destruct(YsZ(List.map fst launch_codes)pair_mark round_apart(proj1 round_closed)YU h blue_pair e0 Ch(proj2 round_closed)He0 pair_marked)as(f&c&y&args&b&ls&rt&N&Ac&Here&En&Inside).
refine((_:pairs_ok b(set_locals ls(dec_clock y)))e0 Inside).
assert(Cy:code y=Yh)by exact(YjC h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
assert(Which:exists k,List.In(f,k)launch_codes).
{ unfold named in N;apply List.existsb_exists in N as(g&I&Eg);apply bool_decide_spec in Eg;subst g.
apply List.in_map_iff in I as((g&k) & <- &I);exists k;exact I. }
destruct Which as(k&I).
subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)(or_intror I))as Ck.
destruct(Yl8t f k h y t c args(bodyof f)ls rt Done0 Ck Ch Ac Here En)as(pc&Site&Whole&Stop&Fetch&Hit&Eq).
refine(Codes(f,k)I E head x _ _ _ Whole).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(Yn _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YU s ->evaluate(YU,s)=(None,t) ->forall e,reached YU s blue_pair e ->mapped e ->frame_values e).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(YkhR 3 _ _ late_pairs _).
intros input ctxt s0 k _ B s t At Run e He _.
pose proof(B(raised 3 s)(raised 3 t)(YGx 3 _ _ _ _ At)(YN4 3 _ _ _ _ Run ltac:(discriminate))(raised 3 e)(YGx 3 _ _ _ _ He))as V.
exact V.
Qed.
End QdX2.
Module QdX3.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0 Qdf QbR QQ QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
 
Import QdIy.
Lemma less_true {F}(s:state 64 F)a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Definition count_quote(price:prog 64 ->option N) (l:renv) (e:exp 64)p:option N:=match e with|Cmp asm.Less(Var Local i) (Var Local n)=>if(framed n p&& (snd(flat(range l(Var Local i)))<?half) && (snd(flat(range l(Var Local n)))<?half))then match framed_stride i p,price p with|Some 1,Some b=>let hi:=snd(flat(range l(Var Local n)))in Some(YI(While e p)+(YI(While e p)+b)*hi)|_,_=>None end else None|_=>None end.
Section Count.
Context {F:Type}.
Theorem count_loop i n p b hi(s:state 64 F):framed n p=true ->framed_stride i p=Some 1 ->@Yci F YI p b ->mapped s ->hi<half ->(forall w,FLOOKUP(locals s)i=Some(ValWord w)->w2n w<half)->
(forall w,FLOOKUP(locals s)n=Some(ValWord w) ->w2n w<=hi) ->let e:=Cmp asm.Less(Var Local i) (Var Local n)in
forall r t k,evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=YI(While e p)+(YI(While e p)+b)*hi.
Proof.
intros Fx St Pay M Small Init Hi e r t k E Nt W.
set(rank:=fun st:state 64 F=>hi-YuD w2n st i).
set(inv:=fun(st:state 64 F) (m:N)=>mapped st/\FLOOKUP(locals st)n=FLOOKUP(locals s)n/\(forall w,FLOOKUP(locals st)i=Some(ValWord w)->w2n w<half)/\m=rank st).
eapply N.le_trans with(m:=YI(While e p)+(YI(While e p)+b)*rank s);[|unfold rank;nia].
refine(Ynt YI e p inv b _(rank s)s r t _ E Nt k W);[|split;[exact M|split;[reflexivity|split;[exact Init|reflexivity]]]].
intros st m v res u(Map&Sn&Iw& ->)G Nz Fuel Run OK;split;[intros h H;exact(Pay(dec_clock st)res u h Map Run OK H)|].
destruct(less_true _ _ _ _ G Nz)as(w&upper&Wd&U&Lt).
cbn[eval]in U;rewrite Sn in U;specialize(Hi upper U).
assert(Test:word_cmp asm.Less w upper=true)by exact Lt.
rewrite(YkSC w upper(Iw w Wd)ltac:(lia))in Test;apply N.ltb_lt in Test.
pose proof(Yarx _ _ _ St(dec_clock st)w Wd)as Next;rewrite Run in Next.
assert(Rk:rank st=hi-w2n w)by(unfold rank;rewrite(Ywj w2n st i w Wd);reflexivity);rewrite Rk.
destruct res as[res|];[destruct res;try lia;destruct Next|].
pose proof(w2n_lt upper)as Top.
assert(Up:w2n(w+n2w 1)%w=w2n w+1).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(1 mod dimword 64)with 1;apply N.mod_small;lia. }
exists(hi-w2n(w+n2w 1)%w);rewrite Up;split;[lia|split;[exact(YQ _ _ _ _ Run Map)|split]].
- rewrite<-Sn;exact(Ybi _ _ Fx(dec_clock st)u None Run ltac:(cbn;auto)).
- split;[intros v0 V;unfold Ya in Next;rewrite Next in V;injection V as<-;lia|].
unfold rank;rewrite(Ywj w2n u i _ Next),Up;reflexivity.
Qed.
Theorem count_quote_sound price l e p c:(forall q k,price q=Some k ->@Yci F YI q k) ->count_quote price l e p=Some c ->forall(s:state 64 F)r t k,knows s l ->mapped s ->evaluate(While e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While e p)s=Some k ->k<=c.
Proof.
intros Pay Q s r t k K M E Nt W;unfold count_quote in Q.
destruct e as[ | | | | | | | | | | |f a z| | | |];try discriminate Q;destruct f;try discriminate Q;destruct a as[ |[]i| | | | | | | | | | | | | |];try discriminate Q;destruct z as[ |[]n| | | | | | | | | | | | | |];try discriminate Q.
destruct(andb _ _)eqn:Checks;[|discriminate Q];apply andb_true_iff in Checks as[A B];apply andb_true_iff in A as[Fx I];apply N.ltb_lt in I,B;destruct(framed_stride i p)as[[|[]]|]eqn:St;try discriminate Q;destruct(price p)as[b|]eqn:P;[|discriminate Q];cbv zeta in Q;injection Q as<-.
refine(count_loop i n p b _ s Fx St(Pay p b P)M B _ _ r t k E Nt W);intros w Wd.
- exact(N.le_lt_trans _ _ _(proj2(flat_inside _ _(range_sound s l K(Var Local i)(ValWord w)Wd)))I).
-
pose proof(range_sound s l K(Var Local n) (ValWord w)Wd)as R;exact(proj2(flat_inside _ _ R)).
Qed.
End Count.
 
Definition all_loops(L:list text)m T n(l:renv)e q:option N:=lower(count_quote(fun b=>option_map rc(price(known m T) (YkbS L m T n)n b[]))l e q) (YkbS L m T n e q).
Lemma all_loops_ok F L n m T:texts_ok F L ->@Ydt F(YaW m) ->List.Forall(row_fine F)T ->Ykbf(all_loops L m T n)F.
Proof.
intros Ls Env All l e q c Q s r t k K M E Nt W;unfold all_loops,lower in Q.
pose proof(YkbU F L Ls n m T Env All)as Rd.
assert(Cq:forall c0,count_quote(fun b=>option_map rc(price(known m T) (YkbS L m T n)n b[]))l e q=Some c0 ->k<=c0).
{ intros c0 Q0;refine(count_quote_sound _ l e q c0 _ Q0 s r t k K M E Nt W);intros b j P s0 r0 t0 k0 M0 E0 N0 W0.
destruct(price _ _ _ b _)as[o|]eqn:B;[|discriminate P];injection P as<-.
exact(proj1(price_sound _ _ n F(known_ok F m T Env All)Rd b s0[]o M0(knows_none F s0)B r0 t0 k0 E0 N0 W0)). }
destruct(count_quote _ l e q)as[a|];destruct(YkbS L m T n e q)as[b|]eqn:R;try discriminate Q;injection Q as<-.
- apply N.min_glb;[exact(Cq a eq_refl)|exact(Rd e q b R s r t k M E Nt W)].
- exact(Cq a eq_refl).
- exact(Rd e q b R s r t k M E Nt W).
Qed.
 
Definition all_price(L:list text) (a:state2)n p l:=cost(known(fst a) (snd a)) (all_loops L(fst a) (snd a)n)n p l.
Definition take_cost(L:list text) (a:state2) (x:step):state2:=match x with|Sink n f=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p[]with None=>a|Some o=>match YaW(fst a) (strlit f)with Some old=>if rc o<?old then(fst a|+ (strlit f,rc o),snd a)else a|None=>(fst a|+ (strlit f,rc o),snd a)end end end|Row n f args=>match FLOOKUP Yh(strlit f)with None=>a|Some(ps,(p,_))=>match all_price L a n p(List.combine(List.map fst ps)args)with None=>a|Some o=>if andb(distinct(List.map fst ps)) (Nat.eqb(List.length ps) (List.length args))then(fst a,(strlit f,(args,(rc o,match rr o with Some r=>r|None=>top end)))::snd a)else a end end end.
Section Sound.
Variable F:Type.
Variable L:list text.
Hypothesis Ls:texts_ok F L.
Lemma cost_good a x:good F a ->good F(take_cost L a x).
Proof.
intros[Env All];destruct x as[n f|n f args];cbn[take_cost];destruct(FLOOKUP Yh(strlit f))as[[ps[p sh]]|]eqn:D;try(split;assumption);destruct(all_price _ _ _ _ _)as[o|]eqn:B;try(split;assumption).
- assert(P:@Ydt F(YaW(fst a|+ (strlit f,rc o)))).
{ refine(Ymx(fst a) (strlit f)ps p sh _ Env D _);intros s r t k M E Nt W.
exact(proj1(cost_sound(known(fst a) (snd a))_ n p s[]o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M(knows_none F s)B r t k E Nt W)). }
destruct(YaW(fst a) (strlit f))as[old|];[destruct(_<?_)|];split;assumption.
- destruct(andb _ _)eqn:Ok;[|split;assumption];apply andb_true_iff in Ok as[Di Le];apply Nat.eqb_eq in Le;split;[exact Env|].
constructor;[|exact All];intros ps' body sh' D' s vs M Loc Sh V r t k E Nt W;cbn[fst snd]in D',V;rewrite D in D';injection D' as<- <- <-.
assert(Kn:knows s(List.combine(List.map fst ps)args))by(apply(knows_args F _ _ vs);[exact Di|exact V|rewrite length_map;exact Le|exact Loc]).
pose proof(cost_sound(known(fst a) (snd a))_ n p s _ o(known_ok F(fst a) (snd a)Env All) (all_loops_ok F L n(fst a) (snd a)Ls Env All)M Kn B r t k E Nt W)as[Lk Out].
cbn[fst snd];split;[exact Lk|intros v ->;destruct Out as(b& -> &Ra);exact Ra].
Qed.
End Sound.
End QdX3.
Module QdX4.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbR Qa5K Qa2s Qa21 QdP Qjb QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJy QdMM.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition YlES(n:N) (x:word 64):Prop:=w2n x<=n \/W<=w2n x+n.
Lemma YlET(x:word 64):YlES W x.
Proof. left;apply N.lt_le_incl;exact(w2n_lt x). Qed.
Lemma YlEU n m x y:YlES n x ->YlES m y ->YlES(n+m) (x+y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);unfold YlES;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with W in*.
destruct(N.lt_ge_cases(w2n x+w2n y)W).
- rewrite N.mod_small by lia;lia.
- replace(w2n x+w2n y)with((w2n x+w2n y-W)+1*W)by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma YlEV n m x y:YlES n x ->YlES m y ->YlES(n+m) (x-y)%w.
Proof.
pose proof(w2n_lt x);pose proof(w2n_lt y);pose proof(w2n_lt(x-y)%w);change(dimword 64)with W in*;pose proof(YktX x y);unfold YlES;lia.
Qed.
Lemma YlEW(x:word 64):YlES B(word_lsr x 32).
Proof. left;rewrite shr_hi;pose proof(word_hi x);lia. Qed.
Lemma YlEX(x:word 64):YlES B(word_asr x 32).
Proof. unfold YlES;rewrite YktW;pose proof(word_hi x);destruct(_<=?_);lia. Qed.
Lemma YlEY(x:word 64):YlES B(word_and x(n2w 4294967295)).
Proof.
left;unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,w2n_n2w;change(2^32)with B;change(dimword 64)with W.
pose proof(N.mod_lt(w2n x)B ltac:(discriminate));rewrite N.mod_small by lia;lia.
Qed.
Lemma YlEZ(x:word 64):YlES(32*B)x ->w2n(word_asr x 32)<33 \/W-33<=w2n(word_asr x 32).
Proof.
unfold YlES;rewrite YktW;destruct(N.leb_spec 9223372036854775808(w2n x));intros.
- right;assert(W/B-32<=w2n x/B).
{ change(W/B-32)with((W-32*B)/B);apply N.div_le_mono;lia. }
change(W/B)with B in*;lia.
- left;apply N.Div0.div_lt_upper_bound;lia.
Qed.
End QdX4.
Module QdX5.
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
Import QdX4.
Open Scope N_scope.
Local Abbreviation B:= (4294967296%N).
Local Abbreviation W:= (18446744073709551616%N).
Definition lens:=mlstring->N.
Definition sized {F} (s:state 64 F) (L:lens):Prop:=forall x w,FLOOKUP(locals s)x=Some(ValWord w)->YlES(L x)w.
Definition YlEa(b:binop) (y:exp 64)n m:N:=match b with|Add|Sub=>n+m|And=>match y with Const c=>if w2n c=?4294967295 then B else W|_=>W end|_=>W end.
Definition YlEb(b:shift) (y:exp 64):N:=match b,y with|Lsr,Const c|Asr,Const c=>if w2n c=?32 then B else W|_,_=>W end.
Fixpoint radius(L:lens) (e:exp 64):N:=match e with|Const w=>w2n w|Var Local x=>L x|Op b[x;y]=>YlEa b y(radius L x) (radius L y)
|Op Add[a;b;c]=>radius L a+(radius L b+radius L c)
|Op Add[a;b;c;d;e]=>radius L a+(radius L b+(radius L c+(radius L d+radius L e)))
|panLang.Shift b _ y=>YlEb b y|_=>W end.
Lemma YlEc(w:word 64)n:(w2n w=?n)=true ->w=n2w n.
Proof. rewrite N.eqb_eq;intros<-;symmetry;apply n2w_w2n. Qed.
Lemma YlEd {F}(s:state 64 F)L(S:sized s L):forall e w,eval s e=Some(ValWord w)->YlES(radius L e)w.
Proof.
fix IH 1;intros e w;destruct e as[w0|k key| | | | | | | |b l| | |s0 e1 e2| | | ];cbn[radius];try solve[intros;apply YlET].
- cbn[eval];intros[= <-];left;apply N.le_refl.
- destruct k;[apply S|intros;apply YlET].
- destruct l as[|x[|y[|z zs]]].
1,2:destruct b;intros;apply YlET.
2:{ destruct zs as[|u[|v[|h hs]]];destruct b;try solve[intros;apply YlET].
{ cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+n2w 0)))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlEU _ _ _ _(IH x a X)(YlEU _ _ _ _(IH y b Y)(IH z c Z))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[b]| | ]|]eqn:Y;try discriminate;destruct(eval s z)as[[[c]| | ]|]eqn:Z;try discriminate;destruct(eval s u)as[[[d]| | ]|]eqn:U;try discriminate;destruct(eval s v)as[[[f]| | ]|]eqn:V;try discriminate.
intros E;change(Some(ValWord(a+(b+(c+(d+(f+n2w 0)))))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
exact(YlEU _ _ _ _(IH x a X)(YlEU _ _ _ _(IH y b Y)(YlEU _ _ _ _(IH z c Z)(YlEU _ _ _ _(IH u d U)(IH v f V))))). }
cbn[eval extra.OPT_MMAP];destruct(eval s x)as[[[a]| | ]|]eqn:X;try discriminate;destruct(eval s y)as[[[d]| | ]|]eqn:Y;try discriminate.
destruct b;cbn[YlEa];try solve[intros;apply YlET].
+intros E;change(Some(ValWord(a+(d+n2w 0))%w)=Some(ValWord w))in E.
rewrite(proj1 WORD_ADD_0)in E;injection E as<-;exact(YlEU _ _ _ _(IH x a X)(IH y d Y)).
+intros[= <-];exact(YlEV _ _ _ _(IH x a X)(IH y d Y)).
+destruct y;try solve[intros;apply YlET].
cbn[eval]in Y;injection Y as ->;destruct(w2n d=?4294967295)eqn:D;[|intros;apply YlET].
apply YlEc in D;subst d;intros[= <-];exact(YlEY a).
- destruct s0;destruct e2 as[w0| | | | | | | | | | | | | | | ];cbn[YlEb];try solve[intros;apply YlET].
all:cbn[eval];destruct(eval s e1)as[[[a]| | ]|]eqn:X;try discriminate.
all:try solve[intros;apply YlET];destruct(w2n w0=?32)eqn:D;try solve[intros;apply YlET];apply YlEc in D;subst w0;intros[= <-];first[exact(YlEW a)|exact(YlEX a)].
Qed.
End QdX5.
Module QdX6.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbR Qa5K Qa2s Qa21 QdP Qjb QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJy QdX4 QdX5 QoP Qv8.
Local Abbreviation W64:= (18446744073709551616%N).
Definition update(L:lens)x e:lens:=let n:=radius L e in fun y=>if decide(x=y)then n else L y.
Definition unknown:lens:=fun _=>W64.
Lemma YlEe {F}(s:state 64 F)L x e v:sized s L->eval s e=Some v->sized(set_var x v s)(update L x e).
Proof.
intros S E y w;unfold update;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(x=y))as[->|D];[intros[= ->];exact(YlEd s L S e w E)|apply S].
Qed.
Fixpoint sweep depth(L:lens)(p:prog 64):option lens:=match depth with|O=>Some L|S d=>match p with|Dec x _ e q|Seq(Assign Local x e)q=>sweep d(update L x e)q|_=>None end end.
Definition col:=strlit "col".
Definition YlEf d:=match sweep(Nat.pred(YaWc(Yi d)))unknown(Yi d)with|Some L=>L col|None=>W64 end.
Example cols_ok:(YlEf guestFn_p256_fp_mul<=?32*4294967296)&&(YlEf guestFn_p256_fp_sqr<=?32*4294967296)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlEg {F} c: @Ydt F c ->forall depth p n L R,prefix_price c depth p=Some n ->sweep depth L p=Some R->forall m,
(forall s:state 64 F,mapped s->sized s R->QcT.YbM s(suffix_at depth p)m)->forall s:state 64 F,mapped s->sized s L->QcT.YbM s p(n+m).
Proof.
intros env depth;induction depth as[|depth IH];intros p n L R Q U m tail st M S0.
{ injection Q as<-;injection U as<-;exact(tail st M S0). }
destruct p;cbn[sweep]in U;try discriminate U;cbn[prefix_price]in Q;cbn[suffix_at]in tail.
- destruct(prefix_price c depth p)as[j|]eqn:J;[|discriminate Q];injection Q as<-.
intros r t k E ok W.
eapply N.le_trans;[apply(Yq4 m0 s e p st t r k(j+m));[|exact E|exact ok|exact W]|change((1+operand_steps e)+(j+m)<=(1+operand_steps e+j)+m);lia].
intros v V;exact(fun u o h=>IH p j _ _ J U m tail(set_var m0 v st)M(YlEe st L m0 e v S0 V)o u h).
- destruct(YdL c p1)as[a|]eqn:A,(prefix_price c depth p2)as[b|]eqn:J;try discriminate Q.
change(Some(1+(a+b))=Some n)in Q;injection Q as<-.
intros r t k E good W.
rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[z|]u]eqn:D;rewrite<-?Ya7 in W;destruct(YaL YI p1 st)as[j Y];rewrite Y in W.
+injection E as<- <-;pose proof(Ye8 c env _ _ A st _ _ _ M D good Y);injection W as<-;change(1+j<=1+(a+b)+m);lia.
+destruct(YaL YI p2 u)as[h H];rewrite H in W.
pose proof(Ye8 c env _ _ A st _ _ _ M D ltac:(discriminate)Y)as LJ.
pose proof(YQ _ _ _ _ D M)as Mu.
destruct p1;try discriminate U;match type of U with context[match ?vk with Local=>_|Global=>_ end]=>destruct vk end;try discriminate U.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;destruct(eval st e)eqn:V;try discriminate D.
destruct(is_valid_value _ _ _ _);try discriminate D;injection D as<-.
pose proof(IH p2 b _ _ J U m tail _ Mu(YlEe st L _ _ _ S0 V)_ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b)+m);lia.
Qed.
End QdX6.
Module QdX7.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR QtT QaO QJ QVC QbM Qgt QlK QjJ Qw6 QcB Qqd Qh0 QXa QUZ QnX QW0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT Qa1b Qa1c Qa1d Qa1e Qa26 Qa1f.
Import lemmas.
Import Qa21 Qa1y Qa23 Qa26 Qa27 Qio Qe3 QU.
Import SourceSemantics.
Import QN Qa5G Qa5H Qa5I Qa5J QbR Qa5K Qa2s Qa21 QdP Qjb QwW Qlq.
Open Scope N_scope.
Local Opaque evaluate Yh source_work.
Import QdJy QdX4 QdX5 QoP Qv8.
Local Abbreviation W64:= (18446744073709551616%N).
Import QdX6.
Definition low_carry(w:word 64):Prop:=w2n w<33.
Definition small_carry(w:word 64):Prop:=low_carry w \/2^64-33<=w2n w.
Section Loops.
Context {F:Type}.
Definition carry_rounds:N:=2*33+3.
Theorem corrected p1 p2 p3 rest(s:state 64 F)a b c d w:@Yci F YI(YF8 true)p1 ->@Yci F YI(YF8 false)p2 ->@Yci F YI rest p3 ->mapped s ->Yir s r_key[a;b;c;d] ->Ya s c_key w ->small_carry w ->let L1:=While(YXG true) (YF8 true)in let L2:=While(YXG false) (YF8 false)in let q:=Seq L1(Seq L2 rest)in
forall r t k,evaluate(q,s)=(r,t) ->r<>Some TimeOut ->source_work YI q s=Some k ->k<=2+(YI L1+(YI L1+p1)*carry_rounds)+(YI L2+(YI L2+p2)*carry_rounds)+p3.
Proof.
intros P1 P2 P3 M R C Sm L1 L2 q r t k E Nt W.
assert(First:forall r1 u j,evaluate(L1,s)=(r1,u) ->r1<>Some TimeOut ->source_work YI L1 s=Some j ->j<=YI L1+(YI L1+p1)*carry_rounds/\
(r1=None ->mapped u/\exists a' b' c' d' w',Yir u r_key[a';b';c';d'] /\Ya u c_key w' /\w2n w'<33)).
{ intros r1 u j E1 N1 W1;pose proof(Ykd0 s w C)as G;destruct(N.leb_spec(2^63) (w2n w))as[Neg|Pos].
- destruct Sm as[Lo|Hi];[unfold low_carry in Lo;lia|].
assert(Dw:debt w<=33)by(unfold debt;change radix with(2^64);destruct(w2n w=?0);lia).
assert(H:held true s(1+Y5d true w(limbs_value[a;b;c;d])))by(split;[exact M|do 5 eexists;eauto]).
assert(Rk:1+Y5d true w(limbs_value[a;b;c;d])<=carry_rounds)by(unfold Y5d,carry_rounds,YaQB;destruct(_<? _);lia).
split;[pose proof(Ykcz true p1 _ s r1 u j P1 H E1 N1 W1)as Q;fold L1 in Q;nia|].
intros ->;destruct(Ykd2 true _ s u H E1)as(m&Le& (Mu&a' &b' &c' &d' &w' &R' &C' &Eq) &Gu);split;[exact Mu|exists a',b',c',d',w';split;[exact R'|split;[exact C'|]]].
rewrite(Ykd0 u w' C')in Gu;destruct(N.leb_spec(2^63) (w2n w'))as[N'|N'];[discriminate Gu|].
subst m;unfold Y5d,debt in Le;change radix with(2^64)in Le;unfold YaQB in Le;destruct(N.eqb_spec(w2n w')0)as[->|Nw];[lia|].
exfalso;pose proof(w2n_lt w);destruct(N.eqb_spec(w2n w)0)as[Z0|Z0];[lia|];destruct(_<? _)in Le;destruct(_<? _)in Le;lia.
- assert(E1':=E1);unfold L1 in E1',W1;rewrite evaluate_eqn in E1';cbn[evaluate_body]in E1';rewrite G in E1'.
rewrite Ya7 in W1;cbn[work_layer]in W1;unfold Yam in W1;rewrite G in W1.
injection E1' as<- <-;cbn in W1;injection W1 as<-;split;[eapply N.le_trans;[|apply N.le_add_r];apply N.leb_le;reflexivity|intros _;split;[exact M|exists a,b,c,d,w;split;[exact R|split;[exact C|]]]].
destruct Sm as[Lo|Hi];[exact Lo|exfalso;lia]. }
unfold q in E,W;rewrite Ya7 in W;cbn[work_layer]in W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite<-?Ya7 in W;destruct(YaL YI L1 s)as[j J];rewrite J in W.
destruct(evaluate(L1,s))as[r1 u]eqn:E1.
assert(N1:r1<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(First r1 u j eq_refl N1 J)as[Lj Next];clear First.
destruct r1 as[r1|];[assert(Kj:k=1+j)by(injection W as<-;reflexivity);clear -Lj Kj;lia|].
destruct(Next eq_refl)as(Mu&a' &b' &c' &d' &w' &R' &C' &Lw);clear Next.
destruct(YaL YI(Seq L2 rest)u)as[h H2];pose proof H2 as H3;rewrite Ya7 in H3;cbn[work_layer]in H3;rewrite H3 in W.
assert(Lh:h<=1+(YI L2+(YI L2+p2)*carry_rounds)+p3).
{ rewrite<-N.add_assoc;refine(Qv8.YHh L2 rest(YI L2+(YI L2+p2)*carry_rounds)p3 u Mu _ P3 r t h E Nt H2);intros o v x Eo No Wo.
assert(H:held false u(1+Y5d false w' (limbs_value[a';b';c';d'])))by(split;[exact Mu|do 5 eexists;eauto]).
assert(Rk:1+Y5d false w' (limbs_value[a';b';c';d'])<=carry_rounds)by(unfold Y5d,carry_rounds,YaQC;destruct(_<? _);lia).
pose proof(Ykcz false p2 _ u o v x P2 H Eo No Wo)as Q;fold L2 in Q;nia. }
assert(Kj:k=1+(j+h))by(injection W as<-;reflexivity);clear -Lj Lh Kj;lia.
Qed.
Definition loops_cost p1 p2 p3:=2+(YI(While(YXG true) (YF8 true))+(YI(While(YXG true) (YF8 true))+p1)*carry_rounds)
+(YI(While(YXG false) (YF8 false))+(YI(While(YXG false) (YF8 false))+p2)*carry_rounds)+p3.
Theorem carry_tail_price es rest p1 p2 p3:@Yci F YI(YF8 true)p1 ->@Yci F YI(YF8 false)p2 ->@Yci F YI rest p3 ->forall(s:state 64 F),mapped s->(forall w,FLOOKUP(locals s)col=Some(ValWord w)->YlES(32*4294967296)w)->QcT.YbM s(Ykd3 es rest) (Ykd4 es rest+loops_cost p1 p2 p3).
Proof.
intros P1 P2 P3 s M Cols r t k E Nt W;unfold Ykd3 in E,W;set(q:=Seq(While(YXG true) (YF8 true))_)in E,W.
set(A:=Assign Local c_key _)in E,W;set(D:=Dec r_key Yg7(panLang.RStruct es)q)in E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
rewrite Ya7 in W;cbn[work_layer]in W.
destruct(evaluate(A,s))as[ra u]eqn:EA.
assert(Ka:exists x,source_work YI A s=Some x/\x=YI A)by(destruct(YaL YI A s)as[x X];exists x;split;[exact X|];rewrite Ya7 in X;cbn in X;injection X as<-;reflexivity).
destruct Ka as(x&X& ->);pose proof X as X';rewrite Ya7 in X'.
rewrite evaluate_eqn in EA;unfold A in EA;cbn[evaluate_body eval]in EA.
destruct(FLOOKUP(locals s) (strlit "col"))as[[[w]|?|? ?]|]eqn:Col.
1:change(wordLang.word_sh ast.Asr w(w2n(n2w 32:word 64)))with(Some(word_asr w 32))in EA;cbn in EA.
1:destruct(is_valid_value s Local c_key(ValWord(word_asr w 32)))eqn:Vc.
1:{ injection EA as<- <-;set(u:=set_var c_key(ValWord(word_asr w 32))s)in*.
assert(Mu:mapped u)by exact M.
destruct(YaL YI D u)as[d Hd];assert(Kj:k=1+(YI A+d)).
{ pose proof Hd as Hd';rewrite Ya7 in Hd';rewrite X' in W;assert(Ww:Yji(YI(Seq A D)) (YoM(Some(YI A)) (work_layer YI(source_work YI)D u))=Some k)by exact W;rewrite Hd' in Ww;injection Ww as<-;reflexivity. }
assert(Ld:d<=YI D+loops_cost p1 p2 p3);[|change(Ykd4 es rest)with(1+YI A+YI D);clear -Kj Ld;lia].
clear W Kj;unfold D in E,Hd;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Ya7 in Hd;cbn[work_layer]in Hd.
destruct(eval u(panLang.RStruct es))as[v|]eqn:Ev;[|injection E as<- <-;apply QjJ.paid_eq in Hd;change(YI(Dec r_key Yg7(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
destruct(bool_decide(Yg7=shape_of v))eqn:Sv;[|injection E as<- <-;apply QjJ.paid_eq in Hd;change(YI(Dec r_key Yg7(panLang.RStruct es)q))with(YI D)in Hd;clear -Hd;lia].
apply bool_decide_spec in Sv;destruct(QhI.YHi v(eq_sym Sv))as(a&b&c&d0& ->).
change(set_locals(locals u|+ (r_key,Qe3.quad a b c d0))u)with(set_var r_key(Qe3.quad a b c d0)u)in E,Hd;destruct(evaluate(q,set_var r_key(Qe3.quad a b c d0)u))as[o z]eqn:Eq;injection E as<- _.
destruct(YaL YI q(set_var r_key(Qe3.quad a b c d0)u))as[h Hh].
assert(Kh:d=YI D+h)by(pose proof Hh as Hh';rewrite Ya7 in Hh';rewrite Hh' in Hd;apply QjJ.paid_eq in Hd;exact Hd).
subst d;apply N.add_le_mono_l.
refine(corrected p1 p2 p3 rest _ a b c d0(word_asr w 32)P1 P2 P3 _ _ _(YlEZ w(Cols w Col))o z h Eq Nt Hh).
- exact Mu.
- unfold Yir;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold u;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
all:injection EA as<- <-;injection E as<- <-;rewrite X' in W;change(Yji(YI(Seq A D)) (Some(YI A))=Some k)in W;change(Ykd4 es rest)with(1+YI A+YI D);assert(Kk:k=1+YI A)by(injection W as<-;reflexivity);clear -Kk;lia.
Qed.
End Loops.
Definition carry_quote c d:=match prefix_price c(Nat.pred(YaWc(Yi d))) (Yi d),YdL c(YF8 true),YdL c(YF8 false),YdL c(Ykd7 d)with|Some a,Some p1,Some p2,Some p3=>Some(a+(Ykd4(Ykd6 d) (Ykd7 d)+loops_cost p1 p2 p3))|_,_,_,_=>None end.
Theorem carry_quote_sound F c d n:@Ydt F c ->Ykd5 d=Ykd3(Ykd6 d) (Ykd7 d) ->YlEf d<=32*4294967296->carry_quote c d=Some n ->@Yci F YI(Yi d)n.
Proof.
intros Env Sh Lim;unfold carry_quote;destruct(prefix_price c _ _)as[a|]eqn:A;[|discriminate];destruct(YdL c(YF8 true))as[p1|]eqn:Q1;[|discriminate];destruct(YdL c(YF8 false))as[p2|]eqn:Q2;[|discriminate];destruct(YdL c(Ykd7 d))as[p3|]eqn:Q3;[|discriminate];intros[= <-].
unfold YlEf in Lim;destruct(sweep _ _ _)as[R|]eqn:U;[|apply N.leb_le in Lim;discriminate Lim].
intros s r t k M.
refine(YlEg c Env _ _ _ _ _ A U _ _ s M(fun x w H=>YlET w)r t k).
change(suffix_at(Nat.pred(YaWc(Yi d))) (Yi d))with(Ykd5 d);rewrite Sh.
intros st Ms S.
apply(carry_tail_price _ _ p1 p2 p3(@Ye8 F c Env _ _ Q1) (@Ye8 F c Env _ _ Q2) (@Ye8 F c Env _ _ Q3)st Ms).
intros w H;pose proof(S col w H);unfold YlES in*;lia.
Qed.
End QdX7.
Module QdX8.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbR Qat QN QT QU QQ QbM QcB Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva.
Open Scope N_scope.
Import Qa5K QdJy QrK QdX5 QdX6 QdX7.
Definition YlEh d:=match QdX7.carry_quote(YaW YaqD)d with Some n=>n|None=>0 end.
Definition cmul:=Eval vm_compute in YlEh guestFn_p256_fp_mul.
Definition csqr:=Eval vm_compute in YlEh guestFn_p256_fp_sqr.
Print cmul. Print csqr.
Definition repriced:=fact "p256_fp_mul" cmul::fact "p256_fp_sqr" csqr::Ykdi.
Lemma YlEi F:List.Forall(@YN2 F)repriced.
Proof.
destruct(proj1(andb_true_iff _ _)cols_ok)as[M S];apply N.leb_le in M,S.
constructor.
- refine(named "p256_fp_mul" (Yi guestFn_p256_fp_mul)_ _ _);[vm_compute;reflexivity|].
exact(QdX7.carry_quote_sound F _ _ cmul YkdF Ykd8 M ltac:(vm_compute;reflexivity)).
- constructor;[|exact(Ykdn F)].
refine(named "p256_fp_sqr" (Yi guestFn_p256_fp_sqr)_ _ _);[vm_compute;reflexivity|].
exact(QdX7.carry_quote_sound F _ _ csqr YkdF Ykd9 S ltac:(vm_compute;reflexivity)).
Qed.
Definition YlEj:state2:=List.fold_left(Ykbp trial_text)
[Do(Sink 300 "p256_fp_reduce");Do(Sink 300 "p256_fp_add");Do(Sink 300 "p256_fp_sub");Do(Sink 300 "p256_on_curve");Do(Sink 300 "p256_ec_double");Do(Sink 300 "p256_ec_add_affine");Do(Sink 300 "p256_ec_mul2");Do(Sink 300 "p256_verify")]
(Ykav repriced,sharp_rows).
Lemma YlEk F:good F YlEj.
Proof.
unfold YlEj;apply(Ykbr F _ _ _(trial_text_ok F));split;[exact(Ykax _(YlEi F))|exact(YVO F)].
Qed.
Eval vm_compute in(YaW(fst YlEj) (strlit "p256_verify")).
End QdX8.
Module QdX9.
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
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo QdX3 Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z.
Definition fee_rate:N:=10000000000000.
Definition pair_plan:=QdX3.take_cost trial_text(YH1,YJv) (Row 400 "bls_pairing_exec" [top;(0,920);top]).
Lemma pair_good F:good F pair_plan.
Proof.
unfold pair_plan;apply(QdX3.cost_good F trial_text(trial_text_ok F)).
split;[exact YUM|exact YWm].
Qed.
Definition charge_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "charge_gas")|_=>false end.
Definition charge_tail:prog 64:=match blue_pair with Dec _ _ _(Dec _ _ _(Seq _(DecCall _ _ _ _(Seq _(Dec _ _ _ q)))))=>q|_=>panLang.Skip end.
Lemma cut_ok:normal_tail charge_cut(strlit "")blue_pair=Some charge_tail.
Proof. reflexivity. Qed.
Definition at_k:renv:=[(strlit "k",(0,920))].
Definition tail_table:=least curves(known(fst pair_plan)(snd pair_plan)).
Definition paid_tail:=tier fee_rate tail_table no_loops 100 at_k charge_tail.
Definition paid_front:=body_price YH1 YJv 400(before_mark charge_cut blue_pair) [].
Import QdWB QdW8.
Lemma tail_ok:paid_tail=Some 126.
Proof. vm_cast_no_check(eq_refl(Some 126)). Qed.
Lemma front_ok:match paid_front with Some o=>rc o=?2329|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma front_fine {F}:@QbR.Yci F YI(before_mark charge_cut blue_pair)2329.
Proof.
intros s r t k M;exact(body_from_known YH1 YJv 400(before_mark charge_cut blue_pair) []2329 s YUM YWm front_ok M(knows_none F s)r t k).
Qed.
Import Qn2 QdLv.
Definition pair_debit:prog 64:=match charge_tail with Seq head _=>head|_=>panLang.Skip end.
Definition pair_after:prog 64:=match charge_tail with Seq _ q=>q|_=>panLang.Skip end.
Definition debit_price:=Eval vm_compute in tier fee_rate tail_table no_loops 100[]pair_debit.
Print debit_price.
Lemma debit_ok:tier fee_rate tail_table no_loops 100[]pair_debit=Some 39.
Proof. vm_compute;reflexivity. Qed.
Lemma priced_tail {F}(s:state 64 F):mapped s->has_heap s->(forall t,evaluate(pair_debit,s)=(None,t)->knows s at_k)->Yff fee_rate s charge_tail 126.
Proof.
intros M H K;pose proof(pair_good F)as[Env Rows].
assert(T:holds charge_tail s tail_table).
{ apply least_holds;apply fine_rows;apply known_ok;assumption||first[exact YUM|exact YWm]. }
destruct(classic(exists u,evaluate(pair_debit,s)=(None,u)))as[(u&U)|No].
- specialize(K u U);exact(Yl8n fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat charge_tail at_k 126 s tail_ok(reached_root _ _)M H K).
- change(Yff fee_rate s(Seq pair_debit pair_after) (1+(39+86))).
refine(Qn2.at_seq _ _ _ _ _ _ _ _).
+exact(Yl8n fee_rate tail_table no_loops charge_tail s T(no_loops_hold _ _)100%nat pair_debit[]39 s debit_ok(reached_child _ _ _ _ _ _(reached_root(Seq pair_debit pair_after)s)(seq_left_run _ _ _))M H(knows_none F s)).
+intros u U;exfalso;apply No;eauto.
Qed.
End QdX9.
Module QdXA.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.
Import Qa6k.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb4i a j r in
if v<? d then prefix_division a j q v
else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb4j a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb4i;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb4i in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QdXA.
Module QdXB.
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
Import Qji Qa6k QT QU Qyo Qa1b QbJ QN Qa0h QCr.
Open Scope N_scope.
Import Qa6l Qa0 QaC.
Local Opaque evaluate.
Import QdXA.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\
Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\
w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma shift_wide {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<384 ->eval s Yb4m=Some(ValWord(n2w(Yb4i(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4q _ _ _ A I Small)as Bit.
unfold Yb4m;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb4o,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya3 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcY _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya3 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcY _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4m=Some rv)in V.
rewrite(shift_wide u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb4i(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4i;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4n,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4n evaluate_body eval QCr.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya3 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcY _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QCr.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcY _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4H=Some val)in V.
rewrite(Yb4s y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4L;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QdXB.
Module QdXC.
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
Import Qji Qa6k QT QU Qyo Qa1b QbJ QN Qa0h QCr.
Open Scope N_scope.
Import Qa6l Qa0 QaC Qa6m Qhm QaY.
Local Opaque evaluate.
Import Qa6n QdXA QdXB.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=384.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb4p,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4p evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2N eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4o,dec_clock s))as[res u]eqn:Body.
destruct(Yb4P Yb4o eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb4u,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4p Yb4t,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4p,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YMo(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4p eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4t evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yi guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb4v,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4v Yi guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb4w s)in E.
change Yb4w with(If(Cmp Lower(local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb4u,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb4u,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QdXC.
Module QdXD.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbJ QT3 Qvy QUb QUw QUc QUd Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa2i Qa6T Qa5 Qvy Qa0h Qa1b Qa24 QaG Qa5m Qa6U QCG Qa6d QQJ Qa6e Qa6f Qay QZ Qdr.
Import alignment.
Import QA2 Qpm Qbb QtN Qa6C QbM QCt QdP Qdf Qsw Qa0t Qa5B Qa2j.
Import QaN QJ Qa6g Qa6h Qa6j Qak QN Qa2u.
Import Qa6n Qa6k QoK QU QT QQ Qbk Qaa Qah QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ QtN Qa5U QUR Qx8 Qa6e Qa2j Qa5p Qbk Qa5B QU Qa5o Ql4.
Import QcY Qap QjU Qzz QY Qak MessageFields.
Import Qa6o.
Import panSem.
Import QN QT QU Qak QY Qah QQ Qay QaN Qdr Qgd QaY QJ Qsk Ql4 QcY Qab Qa6g Qa6h QoK Qa6p Qa6q.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6g Qa6h Qa6j Qak QN QU QQ Qa2u.
Open Scope N_scope.
Import Qa6n Qa6k QoK QU QT QQ Qbk Qaa.
Import extra.
Import QdXC Qa6l QdWo QdW8 QjJ Qgt QcD.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 384)].
Example udivmod_declaration:FLOOKUP Yh(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Import Qah QcD.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yh ->Ya s(strlit "b")(n2w 384) ->evaluate(Yi guestFn_udivmod,s)=(r,t) ->Yy t=Yy s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4v,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4v Yi guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf7 no_reads Yhb(Seq Yb4w Yb4u)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yh ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=QdXC.quotient_result 384 n/\Yy mid=Yy s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(guest_divide_fixed_width 384 ltac:(lia)entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Lemma YlEl {F} mark target(u s:state 64 F)e f a q:mark(Seq(If e(Raise f a)panLang.Skip)q)=false ->caller_path mark target u(Seq(If e(Raise f a)panLang.Skip)q)s ->caller_path mark target u q s.
Proof.
intros Off P;inversion P;subst;try congruence.
match goal with Run:evaluate(If _ _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s e)as[[[w]| | ]|];try discriminate Run;destruct(negb _);rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
[destruct(FLOOKUP(eshapes s)f), (eval s a);try discriminate Run;destruct(andb _ _);discriminate Run|injection Run as<-;assumption]end.
Qed.
End QdXD.
Module QdXE.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbJ QT3 Qvy QUb QUw QUc QUd Qtb QJ Qa2v Qa3b Qa2u QcB QjZ Qa3d Qa3W QbR QaE Qat QQ QaN QaC Qa69.
Import extra.
Import Qa6A QaO Qjb QPk Qa6B Qa3a Qa2v Qa3W Qa3b Qa2i Qa2Z Qa24 QhW Qa2d Qa6D QfI QcD Qg5 Qa2V Qa2a Qe3 Qa2Y Qio Qa21 Qa5 Qa2c.
Import lemmas.
Import Qa2i Qa6T Qa5 Qvy Qa0h Qa1b Qa24 QaG Qa5m Qa6U QCG Qa6d QQJ Qa6e Qa6f Qay QZ Qdr.
Import alignment.
Import QA2 Qpm Qbb QtN Qa6C QbM QCt QdP Qdf Qsw Qa0t Qa5B Qa2j.
Import QaN QJ Qa6g Qa6h Qa6j Qak QN Qa2u.
Import Qa6n Qa6k QoK QU QT QQ Qbk Qaa Qah QcD.
Import Classical.
Import Qab.
Import Base Classical.
Import QaE QcS Qat QcL QT QN QQ QbR QmB Qau QcT QbM QyA QJ QoK Qa6h Qa6j Qa6A Qbp QSV Qa6i Qa6C Qa2u QaN QcB QjZ QtN Qa5U QUR Qx8 Qa6e Qa2j Qa5p Qbk Qa5B QU Qa5o Ql4.
Import QcY Qap QjU Qzz QY Qak MessageFields.
Import Qa6o.
Import panSem.
Import QN QT QU Qak QY Qah QQ Qay QaN Qdr Qgd QaY QJ Qsk Ql4 QcY Qab Qa6g Qa6h QoK Qa6p Qa6q.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QdX9 QdWo QdXD QdW8 QjJ Qgt QdXC.
Import ListNotations.
Definition bls_amount:exp 64:=Op asm.Add[Panop Mul[Const(n2w 32600);Var Local(strlit "k")];Const(n2w 37700)].
Lemma successful_bls {F}(s t:state 64 F)ev gas n:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 64=panSem.Word gas ->w2n gas<=30002500 ->Ya s(strlit "k")(n2w n) ->n<=11184810 ->evaluate(pair_debit,s)=(None,t) ->n<=919.
Proof.
intros C V G Cap K Lim Run.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[bls_amount],s)=(None,t))in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
assert(A:eval s bls_amount=Some(ValWord(n2w(32600*n+37700)))).
{ cbn[bls_amount eval extra.OPT_MMAP];unfold Ya in K;rewrite K.
change(Some(ValWord(((n2w 32600:word 64)*n2w n)+(n2w 37700+n2w 0))%w)=Some(ValWord(n2w(32600*n+37700)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite A in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
pose proof Call as Call0.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>pose proof(YWL entry(Yfs(strlit "ev")64)_ v(YdC entry _ ev 64 V)Loaded)as DM;pose proof(YeI entry ev 64 gas V DM G)as Gas;destruct(Y05 entry mid ev gas(n2w(32600*n+37700))ret V eq_refl Gas Call0)as(after&_&Paid)end.
rewrite w2n_n2w,N.mod_small in Paid;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma entry_k {F}(s caller:state 64 F):mapped s->frame_values s->caller_path charge_cut charge_tail caller blue_pair s->globals caller=globals s/\ (forall t,evaluate(pair_debit,caller)=(None,t)->knows caller at_k).
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)Path.
pose proof Path as P;unfold blue_pair in P;cbn[guestFn_pre_bls_pairing Yi body]in P.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YWL s(Yfs(strlit "ev")112)_ v(YdC s _ ev _ Ev)Read).
pose proof(YeI s ev 112 msg Ev DM Msg)as M.
pose proof(Y0R _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5F _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YWL st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybe st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
{ cbn[eval];rewrite(Ybe st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
pose proof(Y0R _ _ _ _ _ _ _ _ _ eq_refl L NPath)as T.
pose proof(YlEl _ _ _ _ _ _ _ _ eq_refl T)as D.
destruct(Yb53 _ _ _ _ _ _ _ _ _ eq_refl D)as(pc&ls&rt&val&mid&En&Run&Next).
destruct(QdXD.pairing_division_effect(set_var(strlit "n")(ValWord n)st)mid n _ _ _ _(proj1 Map)eq_refl En Run)as(-> &Keep).
pose proof(YlEl _ _ _ _ _ _ _ _ eq_refl Next)as B.
lazymatch type of B with caller_path _ _ _(Dec _ _ ?ee _) ?ss=>pose proof(Y0R _ _ _ ss _ _ ee _(n2w(w2n n/384))eq_refl eq_refl B)as Hit end.
assert(Here:forall z:state 64 F,caller_path charge_cut charge_tail caller charge_tail z->caller=z).
{ intros z R;inversion R;subst;try reflexivity;discriminate. }
rewrite(Here _ Hit);split.
- unfold Yy in Keep;injection Keep as Mem Gl;exact Gl.
- intros t Paid.
assert(C:code caller=Yh).
{ exact(proj1(path_mapped blue_pair s charge_tail caller Map(YSF _ _ _ _ _ Path blue_pair s(reached_root _ _)))). }
rewrite(Here _ Hit)in C.
unfold Yy in Keep;injection Keep as Mem Gl.
change(globals mid=globals s)in Gl;change(memory mid=memory s)in Mem;rewrite<-Gl in Ev.
unfold Yj in Gas;rewrite<-Mem in Gas.
assert(Lim:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
pose proof(successful_bls _ t ev gas(w2n n/384)C Ev Gas Cap eq_refl Lim Paid)as Small.
intros x a u A V;unfold at_k in A;cbn[rassoc]in A;destruct(Yey x(strlit "k"))as[->|];[|discriminate A];injection A as<-.
change(Some(ValWord(n2w(w2n n/384):word 64))=Some u)in V;injection V as<-;apply inside_of;cbn[fst snd].
assert(Q:w2n n/384<=11184810)by(change 11184810 with(2^32/384);apply N.Div0.div_le_mono;exact Fit).
rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QdXE.
Module QdXF.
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
Import QG Qjj Qjd Qia Qyt QFO QaE Qat Qpn QN QT QQ QJ Qaj Qd1 QyN Qq4 Qnd QGT QF6 QFh QbW QwD QlE QEj QF7 Qtu QgS Qju QFA Qr5 QFN Qm6 QlY Qbf Qba QaK.
Import QwE QFb QFT QFW FrameIterationWork Qnx QrV QvD QrO QfK QcU QF8 QcB QAb QuD QFX Qct Qna QFc Qa8 Qnn Qis QFv Qam Qi9 QmW Qo4 Qit Qau Qpu.
Import QhT Qek Qel Qke Qoa Qni Qe4 QHj Qim Qqx QJu Qa1 QrW Qjv Qet QcT QcS Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst panSem.evaluate evaluate_decls.
Import QJB Qfg QMe QDi QEl QLj QAG QxQ QJ Qaa.
Local Abbreviation replay:=(Yi guestFn_compute_state_root).
Import QKq QKa QGg QMA QMl QLQ Qe4 QjZ QEl QL0 QMp QkE QMN.
Import QH9 QpX QpJ QtG QjJ FrameIterationWork QbM QcL.
Import QM8.
Import Qn2 QrK Qxh Qgt QOU Qlq QeO.
Import Qde.
Import words.
Import QPj QyP QdTI QnX QdJl Qa6h Qa6q QdWW QdTM.
 
Import QdWX QdWo QdX3 Qwl QwK QdJo QdX8 Ql4 QSV QaN Qa6A Qbp Qa6Z QdXE QdX9 QdW8 QcS QaE.
Lemma path_result_globals {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall r t,evaluate(p,s)=(r,t) ->exists last,evaluate(target,u)=(r,last) /\globals last=globals t.
Proof.
intro Path;induction Path;intros r t E;[exists t;auto|..].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite H0 in E.
assert(B:bool_decide(sh=shape_of v)=true)by(apply bool_decide_spec;exact H1);rewrite B in E.
destruct(evaluate(b,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,H0 in E;exact(IHPath _ _ E).
- destruct H0 as(vs&Args&Look&Clock);apply N.eqb_neq in Clock.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Clock,fix_clock_evaluate,H1 in E.
assert(B:bool_decide(shape_of v=sh) &&bool_decide(shape_of v=rt)=true)by(apply Bool.andb_true_iff;split;apply bool_decide_spec;assumption).
rewrite B in E;destruct(evaluate(q,_))as[res z]eqn:Run;injection E as -> <-;exact(IHPath _ z eq_refl).
Qed.
Lemma blue_paid {F}(s:state 64 F):mapped s->has_heap s->frame_values s->Yff fee_rate s blue_pair 2454.
Proof.
intros M H V r t k E Nt W.
destruct(Yb3Q _ _ _ _ cut_ok s)as[[BE BW]|(u&Path)].
- assert(Floor:floor_ok(before_mark charge_cut blue_pair)=true)by(vm_compute;reflexivity).
refine(YHn fee_rate s _ 2454 Floor M H _ _ _ _(eq_trans BE E)Nt(eq_trans BW W)).
intros o z j R T B;pose proof(front_fine s o z j M R T B);lia.
- destruct(path_result_globals _ _ _ _ _ Path _ _ E)as(last&Run&Gl).
destruct(YaL YI charge_tail u)as(j&J).
destruct(Yao2 _ _ _ _ _ Path _ _ W J)as(z&i&PE&PW&Eq).
pose proof(front_fine s _ _ _ M PE ltac:(discriminate)PW)as Prefix.
pose proof(path_mapped blue_pair s charge_tail u M(YSF _ _ _ _ _ Path blue_pair s(reached_root _ _)))as Mu.
destruct(entry_k s u M V Path)as[Same K].
assert(Hu:has_heap u)by(unfold has_heap;rewrite Same;exact H).
destruct(priced_tail u Mu Hu K r last j Run Nt J)as[Paid G].
split;[unfold owed,Qfg.room in*;rewrite Gl,Same in Paid;lia|].
unfold has_heap in*;rewrite<-Gl;exact G.
Qed.
End QdXF.
Module QdXG.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition blue_pair:=YN1.
Definition pair_mark(p:prog 64):bool:=match p with|Seq(If _(Seq(panLang.Call _ f _)_)_)_=>bool_decide(f=strlit "pre_ecrecover")
|_=>false end.
Example pair_marked:pair_mark blue_pair=true.
Proof. vm_compute;reflexivity. Qed.
Definition pair_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "run_precompile"].
Definition apart f:=negb(in_list pair_users f).
Example apart_closed:forallb(YaG pair_mark apart)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition pairs_ok {F}(root:prog 64)(s:state 64 F):=forall e,reached root s blue_pair e ->frame_values e.
Theorem pairs_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yh ->excludes_site pair_mark(fun f=>named names f||apart f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->pairs_ok b(set_locals ls(dec_clock x))) ->pairs_ok root s.
Proof.
intros C O All e At.
destruct(Yn1 pair_mark(named names)apart apart_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Example wrapper_inside:match blue_pair with Seq a b=>excludes_site pair_mark apart a&&excludes_site pair_mark apart b|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wrapper_once {F}(s e:state 64 F):code s=Yh ->reached blue_pair s blue_pair e ->e=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_&E)|(q&u&Edge&Tail)];[first[exact E|exact(eq_sym E)]|exfalso].
pose proof wrapper_inside as In;pose proof(Yfi _ _ _ _ C Edge)as Cu.
assert(Inside:excludes_site pair_mark apart q=true).
{ revert Edge In;generalize blue_pair;intros p Edge In;destruct p;try discriminate In.
apply andb_true_iff in In as[A B];inversion Edge;subst;assumption. }
pose proof(YaU pair_mark apart apart_closed _ _ _ _ Cu Inside Tail)as Bad.
rewrite pair_marked in Bad;discriminate Bad.
Qed.
Theorem route_pairs {F}(s:state 64 F):code s=Yh ->frame_values s ->pairs_ok YN1 s.
Proof. intros C V e At;rewrite(wrapper_once _ _ C At);exact V. Qed.
End QdXG.
Module QdXH.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdXG QkT Qj8 QaU QacO Qbu Qbe Qah QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition transfer_name f:=(f=strlit "move_ether" \/f=strlit "emit_transfer_log").
Definition transfer_keeps {F}(en:state 64 F)(a:word 64):=forall site f caller args b ls rt o t,transfer_name f ->reached prologue en site caller ->YN site f args ->QJ.entry_call caller f args b ls rt ->evaluate(b,set_locals ls(dec_clock caller))=(o,t) ->Yaf o ->memory t a=memory caller a.
Definition run_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "run_precompile")|_=>false end.
Definition entry_callee f:=arithmetic_reader 3 f||bool_decide(f=strlit "move_ether") ||bool_decide(f=strlit "emit_transfer_log").
Definition below f:=apart f||bool_decide(f=strlit "run_precompile").
Example YksI:forallb(YaG run_site below)(functions guestAst)=true/\
reached_prefix_check run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem prologue_cells {F}(en x:state 64 F)site args(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->YN site(strlit "run_precompile")args ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Here.
assert(Mark:run_site site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct YksI as(Closed&Prefix).
refine(reached_prefix_sound run_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Definition frame_cells(ev msg a:word 64):=a=(ev+n2w 112)%w \/a=(ev+n2w 64)%w \/a=(msg+n2w 96)%w.
Theorem prologue_pairs {F}(en:state 64 F)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->(forall a,frame_cells ev msg a ->transfer_keeps en a) ->pairs_ok prologue en.
Proof.
intros C Ev Msg N G Size Cap Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
pose proof(Yac _ _ _ _ L)as At;pose proof(YP _ _ C _ _ At)as Cx.
assert(b=YN1)as ->by(rewrite(Qci.entry_body x _ _ _ _ _ Cx En);reflexivity).
pose proof(prologue_cells en x c args(frame_cells ev msg)C Keep At Here)as Same.
apply route_pairs;[exact Cx|apply(frame_values_preserved x _ eq_refl)].
exists ev,msg,n,gas;unfold Yj in*;rewrite !Same by(unfold frame_cells;auto).
rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)At));auto 8.
Qed.
Theorem start_pairs(entry:S):code entry=Yh ->
(forall p,reached Yj1 entry prologue p ->Yl p=Yl entry ->pairs_ok prologue p) ->pairs_ok Yj1 entry.
Proof.
intros C All.
refine(pairs_lexical[strlit "frame_prologue"]Yj1 entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qci.entry_body x _ _ _ _ _(YP _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
End QdXH.
Module QdXI.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdXG QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdXH QSw QbfS QbfT QvF Q1j QYG Qee QdW8.
Local Opaque evaluate Yh guestAst.
 
Theorem transfer_cells input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yj1 entry ->late_run lower Yj1 entry ->YF entry child ->YH child ->Yj entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yyw entry child cr msg ->reached Yj1 entry prologue en ->Yl en=Yl entry ->forall a,w2n child<=w2n a ->transfer_keeps en a.
Proof.
intros D start U P At Late Ev Fr Ptr Lo Gap Mode R F a High.
assert(Time:lower<=clock(snd(evaluate(Yj1,entry)))).
{ destruct(evaluate(Yj1,entry))as[r0 t0]eqn:E0;exact(Late _ _ E0). }
pose proof(Y0f input ctxt s0 k lower entry en cr child msg D U P At Time Ev Fr Ptr Lo Mode R F)as Move.
pose proof(Yn _ _ _ _ _ _ At R)as Pro.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Ev1:YF en child)by(change(YF(Yl en)child);now rewrite F).
assert(Room:w2n child+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(Tag:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fresh:YgX en child(cr+n2w 103)%w).
{ apply(YtJ entry en _ _ Fr(proj2(proj2 Mode)));intros cell _;exact(f_equal(fun st=>memory st cell)F). }
pose proof(late_reached _ _ _ _ _ Late R)as Late1.
assert(Emit:forall site x args,reached prologue en site x ->YN site(strlit "emit_transfer_log")args ->YgX x child(cr+n2w 103)%w).
{ intros site x args Ax Call;apply(YtJ en x _ _ Fr Fresh);intros w Later;rewrite Tag in Later.
refine(YW7 input ctxt s0 k en x site w lower D Pro _ _ Ax(ex_intro _ args Call)).
- destruct(evaluate(prologue,en))as[r0 t0]eqn:E0;exact(Late1 _ _ E0).
- intros p u args0 b ls rt r z Au Cu Eu Ru Fu _;exact(Move w ltac:(lia)p u args0 b ls rt Au Cu Eu r z Ru Fu). }
intros site f caller args b ls rt o t Name Ac Call Enter Run Flow;destruct Name as[->| ->].
- exact(Move a ltac:(lia)site caller args b ls rt Ac Call Enter o t Run Flow).
- exact(YfTL input ctxt s0 k en site caller args b ls rt child(cr+n2w 103)%w a D C0 Pro Ev1 Fr ltac:(lia)High
Emit Ac Call Enter o t Run Flow).
Qed.
 
Definition open_more(z p:S)m child:=exists entry cr,reached YfK z Yj1 entry/\reached Yj1 entry prologue p/\Yl p=Yl entry/\
scratchStart<=w2n cr/\w2n cr+104<=w2n child/\w2n child+280<=w2n m/\Yd8(w2n cr)(globals entry) /\YgX entry child(cr+n2w 103)%w/\
Yj p child 64=Yj z m 40.
Theorem open_pairs(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached YfK z prologue p ->open_facts z p m child ->open_more z p m child ->pairs_ok prologue p) ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(pairs_lexical[strlit "frame_start"]YfK z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Em)Fr
ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&Lo&Gap&Cut&Link&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
pose proof(Yac _ _ _ _ L)as Rx.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yj1)by(rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply start_pairs;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
 
assert(Gas:Yj x child 64=Yj z m 40).
{ pose proof Ar as(hp0&fp&sp& (_&Fp&Sp) &Ord);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&_&Low0&_).
assert(Evo:FLOOKUP(globals op)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Ev).
assert(Fpo:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Spo:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Ge;exact Ptr).
assert(Cont:Yqo op)by(exists rec;rewrite Ge;exact Cur).
pose proof(YGE op opened ev m fp m _ _ Mop Evo Msg Fpo Spo Low0(or_intror(N.le_refl _))Room(Ybp op m 120)Open)as Length.
destruct(Yawj op opened ev kd m fp m _ _ _ _ Mop Evo Cont Tag Msg Fpo Spo Low0(N.le_refl _)Room(Ybp op m 120)Length(Ybp op m 40)(Ybp op m 48)Open)as(c1&_&Same&_&_&_&G64&_).
injection Same as<-.
assert(W:w2n(child+n2w 64)%w=w2n child+64).
{ pose proof(proj1(proj2 Fc))as Top;change(w2n child+280<=2965299200)in Top.
apply Yq;change(dimword 64)with 18446744073709551616;lia. }
unfold Yj at 1;rewrite Keep.
- change(Yj opened child 64=Yj z m 40);rewrite G64,<-(Ybp op m 40);unfold Yj;now rewrite Me.
- intros(i&I&Bad);apply(f_equal w2n)in Bad;rewrite W in Bad;rewrite Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
refine(All p child(Yn _ _ _ _ _ _ Ry Rp)_ _).
- pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YF;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yo;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
- exists(set_locals ls(dec_clock x)),cr;split;[exact Ry|split;[exact Rp|split;[exact Ep|]]].
split;[exact Lo|split;[exact Gap|split;[exact Cut|split;[exact Order|split;[|]]]]].
+apply(YtJ x _ _ _ Fc Fresh);intros cell _;reflexivity.
+unfold Yj at 1;rewrite(f_equal memory Ep:memory p=memory x);exact Gas.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem open_site_pairs ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfK z ->late_run lower YfK z ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient Size Gas Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G) (entry&cr&Re&Rp&Ep&Lo&Gap&Cut&Order&Fresh&G64).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybv op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yel z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yy;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Yb8 z p bs tx msg fence first).
{ exact(YeO z op p _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydu cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YKH cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(prologue_pairs p child m size gas(proj1 Mp)Act Link(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap _).
assert(Eg:globals p=globals entry)by exact(f_equal globals Ep).
assert(Eme:memory p=memory entry)by exact(f_equal memory Ep).
pose proof(Yn _ _ _ _ _ _ Site Re)as Top0.
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
split;[exact(Yel p entry _ _ _ _ _ _ _ _ _ _ _ _(eq_sym(f_equal(@Yy _)Ep))(eq_sym(f_equal memaddrs Ep))(eq_sym(f_equal be Ep))Te)|].
split;[rewrite<-Eg,J,Ge;exact Journal|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 16 ltac:(lia))From)|].
split;[unfold Yj;rewrite<-Eme;exact(eq_trans(Cells 32 ltac:(lia))To)|].
assert(Back:forall key,Ycv bs tx msg fence first z key ->Ycv bs tx msg fence first entry key).
{ intros key K0;apply(YgW p entry);[intros Ow;apply Yhg;exact(eq_sym Ep)|exact(YgW z p _ _ _ _ _ key Pass K0)]. }
exact(conj(Back _ Sender)(Back _ Recipient)). }
pose proof(transfer_cells input ctxt s0 k lower entry p cr child m D U P Top0(late_reached _ _ _ _ _ Late Re)ltac:(unfold YF;rewrite<-Eg;exact Act)Fc ltac:(unfold Yj;rewrite<-Eme;exact Link)Lo Gap Mode Rp Ep)as Keep.
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
intros a[->|[->| ->]];apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia.
Qed.
End Pins.
End QdXI.
Module QdXJ.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdXG QdXH QdXI QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition call_keys:list mlstring:=[strlit "gas";strlit "in_size"].
Local Abbreviation child_body:=(Yi guestFn_start_child).
Local Abbreviation message_site:=Qth.child_msg_site.
Theorem generic_slots(s x:S)c a ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->lreach Ybo s c x ->YN c(strlit "start_child")a ->exists v,reached Ybo s message_site v/\lreach message_site v c x/\YA3 call_keys s v/\globals v=globals s/\
(forall q,(forall off,List.In off[144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1&S2&N1&N2).
pose proof(reached_root Ybo s)as Root;rewrite begin_generic_shape in L;change(reached Ybo s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEX(Dec(strlit "msg")One(Ya9(strlit "ev")112)YaoW)))s)in Root.
destruct(YlZ _ _ _ _ _ _ _ L)as[(-> &_)|(e&Read&_&L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(y0:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YeD _ _ _ _ _ L1)as[(-> &_)|[Bad|(y&Clear&L2)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N2)|].
assert(Local:Ya y0(strlit "empty")empty)by(unfold y0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMt y0 y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(YlZ _ _ _ _ _ _ _ L2)as[(-> &_)|(vm&V&_&L3)];[contradiction Here|].
destruct(QiO.YRn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya9(strlit "ev")112)_ y(ValWord msg)V eq_refl))as Du.
change(lreach(Seq YU5(snd YxK))u c x)in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[Bad|(mid&Guard&L4)]];[contradiction Here|exfalso;exact(YgF _ _ _ _ _ _ Bad Here N1)|].
destruct(Yaoy _ _ Guard)as(-> &_).
pose proof(reached_child _ _ _ _ _ _ Du(seq_right_run _ _ _ _ Guard))as Dr.
change(reached Ybo s(snd YxK)u)in Dr;rewrite S1 in L4,Dr.
destruct(YlZ _ _ _ _ _ _ _ L4)as[(-> &_)|(cd&Vc&Sc&L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr(dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in*.
assert(C0:code w0=Yh)by exact(YP _ _ Code _ _ Dt).
destruct(lexical_marker w0 x(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c a(strlit "start_child")C0 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L5 Here)as(v1&w1&_&E1&L6&R6).
assert(C1:code w1=Yh)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c a(strlit "start_child")C1 ltac:(vm_compute;reflexivity)ltac:(intro Bad;discriminate Bad)L6 Here)as(v2&w2&_&E2&L7&R7).
exists w2;split;[exact(Yn _ _ _ _ _ _ Dt(Yn _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key YEX=true/\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[]]];repeat split;discriminate||reflexivity. }
destruct Other as(Fk&K1&K2&K3&K4&K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(Ybi key YEX Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Theorem message_sizes(v x:S)c a ev sp fp:mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->YH ev ->lreach message_site v c x ->YN c(strlit "start_child")a ->forall g0 n0,Ya v(strlit "gas")g0 ->Ya v(strlit "in_size")n0 ->exists m,Ya x(strlit "cm")m/\Yj x m 40=panSem.Word g0/\Yj x m 96=panSem.Word n0.
Proof.
intros M E Sp Fp Ord Side Fr L Here g0 n0 G0 N0.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(Yac _ _ _ _ L)as Visit.
unfold Qth.child_msg_site,Ybo in L;rewrite Yaow in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
set(en:=set_locals ls(dec_clock v))in*.
destruct(YQy en t fp sp val(proj1 M)Sp Fp Ord Body)as(m& -> &Low&High&Globals).
unfold launch_tail in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
{ contradiction Here. }
2:{ exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(-> & ->).
exists m;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
pose proof(YhAg v vs ls rt g0 G0 Args Fn)as G1.
pose proof(Yl8w v vs ls rt n0 N0 Args Fn)as N1.
pose proof(proj1(proj2 Typed))as Value;unfold Ya in G1,Value;fold en in G1;rewrite G1 in Value;injection Value as<-.
destruct(YhAf en t fp sp g0 bank(ValWord m)(proj1 M)Sp Fp Ord Typed Body)as(m1& [= <-] &C40&_).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yaot en t fp sp g0 bank n0 tr(ValWord m)(proj1 M)Sp Fp Ord Typed N1 Tr Body)as(m2& [= <-] &C96&_).
exact(conj C40 C96).
Qed.
Lemma start_one_pairs(e:S):code e=Yh ->Ya e(strlit "kind")(n2w 1) ->
(reached child_body e YfK(YjB e) ->pairs_ok YfK(YjB e)) ->pairs_ok child_body e.
Proof.
intros C K All.
refine(pairs_lexical[strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(Yxc _ _ _ _ Here _);unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap1 e K))in Run;injection Run as<-.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(Yn _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->
(forall z m,reached Ybo g YfK z ->generic_open g z m ev rec ->Yj z m 40=panSem.Word gas ->Yj z m 96=panSem.Word size ->pairs_ok YfK z) ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Gas Size All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(pairs_lexical[strlit "start_child"]Ybo g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
 
destruct(generic_slots g x c args ev empty(proj1 M)Ev Empty L Here)as(v2&Rv2&Lv2&Slots2&Gv2&_).
destruct(message_sizes v2 x c args ev sp fp(path_mapped _ _ _ _ M Rv2)ltac:(rewrite Gv2;exact Ev)ltac:(rewrite Gv2;exact Sp)ltac:(rewrite Gv2;exact Fp)ltac:(exact(proj1(proj2(proj2(proj2 Ord)))))Side Fr Lv2 Here gas size
ltac:(unfold Ya;rewrite Slots2 by(left;reflexivity);exact Gas)ltac:(unfold Ya;rewrite Slots2 by(right;left;reflexivity);exact Size))as(m' &Cm' &C40&C96).
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
unfold Ya in Cm',Cm;rewrite Cm in Cm';injection Cm' as<-.
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rv(YbN _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one_pairs;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(Yn _ _ _ _ _ _ Re Rz)_ C40 C96).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(YjB e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(YjB e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(YjB e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YL2;rewrite<-(proj2 Mx);exact Dm0. }
unfold Ybz;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdF6 g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgNV;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Section Pins.
Context(cacheTag:YgB).
Theorem generic_paid_pairs ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybo g ->late_run lower Ybo g ->Yba start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydu cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient Gas Size Fit Cap.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep)C40 C96.
assert(Dz:memaddrs z=memaddrs g)by exact(YbD _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_pairs cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U P(Yn _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgW g z _ _ _ _ _ sender Pass Sender)(YgW g z _ _ _ _ _ recipient Pass Recipient)C96 C40 Fit Cap).
Qed.
End Pins.
End QdXJ.
Module QdXK.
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
Import Qxo QNW Qb5 QPZ QO5 Qm3 Qbf QiK QcXx QdRB.
Import QmH QCV Q0H QSP Qa5.
Import QOZ QuE Q5T QPD Qx7 Qh5 QbU Qbg Qf1 QjI Qcr Qbu QcXu QDt QvA Qi1 Qks Qae Qad Qd0 QDf Q2Q QOn QaC Ql3 Qcf QsL QAB QjF Qkg QkU Qqi Qkh Qav QCF QaN QfZ QcRV QR9 QnT QcV9 QQZ QaA QU7 Qbbl QcLn QcLl QcLm Qnm QgB QcRO QcRG QcVB QcVC QSr QkC.
Import QcXh QbI QZc Qyf QeH QEJ QcMn Qsi QbS Qfb QcRT QcVE QcOg QhC Qas QcXi QdQg QdQf QdQb QdQc QdQZ QdQU QdQe QdQd QyR QcOQ Q9f QcLW Qla Qbp QcVD QcOR QcOU QcOh QcNX QcMe QB9 QdQh QdQi Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI.
Import QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QdQk Qpe QX6 Q3l QjK Qli.
Import QbD QdQj QdQs QdRF QdRG QdC Q3Z Qm1 Q7E QNr QJc QEe Qj0 Qjq Qeq Qbe QvE QyW QyT QEC QVt.
Open Scope N_scope.
Import ListNotations.
Import Q4T QcaP QcaH QbsI Qxo Qe7 Qf9 QID QdXG QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem paid_pairs input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yi(YaA op))h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YA,s)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->let builder:=BuilderKeyBuffer buf in
Yf4 s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcB bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YEc s tx ->Ydw s ev ->spendable s ev<=30000002 ->
(forall g sp sender recipient size gas,reached QG.entry_call start Ybo g ->(forall r t,evaluate(Ybo,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybv g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g) ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Al Cap Leaf.
pose proof(proj1 Inv)as Ex.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
pose proof(YVr cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=YaA op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
refine(pairs_lexical[strlit "generic_call"](Yi f0)h(proj1 Mh)_ _).
{ destruct Kind as[->| ->];vm_compute;reflexivity. }
intros f c caller args b ls rt Nm L Here Enter.
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
destruct(paid_inputs op start s h ev rec c caller args b ls rt Op(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D))(Yn _ _ _ _ _ _ Site Hit)Eq Fr Gap Ex Buf Arena Al Cap(Yifl input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ)
(fun o node a0 Here0=>YiYs o input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")a0
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here0)L Here Enter)as(size&gas&Gas&Size&Fit&Few).
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yi f0)h Ybo en)by exact(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)Here Enter).
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached YA s(Yi f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb0(Yi f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybv pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq1:Yy h1=Yy s)as MG1.
assert(Ah:Y8 h1)by(unfold Y8,YaK;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yep s h1 ev rec MG1 Ex)Before After(Yem s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Yl3t s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yl4O input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(Yl3w cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YBb _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yl4P input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yy en=Yy pre)as Same.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YYi h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbD _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yi0 pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yep pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(Leaf en top sender recipient size gas(Yn _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)Gas Size Fit Few).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y8,YaK;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yyv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End QdXK.
Module QdXL.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdXG QdXJ QdXK QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round_pairs op input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->(op=241 \/op=242) ->reached YA s(Yi(YaA op))h ->Yl h=Yl s ->pairs_ok(Yi(YaA op))h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Done Meter Op Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(paid_pairs(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 s((ev,rec)::tail))D Site Hit U Prior Run Low Op Eq Work KeyGap Before After(path_mapped _ _ _ _ M Site)Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn(Yl3u s _ _ _ _ _ _ _ _ _ _ _ _ Indexed)Al Cap _).
2:{ intros g sp sender recipient size gas Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4.
exact(generic_paid_pairs(item,(0,address))ws kb(Yn0 s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient size gas
D U Prior Rg Tg Work Before After Ge Gc Gm Ga(proj1(proj1(YaN _ _ _ Nest)))Gs Gt Gp Gi Gj Gf Gto K1 K2 Y1 Y2 Y3 Y4). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdXL.
Module QdXM.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTd QdXJ QdTS Qbsg Qbsf Qa59 QHO QD7 QdXG QdXH QdXI QdW8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem quiet_prologue_pairs(en:S)ev msg n gas:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiC en msg ->Yj en msg 96=panSem.Word n ->Yj en ev 64=panSem.Word gas ->w2n n<=2^32 ->w2n gas<=30002500 ->pairs_ok prologue en.
Proof.
intros C Ev D Cell Dm Quiet N G Fit Cap.
refine(prologue_pairs en ev msg n gas C Ev Cell N G Fit Cap _).
intros a _ site f caller args b ls rt o t Name At Here _ _ _;exfalso;destruct Name as[->| ->].
- exact(Yht4 en caller site args ev msg C Ev D Cell Dm Quiet At Here).
- exact(Yl9O en caller site args ev msg C Ev D Cell Dm Quiet At Here).
Qed.
Theorem open_quiet_pairs(z:S)m kd ev rec size gas:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiZ z(strlit "csnap"::YfI) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y8 z ->Ybh z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiC z m ->Yj z m 96=panSem.Word size ->Yj z m 40=panSem.Word gas ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok YfK z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q)Size Gas Fit Cap.
refine(open_pairs z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_) (entry&cr&_&_&_&_&_&_&_&_&G64).
assert(D:memaddrs p=memaddrs z)by exact(YbD _ _ _ _ R).
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yq by lia;lia. }
refine(quiet_prologue_pairs p child m size gas(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_(eq_trans(Cells 96 ltac:(lia))Size)(eq_trans G64 Gas)Fit Cap).
{ exact(Yg1W p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split;[exact(eq_trans(Cells 136 ltac:(lia))Flag)|].
destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yq by lia;lia.
Qed.
Theorem generic_quiet_pairs(g:S)ev rec sp size gas:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->Ybh g ->Y8 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymd g ->Ya g(strlit "gas")gas ->Ya g(strlit "in_size")size ->w2n size<=2^32 ->w2n gas<=30002500 ->pairs_ok Ybo g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q Gas Size Fit Cap.
refine(generic_pairs g ev rec sp size gas M Ev Cur Em Ar Fr Sp Side Gas Size _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_)C40 C96.
exact(open_quiet_pairs z m(n2w 1)ev rec size gas Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)C96 C40 Fit Cap).
Qed.
End QdXM.
Module QdXN.
Import byte.
Import Qjt QOM QOi QiA QMk QDc QLB QhC QpQ QdN Qbn Qbe QEy QD4 QPB QKp QgK QxR Qb7 Qa6 Qc9 QdT QzQ Qts QN7 Qaq Qbv QmR QOF QGq QPq QNm QMf QcZ QiZ Qgp Qo1 QiW Qkl Qxv Qx9 QQF Qbo QOy QPh QOz QQT QI1 Qty QbD QAZ QPn QDe QRy Qny QRz QRA QRs QRB QaW Qug QNg QOj Qbm QRQ QRd QxN QJj Qmv Qa2 Qmy Qao QaL QaG QqA QvA QCd.
Import QFa QSc Q2m Qqi Qk5 QPc Q2L Qth QcH MessageFields.
Import Qaw Qa4 QeD Qa5 QpL Qgk QaZ QMK Qyf QQG QBp QRw QO1 QNP QB9 QeH Qkd QQg QIo QEJ QQa QR2 QyZ Qvc Qm5 QjX QBm QDh QbJ QT3 Qvy QUb QUw QUc QUd QRT Qom Ql8 QaO QkU QuB Qjq QtM QqV Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Q3T QbH Qix QRg Qdk QfR QJe QQQ QaN Qbp QbU QfI Qbt Qgy QaY QuG Qby Qe3 QNn QGz QhI QNj QnT QuE Qhe Qxo QNW QNr Qkg Qbg Qf1 Qrs QPZ QvE QDt QO5 Qm3 Qks Qbf QiK.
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
Import QuO Qp6 Qtv Qfa Qn9 QjN QqQ QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QpG QjB QzC Qwn Qgf QeI QdC QBU Qwf Qlz QrJ QfO Qm4 QrC Qvf Qr6 QuS QrS Qfo QaA Qb5 Qhr Qdz QoG Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qq0 QuV Qu8 QtC Qj3 QkG QkN QhQ QtS Qsy Qra QrY QuZ QrA QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT Qsd Qvw Qkq Qad Qap QiJ QfQ Qu5 QlT QjT.
Import Qja SiteTracker QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX.
Import QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP Qs8 QU Qbk Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre QrN QeX QtR QoH Qn4.
Import QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD.
Import QvX QvY Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2.
Import Qde QpK Qcg QAj QzB QBI QzR QBy IRBackCapBuilderShift.
Import QjK Qli QAh Qdo Qh8 Quz QfM Qee Qb6 Qar.
Import Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai.
Import QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV QyT QTF QOn Qk7 QjI Qcc QDf QkC Qb0 QyW Qj0 QAC Qzr.
Import QHO QD7.
Open Scope N_scope.
Import ListNotations.
Import Q2c QdXG QdXM QdWd QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation quiet_body b:=(Yi(YaA(quiet_op b))).
 
Theorem quiet_round_inputs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(quiet_body b)h ->Yl h=Yl s ->
(forall c y args p ls rt,lreach(quiet_body b)h c y ->YN c(strlit "generic_call")args ->QJ.entry_call y(strlit "generic_call")args p ls rt ->bounded_inputs(set_locals ls(dec_clock y))) ->pairs_ok(quiet_body b)h.
Proof.
intros D start U Prior(_&Bank&_)Site Begin Late Hit Eq Inputs.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eh:Yl h=Yl x)by(rewrite Eq;exact Begin).
assert(Dh:Yy h=Yy x)by exact(f_equal(@Yy _)Eh).
pose proof(Yep x h ev rec Dh Exec)as Ex.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YeX h ev rec Ex)as(sp&Sp&_&Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(Yl4T b)as(_&_&_&Ok&Kc).
refine(pairs_lexical[strlit "generic_call"](quiet_body b)h(proj1 Mh)_ _).
{ destruct b;vm_compute;reflexivity. }
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(Inputs c y args p ls rt L Here En)as(size0&gas0&Gas0&Size0&Fit0&Few0).
destruct(quiet_site b h y c args L Here)as(Ea&pre&Run&Same).
pose proof(Yac _ _ _ _ L)as Ry.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=Ybo)as ->.
{ rewrite(Qci.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower Ybo g)by exact(late_reached _ _ _ _ _ Late(Yn _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(Ybo,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(Ywe input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:YaA(quiet_op b)=guestFn_op_staticcall \/YaA(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(YaA(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)as(fp&sp1&Eg&_&Sg&_&Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite<-(f_equal snd Same:globals pre=globals g),(Yar _ _(proj2 active_writer_table)(YdM(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:Ymd g).
{ pose proof En as(vs&Args&Look&_);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(YdFY(quiet_op b)y vs Ybo ls rt ltac:(destruct b;auto)Args Look)as(tr&addr&a0&c0&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_pairs g ev rec sp1 size0 gas0(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q Gas0 Size0 Fit0 Few0).
exact(Yez input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
End QdXN.
Module QdXO.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT Qf1 Quz Qb5 QiK QbD QdC QEC QID QD7.
Open Scope N_scope.
Import Qe7 Qf9 QZy QdXG QdXJ QdXK QaJ QcaE Q2c QdWd QdXN QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_round_pairs b input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->fst(evaluate(YA,s))=None ->
(forall ev,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ydw s ev/\spendable s ev<=30000002) ->eval s Yaq=Some(ValWord(n2w(quiet_op b))) ->reached YA s(Yi(YaA(quiet_op b)))h ->Yl h=Yl s ->pairs_ok(Yi(YaA(quiet_op b)))h.
Proof.
intros D start U Prior Open;pose proof Open as(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store);intros Target Site Begin Late Done Meter Fetch Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
destruct(evaluate(YA,s))as[ow u]eqn:Run;cbn[fst]in Done;subst ow.
destruct(Meter ev(eq_trans(f_equal(fun m=>FLOOKUP m(strlit "ev"))Eg)Ev))as(Al&Cap).
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
destruct(Child)as(floor0&Access).
destruct(YB6 s floor0 ev aa ak msg Access Wl)as(W1&W2).
refine(quiet_round_inputs b input ctxt s0 k lower x s h bs pl rows n bo arr tx log buf msg fence first floor D U Prior Open Site Begin Late Hit Eq _).
intros c y args p ls rt L Here En.
assert(Kind:quiet_op b=244 \/quiet_op b=250)by(destruct b;[left|right];reflexivity).
pose proof(Yep x s ev rec(f_equal(@Yy _)Begin)Exec)as Ex.
exact(quiet_inputs(quiet_op b)start s h ev rec c y args p ls rt Kind M(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Site)Eq Fr Gap Ex Buf Arena Al Cap(YifT input ctxt s0 k lower s u(quiet_op b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D U Prior Site Run Low Kind Fetch Fr Gap Ex Buf Arena Runtime Layout Wl W1 W2 h Hit Eq)L Here En).
Qed.
End QdXO.
Module QdXP.
Import byte.
Import Qjt QOM QOi QiA Qah Qo6 QMk QDc QuO QvI QLB QhC QaV QpQ QdN Qax Qbn Qbe QEy Qey QD4 QPB QKp QgK Qav QaT Qa7 QxR Qb7 Qbi QaU Qa6 Qc9 QdT QdG QzQ Qts QN7 QaR Qaq Qaz Qbv Qm1 Qla Qas QmR QOF QGq QPq QNm QMf Qcx QcZ QiZ Qgp Qo1 QiW Qkl Qxv QjW Qx9 QQF Qbo QuE Qdo QOy QPh QOz QQT QI1 Qty Qar Qc7 QjA QbD QaD QbG QAZ Qb8 QPn QDe QRy Qny QRz QRA QRs QRB QhD QaW Qug QNg QOj Qbm QRQ QRd Qag Qci QcR QxN QJj.
Import Qaf Qmv Qa2 Qmy Qao QaL QaG SiteTracker QqA QvA QCd QFa.
Import Qau QyW QSc QjK Qli Q2m Qqi Qk5 QPc Q2L.
Import Qth QaN QcH MessageFields Qaw Qbl Qa4 QeD Qa5 Qat QaE QpL Qgk.
Import Qak QaZ.
Import asm.
Import Classical.
Import HostMemory.
Import QMK Qhe Qyf QQG QBp QRw QO1 QNP QB9 Qee Qb6 QeH QY Qkd QQg QIo QEJ QQa QR2 QyZ Qb0 Qan QaJ Qbg QaF Qaj Qvc Qm5 QjX QbS Qab QBm Qai QJ Qac QDh Qaa Qm3 QkC QdC QG Qae Qbf Qad.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU QaC QbJ QT3 Qvy QUb QUw QUc QUd.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qap QQ QZ QRT Qom Ql8 Qks QaO QkU QuB QnT Qj0 Qjq QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 QHO.
Import QtM QqV QNj Qrl QFu QxW QAn Qgw QkY QoD QPy QNi Qpa Qj4 Q3T QdTS Qbsg Qbsf Qa59 QHO QD7 QdXG QdXH QdXI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaM Qix Qav QfR Qj1 Qbp Qax Qcw QTF QG2 Qkd QyZ QBp QRw QyW QdQj QdXJ QdTh QdW8.
 
Local Abbreviation creation_calls:=(Yn8[strlit "increment_nonce";strlit "start_child"]).
Definition message_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example message_cut:prefix_target message_mark[]YcT=Some Y5g/\
excludes_site(Yn8[strlit "start_child"])(fun _=>true)(before_mark message_mark YcT)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example message_arenas:forallb(YaG message_mark Yl4)(functions guestAst)=true/\
forallb(YaG message_mark Yjn)(functions guestAst)=true/\excludes_site message_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma second_rest(g x:S)c args:lreach YbF g c x ->YN c(strlit "start_child")args ->exists m,reached YbF g YcT m/\lreach YcT m c x.
Proof.
intros L Here.
pose proof(Yxc[strlit "increment_nonce";strlit "start_child"]_ _ _ Here eq_refl)as Want.
pose proof(Yxc[strlit "start_child"]_ _ _ Here eq_refl)as Child.
destruct generic_shape as(F1&Rej&F2&Fc&_&_&_&_&End1&End2&_).
destruct gc_cut1 as(C1&S1);destruct gc_cut2 as(C2&S2).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YbF gc_t1 g c x C1 F1 Want L)as(v&pre&In&_&Rv&_).
rewrite S1 in In,Rv.
destruct(YeD _ _ _ _ _ In)as[(-> &_)|[Bad|(m&Test&Tail)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&w&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End1 Test)as ->.
pose proof(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))as R1.
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YgO gc_t2 v c x C2 F2 Want Tail)as(w&pre2&In2&_&Rw&_).
rewrite S2 in In2,Rw.
pose proof(Yn _ _ _ _ _ _ R1 Rw)as R2.
destruct(YeD _ _ _ _ _ In2)as[(-> &_)|[Bad|(z&Test2&Tail2)]].
{ discriminate Want. }
{ exfalso;destruct(YXP _ _ _ _ Bad)as[(-> &_)|(b&y&Down&Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Fc Later Child)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want). }
pose proof(passed_skip _ _ _ _ End2 Test2)as ->.
exists w;exact(conj(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Test2))Tail2).
Qed.
Lemma zero_code_formal(x:S)vs ls rt:extra.OPT_MMAP(eval x)Yghr=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock x))(strlit "code_address")(n2w 0).
Proof.
intros Args Look;cbn[Yghr extra.OPT_MMAP eval]in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem creation_code_zero lower(start g0 x:S)c args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YbF g0 ->lower<=clock x ->lreach YbF g0 c x ->YN c(strlit "start_child")args ->exists m,Ya x(strlit "cm")m/\Yj x m 104=panSem.Word(n2w 0).
Proof.
intros M0 B U P At0 Time L0 Here.
destruct(second_rest g0 x c args L0 Here)as(g&Rg&L).
pose proof(Yn _ _ _ _ _ _ At0 Rg)as At.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct message_cut as(Cut&Free).
destruct(cut_state(Yn8[strlit "start_child"])message_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)YcT _ g c x Cut Free(Yxc[strlit "start_child"]_ _ _ Here eq_refl)L)as(v&pre&Lv&Path&Rv&_).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
unfold Y5g in Lv.
destruct(YgU _ _ _ _ _ _ _ _ Lv)as[(-> &_)|(b&ls&rt&val&t&Entry&Body&Shape&Ty&Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 Mv)in Fn.
destruct(YJt(dec_clock v)vs b ls rt Fn)as(-> &gas&bank&Typed).
pose proof(zero_code_formal v vs ls rt Args Fn)as Zero.
set(en:=set_locals ls(dec_clock v))in*.
assert(Lt:lower<=clock v).
{ pose proof(evaluate_clock _ _ _ _ Body)as C1;change(clock en)with(clock v-1)in C1.
pose proof(YaE _ _ _ _(Yac _ _ _ _ Tail))as C2;cbn[clock set_var set_locals]in C2;lia. }
destruct message_arenas as(T1&T2&T3).
assert(Ar:Y8 v).
{ refine(YkO message_mark start v Y5g lower T1 T2 eq_refl eq_refl T3 _ _ M0 B U P eq_refl(Yn _ _ _ _ _ _ At Rv)Lt).
- intro tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Ord&_)).
pose proof Typed as(_&_&_&_&tr&st&ds&Tr&_).
destruct(Yl9R en t fp sp gas bank(n2w 0)tr val(proj1 Mv)Sp Fp Ord Typed Zero Tr Body)as(m& -> &C104&_).
assert(Eq:x=set_var(strlit "cm")(ValWord m)(set_locals(locals v)t)).
{ unfold YU1 in Tail.
destruct(YeD _ _ _ _ _ Tail)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(plain_call(Some(None,None)) (strlit "start_child")_ _ _ _ Logic.I In)as(_&E);first[exact E|exact(eq_sym E)].
- exfalso;refine(YgF(strlit "start_child")_ _ _ _ _ In Here _);reflexivity. }
exists m;rewrite Eq;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact C104].
Qed.
End QdXP.
Module QdXQ.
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
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yj1:=(Yi guestFn_frame_start).
 
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbe QT QU Qax Qdu QdG Qah Qaf Qao QJ QN Qam.
Import QHO Qa6h Qa6q Qa2j QaAI Qgd QacO Qbu Qbj Qbw.
Local Opaque evaluate Yh guestAst.
Import QdXG QkT Qj8 QaU QacO Qbu Qbe Qah.
Local Opaque evaluate Yh guestAst.
Import QdXH QU Qak QyW QjK QdTX QaN Qbp Q9P Qrl QaO Qaw QdW8.
Local Opaque evaluate Yh guestAst.
 
Definition dispatch_site(p:prog 64):bool:=match p with Dec k _ _ _=>bool_decide(k=strlit "ca") &&hasc(strlit "run_precompile")p|_=>false end.
Definition after_msg:prog 64:=Seq YuR Ykq.
Definition ca_body:=match Ykq with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition ca_arm:=match ca_body with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition ca_rest:=match ca_body with Seq _ r=>r|_=>panLang.Skip end.
Local Abbreviation run_only:=(Yn8[strlit "run_precompile"]).
Example zero_shapes:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya9(strlit "ev")112)after_msg) /\
Ykq=Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body/\
ca_body=Seq(If(Cmp asm.NotEqual(Var Local(strlit "ca"))(panLang.Const(n2w 0)))ca_arm panLang.Skip)ca_rest/\hasc(strlit "run_precompile")ca_rest=false/\
prefix_target dispatch_site[strlit "msg"]after_msg=Some Ykq/\excludes_site run_only(fun _=>true)(before_mark dispatch_site after_msg)=true/\
forallb(YaG dispatch_site below)(functions guestAst)=true/\
reached_prefix_check dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem dispatch_cells {F}(en x:state 64 F)site(K:word 64->Prop):code en=Yh ->(forall a,K a ->transfer_keeps en a) ->reached prologue en site x ->dispatch_site site=true ->forall a,K a ->memory x a=memory en a.
Proof.
intros C Keep At Mark.
destruct zero_shapes as(_&_&_&_&_&_&Closed&Prefix).
refine(reached_prefix_sound dispatch_site below(arithmetic_read_only(arithmetic_reader 3))entry_callee prologue en(fun s=>forall a,K a ->memory s a=memory en a)_ _ _ Closed prologue Prefix en site x C(reached_root _ _)(fun _ _=>eq_refl)At Mark).
- intros s t Same Prior a Ka;rewrite<-(Prior a Ka);exact(f_equal(fun d=>fst d a)Same).
- intros p Pure u r t Now Prior Run _ a Ka;rewrite<-(Prior a Ka).
exact(f_equal(fun d=>fst d a)(Ydq _(@YbV F 3)p Pure u t r(YP _ _ C _ _ Now)Run)).
- intros p f args0 Ok Called u b ls rt r t Now Prior Enter Run Flow a Ka;rewrite<-(Prior a Ka).
unfold entry_callee in Ok;rewrite !orb_true_iff in Ok;destruct Ok as[[Pure|M]|M].
+destruct Enter as(vs&Args&Look&Tick);pose proof(YP _ _ C _ _ Now)as Cu;rewrite Cu in Look.
exact(f_equal(fun d=>fst d a)(YbV 3 f Pure vs b ls rt Look(set_locals ls(dec_clock u))t r Cu Run)).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_introl M)Now Called Enter Run Flow).
+apply bool_decide_spec in M;exact(Keep a Ka p f u args0 b ls rt r t(or_intror M)Now Called Enter Run Flow).
Qed.
Lemma loaded_word {F}(s:state 64 F)e a w v:eval s(panLang.Load One e)=Some v ->eval s e=Some(ValWord a) ->memory s a=panSem.Word w ->v=ValWord w.
Proof.
intros E A W;cbn[eval]in E;rewrite A in E;cbn in E.
match type of E with context[if ?c then _ else _]=>destruct c;[|discriminate E]end.
rewrite W in E;injection E as<-;reflexivity.
Qed.
Theorem zero_prologue {F}(en:state 64 F)ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->Yj en msg 104=panSem.Word(n2w 0) ->transfer_keeps en(msg+n2w 104)%w ->pairs_ok prologue en.
Proof.
intros C Ev Msg Zero Keep.
refine(pairs_lexical[strlit "run_precompile"]prologue en C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt Na L Here En e _;exfalso.
unfold named in Na;cbn[existsb]in Na;apply orb_true_iff in Na as[Na|Na];[|discriminate Na];apply bool_decide_spec in Na;subst f.
destruct zero_shapes as(S1&S2&S3&No&Cut&Free&_&_).
rewrite S1 in L.
destruct(YeD _ _ _ _ _ L)as[(-> &_)|[In|(y&Skip&L1)]].
{ contradiction Here. }
{ exact(YgF _ _ _ _ _ _ In Here eq_refl). }
pose proof(reached_child _ _ _ _ _ _(reached_root prologue en)(seq_right_run _ _ _ _ Skip:child_run prologue en _ y))as R1.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YlZ _ _ _ _ _ _ _ L1)as[(-> &_)|(v0&Got&Sh&L2)];[contradiction Here|].
pose proof(YdC en(strlit "ev")ev 112 Ev)as Eq0.
pose proof(loaded_word _ _ _ _ _ Got Eq0 Msg)as ->.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Got Sh))as R2.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
pose proof(Yxc[strlit "run_precompile"]_ _ _ Here eq_refl)as Q.
destruct(cut_state run_only dispatch_site ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)after_msg Ykq s c x
ltac:(vm_compute;reflexivity)Free Q L2)as(v&pre&Lv&Path&Rv&_).
destruct(Yl92 _ _ _ _ _ _ Path _ Cut)as(_&Slots).
assert(Mv:Ya v(strlit "msg")msg).
{ unfold Ya;rewrite(Slots(strlit "msg")(or_introl eq_refl));unfold s;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cell:memory v(msg+n2w 104)%w=panSem.Word(n2w 0)).
{ rewrite<-Zero;refine(dispatch_cells en v Ykq(eq(msg+n2w 104)%w)C _(Yn _ _ _ _ _ _ R2 Rv)ltac:(vm_compute;reflexivity)_ eq_refl);intros a<-;exact Keep. }
change(lreach(Dec(strlit "ca")One(panLang.Load One(increment(strlit "msg")(n2w 104)))ca_body)v c x)in Lv.
destruct(YlZ _ _ _ _ _ _ _ Lv)as[(-> &_)|(ca&Lca&_&L3)];[contradiction Here|].
pose proof(Ybe v(strlit "msg")msg(n2w 104)Mv)as Eq1.
pose proof(loaded_word _ _ _ _ _ Lca Eq1 Cell)as ->.
rewrite S3 in L3.
destruct(YeD _ _ _ _ _ L3)as[(-> &_)|[In|(z&_&In)]].
- contradiction Here.
- destruct(YFB _ _ _ _ _ _ In)as[(-> &_)|(w&Guard&In')];[contradiction Here|].
cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;cbn in Guard;injection Guard as<-.
exact(YgF _ _ _ _ _ _ In' Here ltac:(vm_compute;reflexivity)).
- exact(YgF _ _ _ _ _ _ In Here No).
Qed.
End QdXQ.
Module QdXR.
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
Import Qak QaY Qbem QkY Qb0 QcOY QFu QxW Qah Qbm QcN7.
Import QFa QOy QPh QOz QQT QI1 Qee Qb6 Qty QT Qag Qc7 Qci QjA Qan QbD Qbg QaF QbG QbS QAZ Qaf QRy Qny QRz QRA QRs QRB QhD QvA QdC Qae Qbf QaW.
Import Qdo QuE Qhe Qyf Qbf2 QKS QeH Qar QY Qgw QU QcLK QIo QcLc QyZ QaJ QZ Qap Qaj QaD QrR Quu QQ QcOZ Qab Qai QAn QJ Qb8 Qac QPn QcRE QcRF QDe Q8i QcXq QcOa QDh Qaa QN QkC QG QNi Qaz Qau Qm1 Qla Qas QcXr.
Import QbeY QbeZ SiteTracker Qjq Qj0 Qax Qao QdG Qsi QyW QdQj QRT QdQl QdQm QSc QdQn QdQo QdQp QdQq QdQr QX6 Q3l QjK Qli Qug QJj QcR QCd QqA QRd.
Open Scope N_scope.
Import ListNotations.
Import QbfS QdQs QdXG QdXH QdXI QdXQ QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_start_child).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem start_child_pairs {ow} sel ws kb input ctxt s0 k lower(a u w e:S)ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a YhV w ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->YvB w msg ->QJ.entry_call w(strlit "start_child")YfzQ p ls rt ->
(exists m,Ya w(strlit "cm")m/\Yj w m 104=panSem.Word(n2w 0)) ->pairs_ok p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Entry(mz&Cmz0&Zero0).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached YhV w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0&q0&rows0&n0&bo0&arr0&t0&log0&bu0&f0&i0&m0&ca0&sender0&sp0&fp0&_&_&_&Cm0&_&_&_&_&Ms0&Fs0&_&_&_).
destruct Entry as(vs&A&L&_).
pose proof(Yb6H w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qbem.create_args=Some vs)in A.
cbn[Qbem.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yi guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
assert(Cme:Ya en0(strlit "cm")m0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Kie:Ya en0(strlit "kind")(n2w 2))by(unfold en0;rewrite<-Hls;reflexivity).
assert(Mse:Ya en0(strlit "child_mark")sp0)by(unfold en0;rewrite<-Hls;reflexivity).
assert(Fse:Ya en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite<-Hls;reflexivity).
clear Hls.
set(s:=YjB en0).
assert(Frame:Yl s=Yl w)by reflexivity.
assert(Seed:Yi9W s).
{ destruct Launch as(b1&q1&rows1&n1&bo1&arr1&t1&log1&bu1&f1&i1&m1&ca1&sender1&sp1&fp1&T1&J1&Floor1&Cm1&Cell1&K1&From1&Read1&Ms1&Fs1&Room1&Sp1&Fp1).
assert(m1=m0)as ->by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as ->by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as ->by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(YnG w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts&Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(Yca w s _ _ _ _ _ _(Ya4 w s b1 t1 msg f1 i1 Frame)R)].
- unfold Ya;rewrite Loc by discriminate;exact Mse.
- unfold Ya;rewrite Loc by discriminate;exact Fse. }
assert(Kind:Ya s(strlit "kind")(n2w 2)).
{ unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(Yn _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(YiDX w s msg Frame Seed Launch)as Start.
destruct(YVj s bs pl rows n bo arr tx log builder msg fence first Start(Yfp w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
refine(pairs_lexical[strlit "frame_start"](Yi guestFn_start_child)en0(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls1 rt1 N Lx Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
assert(Want:start_calls c=true)by(refine(Yxc _ c _ args Here _);vm_compute;reflexivity).
destruct(start_walk en0 x c Lx Want)as[(Lp&Rp)|(z&Pre&Rp&Rz&Lz)].
- exfalso;exact(YgF _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
-  
clear Want Lx.
pose proof(Yn _ _ _ _ _ _ Rb Rp)as Path.
change(reached YA a Ygi s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(Yn _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:Y69 en0 z).
{ apply Yghx;[exact Kie|].
pose proof Pre as Step1;change(evaluate(Ygi,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[Ygi Yi guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0&Names).
assert(Keys:YiZ z(strlit "csnap"::YfI)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9&H);exists v9;unfold Ya;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key YfI ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,YjB;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:Yi4b s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yl3o input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(Yg6 e w s ev rec Frame Bank)Pre))as Iz.
pose proof(Yl3p bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(Yl3r bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeX s ev rec(proj1(proj1(Yg6 e w s ev rec Frame Bank))))as(top&H&Bound0&Cap).
rewrite Sp in H;injection H as<-.
destruct(Yl3q cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin&Snap).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
pose proof(YXH input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez&Cz&_) &_).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:Ya z(strlit "cm")m)by(unfold Ya;rewrite NamesS by auto;exact Cm).
assert(Kz0:Ya z(strlit "kind")(n2w 2))by(unfold Ya;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)as(op&opened&child&cr&PathO&E&Msg&Tag&Open&Mx&G&Ar&Act&C&_&Link0&Other).
pose proof(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ Lz))as At.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lz)Here En)as AtB.
assert(b=Yi guestFn_frame_start)as ->.
{ rewrite(Qci.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in*.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell))Msg Tag Open G C Other)as(Fc&Bottom&GapC&CutC&Link&To2&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YnG z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp&Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(Yac _ _ _ _ Lz)).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit(proj1 journal_globals_fixed));exact Journal. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite Yq by lia;lia]. }
assert(ReadZ:Ycv bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgW z entry _ _ _ _ _ sender(YeO z op entry _ _ _ _ _(Ya4 z op _ _ _ _ _ E)(proj1 Switch))ReadZ). }
pose proof(proj1 Tz)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydu cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(YKH cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y5h key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(Yar _ _ Cl(Yi guestFn_frame_open,op) (proj1 Mop)B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
assert(Mm:mz=m).
{ pose proof(eq_trans(eq_sym Cmz0)Cm0)as Q1;injection Q1 as ->.
assert(Cs:Ya s(strlit "cm")m0)by(unfold s,YjB,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cme).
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
assert(LateE:late_run lower(Yi guestFn_frame_start)entry).
{ intros r8 t8 Run8;pose proof(Ya6 _ _ _ _ _ _ _ _ Ventry Body Run8)as Low1;lia. }
assert(Mode:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj JournalE(conj Sent(conj To2(conj SenderEntry(or_intror Ke)))))). }
refine(zero_prologue en1 child m(eq_trans(f_equal(@code 64 _)Eq1)(proj1 Mx))ltac:(rewrite G1;exact Act)(eq_trans(Cells1 _ _)Link)(eq_trans(Cells1 _ _)Zero)_).
pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
refine(transfer_cells input ctxt s0 k lower entry en1 cr child m D U P(Yn _ _ _ _ _ _ Root Ventry)LateE Act Fc Link Bottom GapC Mode Pro Eq1 _ _).
rewrite Yq by lia;lia.
Qed.
End TrackCache.
End QdXR.
Module QdXS.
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
Import QuE Q0m Qhe QBp QIy QNO QY QU QcMZ QWN QEr QaU Qgv QRl Qbn QrR Quu Qrs Qce Qb8 QcOm QcRB QcXj Q8i QcXm Qny QcR3 Qla Qas QuO QeZ Qp6 Qtv QfL Qko Qfa Qb0 Qan Qn9 Qba Qap QaF QaD Qbx Qa1 QaK Qab QjN QqQ Qah QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv Qjk Qiu QeX QlX Qaa QpG QjB Qj3 QkG Qmq QT QaI QzC Qwn Qcu Qgf QeI QdC QdV QBU QAh.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qea Qaf Qao QKS QDe Qdo Qm1 QlH QaW Qlx QuJ QpP QcON QjX Qkd QyZ QDh Q6I Qaz Qug Qax SiteTracker QcR QdQC QdQF QdQN QyW QdQk QdQs Qpe QX6 Q3l QjK Qli.
Open Scope N_scope.
Import ListNotations.
Import QbS QyT QdXG QdXP QdXR Qav QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Section TrackCache.
Context(cacheTag:YgB).
Theorem creation_pairs {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA a ->reached YA a(Yfj d)e ->Yl e=Yl a ->evaluate(YA,a)=(ow,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->Yf4 a bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first a ev ->Ycr a bs tx msg fence first((ev,rec)::tail) ->Yj a ev 168=Yj a msg 152 ->YjQ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb1 a tx ->
(forall spec,List.In spec tx_rows ->Yf1 a tx spec) ->Ydu cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->pairs_ok(Yfj d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
refine(pairs_lexical[strlit "generic_create"](Yfj d)e(proj1 Me)ltac:(destruct d;vm_compute;reflexivity)_).
intros f c caller args b ls rt N L Here Enter.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
pose proof(Yac _ _ _ _ L)as Rc.
assert(b=YbF)as ->.
{ rewrite(Qci.entry_body caller _ _ _ _ _(YP _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(YbN _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXS d e en(proj1 Me)At)as(pre&Pre&Eq).
pose proof(Yl3H root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds&Cells&Words&Ix&Pass).
destruct(Yl3Q input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep&Sender).
destruct(Keep pre None Pre Logic.I)as((Banks&Buffer&_) &_).
destruct(Yl3D cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre&Spre).
assert(Reg:Yrk cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(YdX a pre en bs tx Eq Spre))].
refine(conj(Yg6 e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(Yfp pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(Yim a pre en _ _ _ _ _ _ Pass(Yon pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
refine(pairs_lexical[strlit "start_child"]YbF en(proj1 Men)ltac:(vm_compute;reflexivity)_).
intros f c1 x args1 b ls1 rt1 N1 L1 Here1 Enter1.
unfold named in N1;cbn[existsb]in N1;apply orb_true_iff in N1 as[N1|N1];[|discriminate N1];apply bool_decide_spec in N1;subst f.
assert(Time:lower<=clock x).
{ destruct(evaluate(c1,x))as[r9 t9]eqn:E9.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh(Yac _ _ _ _ L1))Body E9)as T1.
pose proof(evaluate_clock _ _ _ _ E9)as T2;lia. }
pose proof(creation_code_zero lower start en x c1 args1 M(Qav.Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Site Rh)Time L1 Here1)as Zero.
destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> &Qx&Launch&Sc).
assert(args1=YfzQ)as ->by exact(eq_sym(proj2 Here1)).
exact(start_child_pairs cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(Yn _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 Zero).
Qed.
End TrackCache.
End QdXS.
Module QdXT.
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
Import QuO Qdo Qp6 Qtv Qee Qb6 Qko Qfa Qb0 Qes Qn9 Qap QbV QbK QbO QjN Qku QqQ Qfm QvI Qo6 Qxr Qww Qwv Qwg Qwz QBv QlX QhD QnR QpG QjB Qmq.
Import QzC Qwn.
Import Qgf QeI QdC QdV Qli QjK Qpe QBU Qwf Qlz QrJ QfO Qm4 Qid QrC.
Import BBCopy QaM.
Import Qaa Qac QeZ Qvf Qr6 QuS QrS Qfo.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq QkO.
Import Qad Qap QiJ QfQ Qu5 QlT QjT Qja.
Import SiteTracker.
Import QgC Qey Qa0 Qec Qcv QdY QaC QkI QbE QaX QkA Qbz QkW Qiq Qns QlL QhU Qcu QmY Qpq Qmu QcN Qkw Qqa Qu1 Qdt Qwy QwA QqI Qy0 QyU Qoq Qlp QoN Qxc QyK QAy QwM Qlc QvZ Qln QsJ QkO QuI Quv Qup Qus QxZ QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ Qoz QsP.
Import Qs8.
Import QU.
Import Qbk.
Import Qba Qnu Qcw QcM Qlw QoU Qk9 QkJ Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx QcW Qa1 Qak QiR Qjc QmP QcF Qb8 QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI QjD QfP.
Import QrM QY QT Qag QbY Qc7 Qci QdM Qd5 Qd2 Qcc QjA QZ QlN QjW QaF QmZ QqP Qiz QoB Qrd QbG QaU QbS QaK QnA Qdj Qk1 Qab QaE Qbl QgI Qpv Qej Qj8 QdG QpW Qer QqU Qeg Qj4 Qaf QdF Qmh Qil Qb4 QmL Qct Qaa Qat QkT Qp7 QlO Qgx QjG Qq1 Qam Qay QjM QeZ QkQ Qi8 QtP Qdb Qav Qb0 Qta Que QjE QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO Qre.
Import QrN QeX QtR QoH Qn4 QgS Qox BBPc Qr9 BBJump BBSwap Qsl Qsm Qso Qrz Qqm BBCopy QqY Qfr Qe7 Qcb Qh4 QkD QvX QvY.
Import Qxi Qzx Qwb Qwi Qv0 QmU Qkv Qnv Qt1 Qnc QnE QgR Qyy Qch Qmq Qw8 Qh6 Qk6 Qn6 Qax QcR Qpe Qek Qel Qe4 Qim QhT Qc8 Qh2 Qde QpK Qcg QAj QzB QBI QAC QzR.
Import QBy IRBackCapBuilderShift QjK Qli.
Import QAh Qdo.
Import Qh8 Quz QfM Qee Qb6 Qar Qes Qcx QaJ FrameIterationWork QbZ QbV QbK Qaj QQ QbO Qku Qai QJ Qac Qfm QAW QwO Qie Qid QhD Qtf Qx1 QeN Ql9 QaR QN QG Qd3 QnR Qt7 Qau.
Import Qm1 Qas QyH Qea QlH Qlx QuJ QdV QdE Qla QaV Qzr QyT.
Open Scope N_scope.
Import QdXG QdXS QdW8.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round_pairs d input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YqN start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,YaM x ev rec tail ->Yk0 bs tx msg fence first x ev) ->reached QG.entry_call start YA s ->Yl s=Yl x ->late_run lower YA s ->reached YA s(Yfj d)h ->Yl h=Yl s ->pairs_ok(Yfj d)h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YF in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaM x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Yhq x s root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(Yh5 bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfP bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yil start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yku x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
 
assert(Runtime:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(Ypy s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yom s)by exact(Yqd x s Begin Core0).
assert(Links:Yax s)by exact(Ycc x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ylc input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Site(Yic s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:YaM s ev rec tail).
{ unfold YaM;rewrite Eg;exact(conj Ev(conj Cur(Yie x s ev rec _ Em Spill))). }
assert(Reads:YbZ s bs tx).
{ destruct Core as(b1&t1&B1&T1&_&Rd);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf&Tl&_).
assert(Indexed:Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:Yg5 s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(Yik x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
 
destruct(Yjv input ctxt s0 k s D Site)as(block&kb&_&_&_&Key&_).
destruct(Ymz input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&prior&_&Work&_&_&_&Cache&_).
assert(OwnerS:exists own,Y7 s bs tx msg fence first own/\
forall p r,List.In(p,r)(cons(ev,rec)tail) ->forall b len,YcJ s p b len ->own b len/\w2n msg+176<=w2n b).
{ destruct Owned as(regions&Owner&All).
exists regions;split;[exact(Ya4 x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(YcJ(Yl s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(YJa s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia)Cache)as(Reg0&item&address&inner&Place&Gaps&Loc&High&Rows&Sep).
destruct(evaluate(YA,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity).
pose proof(YyM start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_&_&_&_&_&_&_&Fit0&_).
pose proof(Yy9 input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_&_&Child&Wl).
pose proof(Ybp s ev 168)as C1;pose proof(Ybp s msg 152)as C2.
assert(Same:Yj s ev 168=Yj s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:YjQ s msg 152).
{ destruct OwnerS as(own&R&_).
destruct Child as(floor0&Access).
intros h0 Ptr0.
destruct(YxR s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_pairs(item,(0,address))(Yn0 s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End QdXT.
