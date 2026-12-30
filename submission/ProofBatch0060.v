From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0026 ProofBatch0004 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0008 ProofBatch0007 ProofBatch0028 ProofBatch0024 ProofBatch0014 ProofBatch0018 ProofBatch0006 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0021 ProofBatch0030 ProofBatch0025 ProofBatch0049 ProofBatch0043 ProofBatch0031 ProofBatch0035 ProofBatch0032 ProofBatch0013 ProofBatch0042 ProofBatch0011 ProofBatch0033 ProofBatch0050 ProofBatch0044 ProofBatch0034 ProofBatch0047 ProofBatch0012 ProofBatch0045 ProofBatch0059 ProofBatch0039 ProofBatch0040 ProofBatch0037 ProofBatch0036 ProofBatch0010 ProofBatch0017 ProofBatch0020 ProofBatch0051 ProofBatch0022 ProofBatch0019 ProofBatch0041 ProofBatch0056 ProofBatch0048 ProofBatch0046 ProofBatch0052 ProofBatch0053 ProofBatch0038 ProofBatch0055.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics Require ast.
Module Qaf0.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qpl Qrp QaSf QaSx QaSt Qae Qzl Qan.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QJ QG Qao Qeq QaTT QaSw Qbf Qaei Qa83 QaeZ Qaej Qaek Qael.
Local Example first_checks:YCE gLT gTop/\YCE gTop gR3/\YCE gR3 gR2/\YCE gR2 gR1/\YCE gR1 gR0/\
YCE gR0 gFr/\YCE gFr gMk/\forallb(YqQ mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeY gLT QG.entry_call=[YGg] /\YeY gTop QG.entry_call=[YdLY] /\
YeY gR3 QG.entry_call=[rb3] /\YeY gR2 QG.entry_call=[rb2] /\YeY gR1 QG.entry_call=[rb1] /\
YeY gR0 QG.entry_call=[YbGp] /\YeY gFr QG.entry_call=[fr_dec] /\YeY gMk QG.entry_call=[FB] /\
YeY sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YCE mW mS/\YCE mS mF/\YCE mF mCh/\YCE mCh mK/\YCE mK mR/\YCE mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeY mS QG.entry_call=[YdPf] /\YeY mF QG.entry_call=[YdPe] /\
YeY mCh QG.entry_call=[YdPd] /\YeY mK QG.entry_call=[k_dec] /\
YeY mR QG.entry_call=[YiB] /\YeY mL QG.entry_call=[Y83].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QpR Qbm QbI QaSk Qpl QaDX Qa8a QPG Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN QfD Qzl QaP Qw0 QT Qak QgQ Qeo Qbc QgZ Qos QaG QaL Qg1 Qad Qaw QN Qa5 Qef QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qml Qa2t Qa28 Qpm QdI QPU Qa84 QaO Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o Qa8G Qa8H Qa8J Qa8I Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a QfT Qa8Y Qjy Qa8b Qa8d Qa83 Qmx Qh1 Qfz Qpo Qa8L QpO QoC Qa8T QqC Qa9E Qa9H Qa9F Qa9C Qa8v Qa93 Qa9B Qok Qw0 QaDS QaDV Qa8h Qa8m Qa8n Qa8q QaDW QaDY QaDX QaS Qf4 Qdk Qiy Qik QnL Qp8 Qa8c Qnf QnP Qj9 QbI QO3 QU1 Qoi QjP QaY Qfu QaB QaSl QaDR QaSh QfD Qzl QaP Qpl QaDc QaSU QaDa QeA Qcd Qa8Z Qae QS9.
Import Base.
Import QfD Qzl QaP QpR QcX QaT QaVJ QaSl Qae QaDb QaKz QaSz QaSq QaVK Qaew Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO.
Import panProps.
Import QbJ Qk8 QoE Qng QaL Qdf.
Import Qa7o Qa82 Qa7y Qaf QaJx QaJw Qa81 QaN QaJy.
Import Qcf Qbp Qzp Qab Qa7z.
Import Qcs QaTQ QaTP QaT4 QaTO QaTJ QaT8 Qh1 QfT Qa8Y QcA QcL Qaed QlV Qax QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qfz Qa2.
Import Qp8 Qpo Qjy.
Import Qyk Qxw Qds QaB Qfu Qv9 QaS QQ QaSO QH2 Qrp.
Import QaSg QPG Qae Qcd Qau Qmx Qa8d Qpl QQw QCh Qa8Z QaSf Qan QaSy QaT5 QaSt Qzl Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QG Qao Qeq QaTT QaSw Qbf Qaei Qa83 QaeZ QJ Qaa Qaej Qaek Qael Qaew Qaex.
Local Opaque evaluate Yh.
Import Qac Qaey QBS Qaez.
 
Definition YdRb {F}(s:state 64 F)live kinds:=mapped s/\Y8 s/\
Yb5 s Yc9 Yc8 YG/\
exists sp frames hp,Ymk s sp frames/\YKe s hp live kinds/\Ycf0 s frames hp live kinds.
Definition YdRc {F}(x:state 64 F)hp live kinds node:=mapped x/\Y8 x/\
Ya x(strlit "node")node/\YKe x hp live kinds/\live node/\memory x node<>panSem.Word(n2w 0) /\
Yb5 x Yc9 Yc8 YG.
Theorem YdRd {F}(w u:state 64 F)live kinds vnd vk:YdRb w live kinds ->eval(dec_clock w)YdQI=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YwH,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ymk u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YPH u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YEy]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YEy]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbL=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbL)by exact(YeJ YbL(YwH,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbL in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(Hp&_&Graph&_);unfold Yo in Hp.
pose proof Pk as(G&Low&Top&Links);cbn[YEy]in Top.
assert(Top0:Ya(dec_clock w)YbL fr0)by exact Top.
pose proof(YFo _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=Yn5(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(Yn5(kinds n)))by(apply(YFo _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(Yn5(kinds n))))in Scan.
assert(K:Ya en YbL fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(Yn5(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ymk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YdRV en u hp sp0 live kinds fr0 rest0 n i Me Pack Pool Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(YdRU en u hp sp0 live kinds fr0 rest0 Me Pack Pool Cap Scan)as(Su&Pu' &_).
destruct(Ycf5 en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YEy]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeJ(strlit "nd")(YwH,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(YdRT u hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Inn Lu Du).
Qed.
Local Example dwalk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YiB=true/\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YiB=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdRe {F}(w u:state 64 F)live kinds:YdRb w live kinds ->child_run Y83 w Y83 u ->YdRb u live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Frames)Edge.
destruct(YdPs w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdPs w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YEy]in Top.
unfold YiT,Yyf in Eg;cbn[eval]in Eg;unfold Ya,YbL in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(YdRa(dec_clock w)u hp sp fr rest live kinds Md Ar Pk Pool Frames Lay Run)as(frames' &ptr&next&Pk' &Pool' &Frames').
destruct dwalk_sponge as(Cs&Cp).
split;[exact(YQ _ _ _ _ Run Md)|split;[exact(YbGl(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb5 in*;rewrite(YbI _ _(Ybx(strlit "keccak_st")8)YiB Cs(dec_clock w)u _(proj1 Md)Run),
(YbI _ _(Ybx(strlit "keccak_pad")8)YiB Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool' Frames')).
Qed.
Theorem YdRf {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start YGg s ->exists x,reached QG.entry_call start FB x/\reached FB x Y83 s/\
(YdQS x ->exists h live kinds,loop_inv s h live kinds) /\
(forall hp live kinds node,YdRc x hp live kinds node ->YdRb s live kinds).
Proof.
intros C R.
destruct first_checks as(B1&B2&B3&B4&B5&B6&B7&_);destruct first_sites as(_&S2&S3&S4&S5&S6&S7&S8&_).
pose proof B6 as(Dc0&_);pose proof B7 as(DcF&_).
 
destruct(YdPj _ _ start _ _ B1 C R ltac:(vm_compute;reflexivity))as(p2&x2&R2&E2&M2).
pose proof(pin _ _ _ _ _ C S2 R2 M2)as ->;pose proof E2 as E2c;rewrite top_eq in E2;inversion E2 as[? ? ? ? ? vt Et _| | | | | | | | |];subst.
 
destruct(YdPj _ _ start _ _ B2 C R2 ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite rb3_eq in E3;inversion E3 as[| |? ? ? ? Ebeg| | | | | | |];subst.
 
destruct(YdPj _ _ start _ _ B3 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite rb2_eq in E4;inversion E4 as[| |? ? ? ? E16| | | | | | |];subst.
destruct(YdPj _ _ start _ _ B4 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite rb1_eq in E5;inversion E5 as[| |? ? ? ? E8| | | | | | |];subst.
destruct(YdPj _ _ start _ _ B5 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite rb_eq in E6;inversion E6 as[| |? ? ? ? E0| | | | | | |];subst.
 
destruct(YdPj _ _ start _ _ B6 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdQN in E7.
inversion E7 as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? va za EnA EvA ShA RtA];subst.
{ exfalso;pose proof(Yb2W gR0(fun _=>false)Dc0 _ _ _ _ _ _(Qaf.YP _ _ C _ _ R7)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
 
destruct(YdPj _ _ start _ _ B7 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8' &M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8' as E8c;rewrite fb_eq in E8'.
inversion E8' as[| | | | |? ? ? ? ? ? ? ? ? EnB| | | |? ? ? ? ? ? ? ? ? vm zm EnM EvM ShM RtM];subst.
{ exfalso;pose proof(Yb2W gFr(fun _=>false)DcF _ _ _ _ _ _(Qaf.YP _ _ C _ _ R8)EnB ltac:(vm_compute;reflexivity))as Bad;discriminate Bad. }
assert(At0:reached FB x8 Y83(set_var(strlit "top")vt x2)).
{ eapply reached_child;[|apply seq_left_run].
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
exists x8;split;[exact R8|split;[exact At0|split]].
{ intro Entry.
destruct Entry as(h&node&M&Arena&Node& (hp&live&kinds&Pool&Typed&In) &Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(out&dst&sec&HpP&_&_&_&Work&_&_&_&Blocks&Graph&_).
rewrite HpP in Hp;injection Hp as<-.
assert(Floor:w2n YG<=w2n h)by(unfold Ygy in Work;pose proof(N.le_max_l(w2n YG)(w2n out+40));lia).
assert(Floor':w2n YG<=w2n hp)by(pose proof Pool as(_&_&_&_&_&_&Rm&_);lia).
pose proof(YceS _ h hp live kinds node M Pool Typed In Floor Fit Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=Yn5(kinds node))in Tag;subst tg.
 
pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yh)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YzS in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y8 za)by(exact(YaBj st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YyZ(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yqi(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y60 entry node hp).
{ apply(YbKQ x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y8 entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(Yn5(kinds node)))by(change(memory za node=Word(Yn5(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(YbGg,entry)=(None,x2)).
{ rewrite YdQO;exact(QjC.normal_sequence _ _ _ _ _ E0(QjC.normal_sequence _ _ _ _ _ E8(QjC.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbGh entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycen entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Yceb entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycdu entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y8 head)by exact(YbGm entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdQP.
eapply reached_child;[|apply seq_left_run].
change YGg with YGg.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
destruct(YceW x8 head h hp next live kinds Pool Typed Alh(proj1 Grow)Next(fun k K=>YceZ x8 head _ k Cx At K)
(YbD _ _ _ _ At)(QQw.reached_byte_order _ _ _ _ At)Old)as(PH&DH).
assert(Frames:Ycf0 head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YPP in*;destruct(kinds node);exact Data]]]]. }
exists h,live,kinds;split;[exact(YQ _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(YcfW x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH(conj DH Frames))).
}
intros hp live kinds node WR.
destruct WR as(M&Arena&Node&Pool&In&NonHash&Lay).
pose proof(proj1 M)as Cx;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&Alh&_).
pose proof Pool as(HpP&Blocks&Graph&Floor&_);unfold Yo in HpP.
rewrite HpP in Hp;injection Hp as<-.
assert(Floor':w2n YG<=w2n hp)by(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia).
pose proof(YdRQ _ hp live kinds node M Pool Fit In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory x8 node)as[tg]eqn:Mem0;change(tg=Yn5(kinds node))in Tag;subst tg;clear NonHash.
 
pose proof EnM as(vsm&Avm&Lm&_);cbn[extra.OPT_MMAP]in Avm;injection Avm;intros;subst.
rewrite Cx in Lm;destruct(mark_result _ _ _ x8 zm sp vm Lm Sp EvM)as[-> ->].
 
pose proof EnA as(vsa&Ava&La&_);cbn[extra.OPT_MMAP eval]in Ava;injection Ava;intros;subst.
lazymatch type of La with lookup_code(code ?st)_ _=_=>assert(Cst:code st=Yh)by exact Cx end.
unfold lookup_code in La;rewrite Cst,YzS in La;destruct(_&&_)%bool in La;[injection La as<- <- RtE|discriminate La].
pose proof(evaluate_code_invariant _ _ _ _ EvA)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ EvA))as Dom.
lazymatch type of EvA with evaluate(_,?st)=_=>assert(Az:Y8 za)by(exact(YaBj st za(n2w 48)va Arena Cx eq_refl EvA))end.
pose proof(evaluate_invariants _ _ _ _ EvA)as(_&_&Be&_).
apply(YyZ(n2w 48)_ _ _)in EvA;[|exact Cx|reflexivity].
destruct EvA as(p0&low&Gp&Gf&Above&Room& -> &MemA&Gl).
change(FLOOKUP(globals x8)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals x8)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yqi(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of E0 with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Sq:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals za)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals za)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact HpP. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz Cx)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:Y60 entry node hp).
{ apply(YbKQ x8 entry node hp Input Dom Be).
- intros key[<-|[<-|[]]];change(globals entry)with(globals za);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)MemA). }
assert(Ae:Y8 entry)by exact Az;pose proof Ae as(hp' &fp' &sp' & (Ap&Af&As) &Ordered).
rewrite H0 in Ap;injection Ap as<-;rewrite Sq in As;injection As as<-.
assert(TagE:memory entry node=Word(Yn5(kinds node)))by(change(memory za node=Word(Yn5(kinds node)));rewrite MemA;exact Mem0).
 
assert(Setup:evaluate(YbGg,entry)=(None,x2)).
{ rewrite YdQO;exact(QjC.normal_sequence _ _ _ _ _ E0(QjC.normal_sequence _ _ _ _ _ E8(QjC.normal_sequence _ _ _ _ _ E16 Ebeg))). }
pose proof Ordered as(_&Fit' &Low' &_).
destruct(YbGh entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)Sq H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(lia)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Setup)as(Stack&Child&LocalFr).
cbn[eval]in Et;rewrite LocalFr in Et;injection Et as<-.
destruct(Ycen entry x2 q node hp fp' live kinds Me(conj H0(conj Af Sq))Ordered(proj1 Q)(proj2 Q)ltac:(change scratchEnd with 2965299200 in High;change scratchEnd with 2965299200;lia)Ie Blocks In TagE Floor' Setup)as(next&Next&Grow&Data).
set(head:=set_var(strlit "top")(ValWord q)x2).
assert(Cur:memory head(q+n2w 16)%w=Word(n2w 0)).
{ exact(Yceb entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup). }
assert(Old:forall a,w2n a+8<=w2n hp ->memory head a=memory x8 a).
{ intros a A;change(memory x2 a=memory x8 a).
rewrite(Ycdu entry x2 q node hp(proj1 Me)(proj1 Q)(proj2 Q)H0 ltac:(change(w2n Yz)with scratchStart;exact Fit')ltac:(change scratchStart with 2952790016 in*;lia)ltac:(change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia)Setup a A).
change(memory za a=memory x8 a);rewrite MemA;reflexivity. }
assert(Ah:Y8 head)by exact(YbGm entry x2 None Me Ae Setup Logic.I).
 
assert(At:reached FB x8 fill_encoding_loop head).
{ rewrite YdQP.
eapply reached_child;[|apply seq_left_run].
change YGg with YGg.
eapply reached_child;[|exact E2c].
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[apply reached_root|exact E8c]. }
pose proof(YdRR x8 head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Ycf0 head[q]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n q+48<=scratchEnd)in End.
split;[|intros pp I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|]].
exists node,0;split;[exact In|split;[lia|split;[exact Child|split;[exact Cur|unfold YPP in*;destruct(kinds node);exact Data]]]]. }
split;[exact(YQ _ _ _ _ Setup Me)|split;[exact Ah|split;[exact(YcfW x8 head _ Cx At Lay)|]]].
exists q,[q],next;exact(conj Stack(conj PH Frames)).
Qed.
Theorem YdRg {F}(start:state 64 F):code start=Yh ->forall w,reached QG.entry_call start Y83 w ->exists x,reached QG.entry_call start FB x/\reached FB x Y83 w/\
(YdQS x ->exists h live kinds,loop_inv w h live kinds) /\
(forall hp live kinds node,YdRc x hp live kinds node ->YdRb w live kinds).
Proof.
intros C w R;remember Y83 as l eqn:L in R.
induction R as[|p s q u Prev IH Edge];[unfold Y83 in L;discriminate L|subst q].
destruct(classical_dec(p=Y83))as[->|Other].
- destruct(IH eq_refl)as(x&Rx&Lx&Ty&Wi);exists x;split;[exact Rx|split;[exact(reached_child _ _ _ _ _ _ Lx Edge)|split]].
+intro T;destruct(Ty T)as(h&live&kinds&I);exists h,live,kinds;exact(YdQM s u h live kinds I Edge).
+intros hp live kinds node WR;exact(YdRe s u live kinds(Wi hp live kinds node WR)Edge).
- destruct(YdQR start s u p C Other Prev Edge)as(-> & ->);exact(YdRf start s C Prev).
Qed.
 
Definition YdRh {F}(x:state 64 F):=exists node hp live kinds,Ya x(strlit "node")node/\
memory x node<>panSem.Word(n2w 0) /\YKe x hp live kinds/\live node.
Theorem YdRi {F}(start:state 64 F):code start=Yh ->YdQV start ->
(forall x,reached QG.entry_call start FB x ->YdQW x \/YdQT x \/YdRh x) ->YdQG QG.entry_call start.
Proof.
intros C Setup Cl u sp fr rest R Pk t Run.
destruct(YdQU start u C R)as(w&vnd&vk&Rw&En&Ek&Sc&Path).
destruct(YdRg start C w Rw)as(x&Rx&Lx&Ty&Wi).
destruct(Setup x Rx)as(M&Ar&Lay).
destruct(Cl x Rx)as[(h&node&Nd&T)|[Wt|(node&hp&live&kinds&Nd&Tag&P&In)]].
- destruct(Ty(ex_intro _ h(ex_intro _ node(conj M(conj Ar(conj Nd(conj T Lay)))))))as(h' &live&kinds&I).
destruct(YdQL w u h' live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
- destruct(Wt u sp fr rest(Path FB x Lx)Pk t Run)as(node&Nd&D);exists node;split;[exact Nd|exact D].
- pose proof(Wi hp live kinds node(conj M(conj Ar(conj Nd(conj P(conj In(conj Tag Lay)))))))as I.
destruct(YdRd w u live kinds vnd vk I En Ek Sc sp fr rest Pk)as(node' &Nd' &D).
exists node';split;[exact Nd'|exact D].
Qed.
 
Lemma YdRj {F}(a b:state 64 F)hp live kinds:Yl a=Yl b ->YKe a hp live kinds ->YKe b hp live kinds.
Proof.
intros E P;assert(Mem:memory a=memory b)by exact(f_equal memory E);assert(Gl:globals a=globals b)by exact(f_equal globals E).
unfold YKe,Yo,YdR8,Ynn in*;rewrite<-Mem,<-Gl;exact P.
Qed.
End Qaf0.
Module Qaf1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QJ QQ QT QN Qaj Qc8 Qch Qcw Qax Qix Qx8 QfR QbH Qj1 Qav QcU Qau Qaea Qaeh Qaei QmW Qlf QaF9 QcB QbM Qa6R QtN Qj9.
Open Scope N_scope.
Theorem YdRk {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->YdQB start.
Proof.
intros M B P u At.
destruct(YgD _ M B(YgE _(proj1 M)P))as[Prior Saved].
exact(Ymp start u(Yi guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
Qed.
Import QnI.
Local Opaque Yb0Q Yh panSem.evaluate YaW.
Local Lemma YdRl:YdPl<=YcA4.
Proof. vm_compute;discriminate. Qed.
Theorem YdRm {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->YdQG QG.entry_call start ->Yb2 QG.entry_call start(Yi guestFn_mpt_root)Y81.
Proof.
intros M B P Measured;set(root:=QG.entry_call).
pose proof(YdQF start M(YdRk start M B P)
(YdQH root start M Measured))as Walk.
pose proof(YdPn root start Walk)as Fill.
assert(Unit:Yb2 root start(Yi guestFn__node_rlp_fill)YcA4).
{ intros s r t k At Map Run Fin Work.
exact(N.le_trans _ _ _(Fill s r t k At Map Run Fin Work)YdRl). }
pose proof(Y8p root start Yb0Q _ _ _ _ YcA4(Yb0W root start)Yb1a Unit)as Seed.
pose proof(YoE YPk(fun m=>YiD root start(YaW m))
(YarT root start)Yb0V _ Seed)as Env.
exact(Env _ _ _ _ _ Yb1c YcA6).
Qed.
End Qaf1.
Module Q8v.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qael Qaet Qaeu Qaei QG QJ Qao SiteTracker QT QN QU Qac QQ Qav Qaj Qc8 Qch Qai.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qaep Qaex Qaey QBS Qaf0.
Definition YdRn {F}(start:state 64 F):=forall node h en site caller args,reached QG.entry_call start(Yi guestFn_compute_state_root)en ->lreach(Yi guestFn_compute_state_root)en site caller ->YN site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->memory caller node<>panSem.Word(n2w 0) ->memory caller(node+n2w 8)%w=panSem.Word(n2w 0) ->memory caller(node+n2w 24)%w=panSem.Word(n2w 0) ->exists hp live kinds,YKe caller hp live kinds/\live node.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q0v QT Qjd Qav Qaj QqB Qch QQ Qjj QJ Qia Qna Qm6 QN QAJ QXs QG QmX Q0q QmW.
Open Scope N_scope.
Import Qaf1 Qaet.
End Q8v.
Module Qaf2.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QRR QaOm QaPD QaPB Qai.
Import QgD Qav Qaj Qae QaN QaTW QgL QaTe QaTX QeV QfD QaSk QaRt QaKq Qzl Qdf QaTV QaKp QQ.
Definition YdRo {F}(start:state 64 F):=forall row t h arr n i,reached QG.entry_call start Yiu row ->Ya row(strlit "m")h ->YFn row h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoF row arr h n ->
(exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr) ->evaluate(Yiu,row)=(None,t) ->YFn t h/\YoF t arr h n.
Theorem YdRp {F}(start head t:state 64 F)mark arr n:mapped start ->base_addr start=n2w sourceBase ->YdRo start ->reached QG.entry_call start Yu4 head ->Ya head(strlit "m")mark ->YFn head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoF head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->evaluate(Yu4,head)=(None,t) ->YFn t mark.
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Loop.
assert(All:forall fuel s,clock s=fuel ->reached Yu4 head Yu4 s ->Ya s(strlit "m")mark ->YFn s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoF s arr mark n ->evaluate(Yu4,s)=(None,t) ->YFn t mark).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yiu,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Typed].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yiu,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfT Yiu eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHX start(dec_clock s)Yiu M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybi(strlit "m")Yiu eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybi(strlit "slice_arr")Yiu eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybi(strlit "n")Yiu eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Loop).
Qed.
End Qaf2.
Module QQx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaer QaRt QaUc QgL QgD Qae QaTW QaTV QaOm QRR QcE QaKr QaKq QdA Qrr Qfu Qam QG QJ Qeq Qaf Qaa Qao SiteTracker QU QT QN Qaj Qch Qav Qai Qan QQ QaO QaKt QBz Qad QM0 QaUb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Import Qaf2 QaTg QdD QeV Qfu.
Definition Y2p {F}(start:state 64 F)(arr:word 64):=forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Definition YdRq {F}(start entry:state 64 F):=exists mark arr n,Y99 entry mark arr n/\(0<n ->Y2p start arr) /\w2n mark<=w2n Yz.
Theorem YdRr input ctxt s0 k entry site caller args mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->lreach(Yi guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->YdRo start ->Y99 entry mark arr n ->(0<n ->Y2p start arr) ->w2n mark<=w2n Yz ->Ya caller(strlit "m")mark/\YFn caller mark.
Proof.
intros D start At Lex Here Rows Call Order Fit.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdQx entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcHb init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Yvh _ _ _ _ Mark)) (Yvh _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo3 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcHd start u M(Yae _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Handle:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YFn head mark).
{ apply(Ycfk head mark(YcJk u mark Owned));exact(YcgA head mark Owned). }
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals entry)key).
{ intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory entry a).
{ intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia. }
destruct(Ycg3 entry head mark arr n Call Keys Old)as(Ar&Count&V).
pose proof Call as(_&_&_&Bound&Space&_).
assert(Inv:=YdRp start head caller mark arr n M(Yae _ _ _ D)Rows(Yn _ _ _ _ _ _ At Head)Handle Typed Ar Count Bound Space V Order Loop).
split;[unfold Ya;rewrite(Ybi(strlit "m")Yu4 eq_refl _ _ _ Loop Logic.I);exact Handle|exact Inv].
Qed.
End QQx.
Module QPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaem Qaep Qcl Qaf Qao QG SiteTracker QJ Qax QN QT Qd0.
Open Scope N_scope.
Local Definition builder_shape(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _)=>bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "mpt_new")|_=>false end.
Local Definition builder_named(f:funname):bool:=bool_decide(f=strlit "build_mpt_indexed").
Local Example origin_checks:forallb(YqQ builder_shape builder_named)(functions guestAst)=true/\
forallb(YaG(YhY builder_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY builder_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qeq Qaet QgL QeV Qae QcE QgD Qad QU.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Definition wd:=Var Global(strlit "wd_rlp_slices"):exp 64.
Local Definition payload_word k:=panLang.Load One(increment(strlit "pl")(n2w k)).
Definition YdRs:list(list(exp 64)):=
[[payload_word 32;payload_word 40;arg "txr"];[wd;arg "nwd";arg "wr"]].
Definition Y1m:list(list(exp 64)):=
[[arg "txs";arg "ntx";arg "txroot"];[arg "rcs";arg "ntx";arg "rroot"];[wd;payload_word 56;arg "wroot"]].
Local Example lists_checked:guest_callers(strlit "build_mpt_indexed")=[strlit "payload_header";strlit "execute_block"] /\
allcalls(strlit "build_mpt_indexed")(Yi guestFn_payload_header)=YdRs/\
allcalls(strlit "build_mpt_indexed")(Yi guestFn_execute_block)=Y1m.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example declarations:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yi guestFn_payload_header,One)) /\
FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi guestFn_execute_block,One)).
Proof. vm_compute;auto. Qed.
Example builder_decl:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)).
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh.
Local Opaque guestAst.
Theorem YdRt {F}(start entry:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->exists body en site caller args ls,reached QG.entry_call start body en/\lreach body en site caller/\YN site(strlit "build_mpt_indexed")args/\
QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One/\entry=set_locals ls(dec_clock caller) /\
((body=Yi guestFn_payload_header/\In args YdRs) \/
(body=Yi guestFn_execute_block/\In args Y1m)).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Yf2 builder_shape(fun _=>false)builder_named D P _ start entry _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YP _ _ C _ _ Path),builder_decl in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YNo _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfF _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yh name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(YfF _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yh in DF.
pose proof(YdQY(functions guestAst)name params pc r(strlit "build_mpt_indexed")args DF A)as M.
change(In name(guest_callers(strlit "build_mpt_indexed")))in M;rewrite(proj1 lists_checked)in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct lists_checked as(_&BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yi guestFn_payload_header)by congruence;subst pc.
left;split;[reflexivity|rewrite<-BA;exact A].
- rewrite S in Decl;assert(T:pc=Yi guestFn_execute_block)by congruence;subst pc.
right;split;[reflexivity|rewrite<-SA;exact A].
Qed.
Definition YdRu {F}(start caller:state 64 F)args:=exists hdr mark arr n out,extra.OPT_MMAP(eval caller)args=Some[ValWord arr;ValWord(n2w n);out] /\
Yo caller mark/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoF caller arr mark n/\
(0<n ->YxL start hdr arr) /\w2n hdr<=w2n mark/\w2n mark<=w2n Yz/\YcA caller hdr.
Theorem YdRv {F}(start caller:state 64 F)args ls:code caller=Yh ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->YdRu start caller args ->YdQz start(set_locals ls(dec_clock caller)).
Proof.
intros C Enter(hdr&mark&arr&n&out&Args&Hp&Bound&Room&Values&Order&Low&Cap&Tab).
destruct(Yo3 caller _ _ _ _ _ _ _ _ _ C builder_decl Enter Args)as(_& ->).
exists hdr,mark,arr,n;split;[|exact(conj Order(conj Low(conj Cap Tab)))].
unfold Y99;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
Qed.
End QPX.
Module Qaf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU SiteTracker QJ Qao Qaa Qeq Qd0 QaNm QaNp QaHM QQ QdS QaO QZ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YdRw {F} p tail(s caller:state 64 F)site name args:lreach(Seq p tail)s site caller ->YN site name args ->allcalls name p=[] ->exists u,evaluate(p,s)=(None,u) /\ lreach tail u site caller.
Proof.
intros Path Call Empty;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Inside|Right]];[contradiction| |exact Right].
pose proof(YfF _ _ _ _ _ _ Inside Call)as Bad;now rewrite Empty in Bad.
Qed.
Definition YdRx(p:prog 64):=forall F(s caller:state 64 F)q args hdr,mapped s ->Ya s(strlit "h")hdr ->8<=w2n hdr ->w2n hdr+248<=dimword 64 ->lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists u,reached p s YcTv u/\lreach YcTv u q caller/\mapped u/\
locals u=locals s/\globals u=globals s/\(forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
Local Lemma YdRy:YdRx YcTv.
Proof. intros F s caller q args hdr M H Low Fit Path Call;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma YdRz x p:allcalls(strlit "build_mpt_indexed")x=[] ->YcTw x ->YdRx p ->YdRx(Seq x p).
Proof.
intros Empty Frame Tail F s caller q args hdr M H Low Fit Path Call.
destruct(YdRw _ _ _ _ _ _ _ Path Call Empty)as(u&Run&Sub).
destruct(Frame F s u hdr(n2w 0)M H Fit Low Run)as(L&G&_).
assert(Hu:Ya u(strlit "h")hdr)by(unfold Ya;rewrite L;exact H).
destruct(Tail F u caller q args hdr(YQ _ _ _ _ Run M)Hu Low Fit Sub Call)as(v&Re&Lex&Mv&Lv&Gv&Words).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,Run]|exact Re]|].
split;[exact Lex|split;[exact Mv|split;[congruence|split;[congruence|]]]].
intros a Below;rewrite Words by exact Below;exact(proj2(proj2(Frame F s u hdr a M H Fit Below Run))).
Qed.
Theorem YdS0:YdRx YcTu.
Proof.
unfold YcTu;cbn[Yf6 Yi guestFn_payload_header body].
repeat first[exact YdRy|apply YdRz;[reflexivity|first[exact YcTx|eapply YcTy;[reflexivity|vm_compute;reflexivity]]|]].
Qed.
End Qaf3.
Module Qaf4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaO Qao QJ SiteTracker Qeq Qaa Qad Qae Qaw Qaf3.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YdS1 {F}(s caller:state 64 F)key tail n hp q args:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->let p:=DecCall key One(strlit "alloc")[panLang.Const(n2w n)]tail in
lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists b,reached p s tail b/\lreach tail b q caller/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
globals b=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w n))) /\
w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz.
Proof.
intros M H Cap Small p Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(r&b&Step&Sub)].
{ unfold p in Here;destruct Here as[Bad _];discriminate. }
assert(At:reached p s r b)by(eapply reached_child;[apply reached_root|apply Yvh,Step]).
unfold p in Step;inversion Step;subst.
match goal with E:entry_call s _ _ ?pc ?ls ?rt|- _=>destruct(Yo3 s _ _ pc ls rt _ _ _[ValWord(n2w n)] (proj1 M)Yew E eq_refl)as(-> & ->)end.
match goal with R:evaluate(_,?en)=(Some(panSem.Return ?val),?z) |- _=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl R)as(ptr&Ptr&Room&Limit& -> &Mem&G);pose proof(YQ _ _ _ _ R M)as Map end.
change(Yo s ptr)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Cap);rewrite w2n_n2w,N.mod_small in Room by exact Small.
eexists;exact(conj At(conj Sub(conj Map(conj eq_refl(conj Mem(conj G(conj Room Limit))))))).
Qed.
End Qaf4.
Module Qaf5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QaO Qao QJ SiteTracker Qeq Qaa Qad Qae Qaw Qaf3.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qaf4 QaNr QaNm QdS Qor QcX QZ Qak Qd0 QRm QY.
Theorem YdS2 {F}(s caller:state 64 F)si pl hp site args:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hp ->8<=w2n hp ->w2n hp<=w2n Yz ->lreach Yf6 s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,reached Yf6 s YcTv u/\lreach YcTv u site caller/\mapped u/\Ya u(strlit "h")hp/\Ya u(strlit "pl")pl/\
globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 248))) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\w2n hp+248<=w2n(Yab hp(n2w 248)) /\w2n(Yab hp(n2w 248))<=w2n Yz.
Proof.
intros M Si Obj Ptr Low Cap Path Here.
change(lreach(Dec(strlit "pl")One(Ykh(strlit "si")0)YcU7)s site caller)in Path.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Sub)];[contradiction|].
destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YKZ _ _ _ _ Read)as(x&X&W).
unfold Ya in X,Si;rewrite Si in X;injection X as<-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Sub)as[(-> &_)|(raw&ReadRaw&Tail)];[contradiction|].
destruct(YdS1(set_var(strlit "raw")raw(set_var(strlit "pl")(ValWord pl)s))caller(strlit "h")YcTu 248 hp site args M Ptr Cap eq_refl Tail Here)as(b&First&R&Mb&L&Mem&G&Room&Fit).
assert(H:Ya b(strlit "h")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(P:Ya b(strlit "pl")pl)by(unfold Ya;rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdS0 F b caller site args hp Mb H Low ltac:(pose proof(w2n_lt(Yab hp(n2w 248)));lia)R Here)as(u&Stores&Lex&Mu&Lu&Gu&Words).
assert(V:exists w,raw=ValWord w)by(exact(Yg4 _ _ _ ReadRaw)).
destruct V as(w& ->).
exists u;split.
{ eapply Yn;[|exact Stores];eapply Yn;[|exact First].
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|reflexivity]]|eapply dec_run;[exact ReadRaw|reflexivity]]. }
split;[exact Lex|split;[exact Mu|]];unfold Ya in*;rewrite Lu,Gu,G.
split;[exact H|split;[exact P|split;[reflexivity|split;[|auto]]]].
intros a Below;rewrite Words,Mem by exact Below;reflexivity.
Qed.
End Qaf5.
Module Qaf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qge Qaf3 Qeq QJ Qao SiteTracker QT QN Qor QdS QU QaO QaHM QaHJ QaL QaN QaEo Qaa QQ Qbc QoM.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YdS3(p:prog 64):=forall F(s caller:state 64 F)h pl q args,mapped s ->Ya s(strlit "h")h ->Ya s(strlit "pl")pl ->w2n h+248<=dimword 64 ->lreach p s q caller ->YN q(strlit "build_mpt_indexed")args ->exists u,reached p s YOP u/\lreach YOP u q caller/\mapped u/\Ya u(strlit "h")h/\Ya u(strlit "pl")pl/\
forall a,w2n a<w2n h ->memory u a=memory s a.
Local Lemma YdS4:YdS3 YOP.
Proof. intros F s caller h pl q args M H P Fit R C;exists s;split;[apply reached_root|auto 8]. Qed.
Local Lemma copy_store addr val off tail:Yyo(strlit "h")addr=Some off ->off<248 ->YdS3 tail ->YdS3(Seq(Store addr val)tail).
Proof.
intros O B Tail F s caller h pl q args M H P Fit R C.
destruct(YdRw _ _ _ _ _ _ _ R C eq_refl)as(u&S&Rest).
pose proof(proj1(Ybl _ _ _ _ S))as L.
assert(Hu:Ya u(strlit "h")h)by(unfold Ya;rewrite L;exact H).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
destruct(Tail F u caller h pl q args(YQ _ _ _ _ S M)Hu Pu Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,S]|exact At]|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo.
exact(proj1(record_store _ 248 addr val off O B F s u None h a M H Fit Lo S)).
Qed.
Local Lemma YdS5 k sh xs tail:k<>strlit "h" ->k<>strlit "pl" ->YdS3 tail ->YdS3(DecCall k sh(strlit "alloc")xs tail).
Proof.
intros D E Tail F s caller h pl q args M H P Fit R C.
destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&b&Step&Rest)];[destruct C as[Bad _];discriminate|].
assert(Atb:reached(DecCall k sh(strlit "alloc")xs tail)s t b)by(eapply reached_child;[apply reached_root|apply Yvh,Step]).
inversion Step;subst.
match goal with Enter:entry_call _ _ _ _ _ _,Run:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&Look&_);rename Run into Call end.
rewrite(proj1 M)in Look.
pose proof(Ybn4 _ _ _ _(dec_clock s)_ _ Look(proj1 M)Call)as Same.
lazymatch type of Rest with lreach _ ?u _ _=>set(b:=u)in*end.
assert(Hb:Ya b(strlit "h")h)by(apply Yat;assumption).
assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;assumption).
destruct(Tail F b caller h pl q args(YQ _ _ _ _ Call M)Hb Pb Fit Rest C)as(v&At&Lex&Mv&Hv&Pv&Keep).
exists v;split;[exact(Yn _ _ _ _ _ _ Atb At)|];repeat first[assumption|split];intros a Lo;rewrite Keep by exact Lo;unfold b;cbn[set_var set_locals memory];now rewrite Same.
Qed.
Theorem YdS6:YdS3 YcTs.
Proof.
unfold YcTs,byte_tail,marked_tail;cbn[prefix_target Yb8v Yf6 Yi guestFn_payload_header body].
repeat first[exact YdS4|eapply copy_store;[reflexivity|vm_compute;reflexivity|]|apply YdS5;[discriminate|discriminate|]].
Qed.
End Qaf6.
Module Qaf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf6 QaNn Qaf3 Qge QdS Qc5 Q4g Qbb QaZ Qcd QRm QaO QQ QT QN QU QJ Qao SiteTracker Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdS7 {F}(s caller:state 64 F)q args hdr pl tmp oh st pad frontier:mapped s ->Ya s(strlit "h")hdr ->Ya s(strlit "pl")pl ->Ya s(strlit "tmp")tmp ->Ya s(strlit "oh")oh ->Yb5 s st pad frontier ->w2n hdr+248<=dimword 64 ->w2n hdr<=w2n tmp ->w2n hdr<=w2n oh ->w2n oh+32<=dimword 64 ->lreach(Seq Yb8w byte_tail)s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached(Seq Yb8w byte_tail)s YOP pre/\lreach YOP pre q caller/\mapped pre/\
Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\
forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M H P Tmp Out(St&Pad&As&Ap&Bst&Bp)Fit Bt Bo Of Path C.
destruct(YdRw _ _ _ _ _ _ _ Path C eq_refl)as(b&Byte&More).
destruct(YEV(loc "tmp") (panLang.Const(n2w 192))s b tmp(w2n tmp)1 Tmp ltac:(lia)Byte)as(LocB&GlB&ByteMem).
rewrite ommers_hash_site in More;destruct(YdRw _ _ _ _ _ _ _ More C eq_refl)as(c&Hash&Rest).
pose proof(YQ _ _ _ _ Byte M)as Mb;pose proof(YQ _ _ _ _ Hash Mb)as Mc.
assert(O:eval b(loc "oh")=Some(ValWord oh))by(change(FLOOKUP(locals b)(strlit "oh")=Some(ValWord oh));rewrite LocB;exact Out).
pose proof(YhL _ _ _ _ Hash)as LocC.
assert(Hc:Ya c(strlit "h")hdr)by(unfold Ya;rewrite LocC,LocB;exact H).
assert(Pc:Ya c(strlit "pl")pl)by(unfold Ya;rewrite LocC,LocB;exact P).
destruct(YdS6 F c caller hdr pl q args Mc Hc Pc Fit Rest C)as(pre&At&Lex&Mp&Hp&Pp&Mem).
exists pre;split.
- eapply Yn;[|exact At];eapply reached_child;[|apply seq_right_run,Hash].
rewrite<-ommers_hash_site;eapply reached_child;[apply reached_root|apply seq_right_run,Byte].
- split;[exact Lex|split;[exact Mp|split;[exact Hp|split;[exact Pp|]]]].
intros a Low Below;rewrite Mem by lia.
rewrite(Ybmp b c(loc "tmp")(panLang.Const(n2w 1))(loc "oh")st pad oh(n2w 1)a(proj1 Mb)ltac:(rewrite GlB;exact St)ltac:(rewrite GlB;exact Pad)O eq_refl As Ap ltac:(lia)ltac:(lia)ltac:(lia)Of Hash).
apply ByteMem;left;lia.
Qed.
End Qaf7.
Module Qaf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdS8 {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yz ->YcA s hdr ->Yb5 s st pad YG ->lreach Yf6 s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached Yf6 s YOP pre/\lreach YOP pre q caller/\mapped pre/\
Ya pre(strlit "h")hdr/\Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\YcA pre hdr/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdS2 s caller si pl hdr q args M Si Obj Ptr Low Cap Path C)as(u&ToU&Rest&Mu&H&P&G&Old&Room&Fit).
set(oh:=Yab hdr(n2w 248))in*.
assert(Hu:Yo u oh)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YdS1 u caller(strlit "oh")YcU8 32 oh q args Mu Hu Fit eq_refl Rest C)as(d&ToD&Rd&Md&Ld&Memd&Gd&Second&Cap2).
set(tmp:=Yab oh(n2w 32))in*.
assert(Hd:Yo d tmp)by(unfold Yo;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YdS1 d caller(strlit "tmp") (Seq Yb8w byte_tail)8 tmp q args Md Hd Cap2 eq_refl Rd C)as(e&ToE&Re&Me&Le&Meme&Ge&Third&Cap3).
assert(He:Ya e(strlit "h")hdr)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact H).
assert(Pe:Ya e(strlit "pl")pl)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;exact P).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,G,!FLOOKUP_UPDATE;exact Layout).
destruct(YdS7 e caller q args hdr pl tmp oh st pad YG Me He Pe Te Oe Ke
ltac:(pose proof(w2n_lt oh);lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Re C)as(pre&ToPre&Lex&Mp&Hp&Pp&Same).
assert(At:reached Yf6 s YOP pre)by(eapply Yn;[exact ToU|];eapply Yn;[exact ToD|];eapply Yn;[exact ToE|exact ToPre]).
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a)by(intros a Bot Top;rewrite Same,Meme,Memd,Old by assumption;reflexivity).
exists pre;refine(conj At(conj Lex(conj Mp(conj Hp(conj Pp(conj _(conj _ W))))))).
- eapply YcUB;[exact(proj1 M)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact At].
- apply(Yqk s pre hdr hdr Table(N.le_refl _));[| |exact W].
+assert(Key:keeps_key(strlit "bs")Ydm Yf6=true)by(vm_compute;reflexivity).
exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
+rewrite(proj2 M),(proj2 Mp);reflexivity.
Qed.
End Qaf8.
Module Qaf9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qnh QaNs QaN QaL QoM Qc5 Qbc Qaf3 Qeq.
Definition YdS9 p:=forall F(s t:state 64 F)site args hdr,mapped s ->Ya s(strlit "h")hdr ->w2n hdr+248<=dimword 64 ->YaJ(w2n hdr)(globals s) ->lreach p s site t ->YN site(strlit "build_mpt_indexed")args ->exists u,reached p s YcUG u/\lreach YcUG u site t/\
Ya u(strlit "h")hdr/\YaJ(w2n hdr)(globals u) /\
forall a,w2n a+8<=w2n hdr ->memory u a=memory s a.
Lemma YdSA:YdS9 YcUG.
Proof. intros F s t site args hdr M H Fit Floor E C;exists s;split;[apply reached_root|auto 8]. Qed.
Lemma YdSB a v q off:Yyo(strlit "h")a=Some off ->off<248 ->YdS9 q ->YdS9(Seq(panLang.Store a v)q).
Proof.
intros A Small More F s t site args hdr M H Fit Floor E C.
destruct(YdRw _ _ _ _ _ _ _ E C eq_refl)as(z&W&Run).
destruct(Ybl _ _ _ _ W)as(L&G).
destruct(More F z t site args hdr(YQ _ _ _ _ W M)ltac:(unfold Ya;rewrite L;exact H)Fit ltac:(rewrite G;exact Floor)Run C)as(u&At&End&Hu&Credit&Keep).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run,W]|exact At]|split;[exact End|split;[exact Hu|split;[exact Credit|]]]].
intros cell Low;rewrite(Keep cell Low);exact(proj2(proj2(YcTy a v off A Small F s z hdr cell M H Fit Low W))).
Qed.
Lemma YdSC k sh e q:k<>strlit "h" ->YdS9 q ->YdS9(Dec k sh e q).
Proof.
intros Ne More F s t site args hdr M H Fit Floor E C.
destruct(lreach_first _ _ _ _ E)as[(-> &_)|(r&u&Edge&Run)];[contradiction|].
assert(At:reached(Dec k sh e q)s r u)by(eapply reached_child;[apply reached_root|apply Yvh,Edge]).
inversion Edge;subst.
destruct(More F(set_var k val s)t site args hdr M(Yat s k val _ hdr Ne H)Fit Floor Run C)as(z&Site&End&Hz&Credit&Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|auto 8].
Qed.
Lemma YdSD k n q:k<>strlit "h" ->n<dimword 64 ->YdS9 q ->YdS9(DecCall k One(strlit "alloc")[panLang.Const(n2w n)]q).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdS1 s t k q n hp site args M Hp Hi Small E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(Credit:YaJ(w2n hdr)(globals b))by(exists(Yab hp(n2w n));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F b t site args hdr Mb Hb Fit Credit Run C)as(z&Site&End&Hz&Cz&Keep).
exists z;split;[eapply Yn;[exact At|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;rewrite(Keep cell Below),Mem;reflexivity.
Qed.
Lemma YdSE name n q:strlit name<>strlit "h" ->n+32<dimword 64 ->YdS9 q ->YdS9(DecCall(strlit name)One(strlit "alloc")[panLang.Const(n2w n)](Seq(YFt(loc name)(panLang.Const(n2w n)))q)).
Proof.
intros Ne Small More F s t site args hdr M H Fit(hp&Hp&Low&Hi)E C.
destruct(YdS1 s t(strlit name)_ n hp site args M Hp Hi ltac:(lia)E C)as(b&At&Run&Mb&L&Mem&G&Space&Lim).
assert(Hb:Ya b(strlit "h")hdr)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]).
assert(K:Ya b(strlit name)hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(YdRw _ _ _ _ _ _ _ Run C eq_refl)as(z&Clear&Tail).
destruct(YPC b z(loc name)(panLang.Const(n2w n))hp n(proj1 Mb)K eq_refl Small ltac:(pose proof(w2n_lt(Yab hp(n2w n)));lia)Clear)as(Lz&Gz&Same).
assert(Credit:YaJ(w2n hdr)(globals z))by(exists(Yab hp(n2w n));split;[rewrite Gz,G,FLOOKUP_UPDATE;reflexivity|lia]).
destruct(More F z t site args hdr(YQ _ _ _ _ Clear Mb)ltac:(unfold Ya;rewrite Lz;exact Hb)Fit Credit Tail C)as(u&Site&End&Hz&Cz&Keep).
exists u;split;[eapply Yn;[eapply reached_child;[exact At|apply seq_right_run,Clear]|exact Site]|split;[exact End|split;[exact Hz|split;[exact Cz|]]]].
intros cell Below;assert(Enough:w2n cell+8<=w2n hp)by lia;rewrite(Keep cell Below),(Same cell(or_introl Enough)),Mem;reflexivity.
Qed.
Theorem YdSF:YdS9 YOP.
Proof.
unfold YOP,QdS.copy_tail;cbn[marked_tail prefix_target Yf6 Yi guestFn_payload_header body].
repeat first[exact YdSA|eapply YdSB;[reflexivity|vm_compute;reflexivity|]|apply YdSC;[discriminate|]|apply YdSE;[discriminate|vm_compute;reflexivity|]|apply YdSD;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qaf9.
Module QafA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab.
Lemma YdSG {F} k sh name xs tail(s caller:state 64 F)site args:name<>strlit "build_mpt_indexed" ->lreach(DecCall k sh name xs tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists b ls rt val fin,entry_call s name xs b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),fin) /\
shape_of val=sh/\let u:=set_var k val(set_locals(locals s)fin)in reached(DecCall k sh name xs tail)s tail u/\lreach tail u site caller.
Proof.
intros Diff R C;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(p&u&E&Rest)].
{ destruct C as[Bad _];congruence. }
assert(At:reached(DecCall k sh name xs tail)s p u)by(eapply reached_child;[apply reached_root|apply Yvh,E]).
inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|auto]]].
Qed.
Theorem YdSH {F}(s caller:state 64 F)q args hdr si pl st pad:mapped s ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->Yo s hdr ->8<=w2n hdr ->w2n hdr<=w2n Yz ->YcA s hdr ->Yb5 s st pad YG ->lreach Yf6 s q caller ->YN q(strlit "build_mpt_indexed")args ->exists pre,reached Yf6 s indexed_transactions pre/\lreach indexed_transactions pre q caller/\mapped pre/\
Ya pre(strlit "pl")pl/\YaJ(w2n hdr)(globals pre) /\YcA pre hdr/\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a.
Proof.
intros M Si Obj Ptr Low Cap Table Layout Path C.
destruct(YdS8 s caller q args hdr si pl st pad M Si Obj Ptr Low Cap Table Layout Path C)as(m&ToM&Rest&Mm&H&P&Floor&Tm&Old).
destruct(YdSF F m caller q args hdr Mm H
ltac:(change(w2n hdr+248<=18446744073709551616);change(w2n hdr<=2952790016)in Cap;lia)Floor Rest C)as(en&ToEn&Ren&Hen& (base&Hb&Below&Fit) &Kept).
pose proof(path_mapped _ _ _ _ Mm ToEn)as Me.
rewrite header_size_call in Ren.
destruct(YdSG _ _(strlit "block_rlp_length")_ _ _ _ _ _ ltac:(discriminate)Ren C)as(body0&ls&rt&val&fin& (vs&A&Look&_) &Run&Shape&ToGuard&Guard).
assert(Fn:FLOOKUP Yh(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yi guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?st0)=_=>destruct(YcUd st0 fin base _ Me Hb Fit Run)as(Hf&Same)end.
destruct(YdRw _ _ _ _ _ _ _ Guard C eq_refl)as(pre&Pass&Sub).
apply YdOT in Pass as Eq;subst pre.
lazymatch type of Sub with lreach _ ?u _ _=>set(pre:=u)in*end.
assert(Step:reached(Seq reject_size indexed_transactions)pre indexed_transactions pre).
{ destruct(YdRw _ _ _ _ _ _ _ Guard C eq_refl)as(z&Passed&_).
pose proof(YdOT _ _ _ _ _ Passed)as ->;eapply reached_child;[apply reached_root|apply seq_right_run,Passed]. }
assert(At:reached Yf6 s indexed_transactions pre).
{ eapply Yn;[exact ToM|];eapply Yn;[exact ToEn|];rewrite header_size_call.
eapply Yn;[exact ToGuard|exact Step]. }
pose proof(path_mapped _ _ _ _ M At)as Mp.
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory s a).
{ intros a Bot Top;change(memory fin a=memory s a);rewrite Same by lia;change(memory en a=memory s a);rewrite Kept,Old by lia;reflexivity. }
exists pre;refine(conj At(conj Sub(conj Mp(conj(YceL s pre si pl M Si Obj At)(conj _(conj _ W)))))).
- exists base;exact(conj Hf(conj Below Fit)).
- apply(Yqk s pre hdr hdr Table(N.le_refl _));[|rewrite(proj2 M),(proj2 Mp);reflexivity|exact W].
assert(Key:keeps_key(strlit "bs")Ydm Yf6=true)by(vm_compute;reflexivity).
exact(proj2(Yal _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)Key At)).
Qed.
End QafA.
Module QafB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Local Example transaction_args_unique:allcalls(strlit "build_mpt_indexed")YwQ=[ [Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")] ].
Proof. vm_compute;reflexivity. Qed.
Lemma YdSI {F}(pre caller:state 64 F)site:lreach indexed_transactions pre site caller ->YN site(strlit "build_mpt_indexed")YcUh ->caller=pre.
Proof.
intros R C;change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ)pre site caller)in R;destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(u&_&Tail)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_&E)|(p&s&Edge&_)];[exact E|inversion Edge].
- pose proof(YfF _ _ _ _ _ _ Tail C)as In;rewrite transaction_args_unique in In;destruct In as[Impossible|[]];discriminate.
Qed.
Theorem YdSJ {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Yb5 en st pad YG ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->lreach Yf6 en site caller ->YN site(strlit "build_mpt_indexed")YcUh ->entry_call caller(strlit "build_mpt_indexed")YcUh(Yi guestFn_build_mpt_indexed)ls One ->YdRu start caller YcUh.
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs&Args&Look&Tick).
destruct(YdSH en caller site YcUh hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)as(pre&To&Sub&Mp&Pl& (mark&Hp&Grow&Limit) &T&Keep).
pose proof(YdSI pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoF pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YpY in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg0 hdr mark ptr len Grow Range)Nz))). }
change(extra.OPT_MMAP(eval pre)[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Ykh(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Ykh(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg4 _ _ _ X)as(wx& ->);destruct(Yg4 _ _ _ Y)as(wy& ->).
destruct(YKZ _ _ _ _ X)as(px&Px&Ax);destruct(YKZ _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists hdr,mark,arr,n,out;split;[unfold YcUh;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity|].
split;[exact Hp|split;[exact Bound|split;[lia|split;[exact Vpre|split;[intro J;exact(proj2(Ord J))|auto]]]]].
Qed.
End QafB.
Module QafC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaX QaZ1.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yh ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route YcyP Yeo s YxO h ->Ycq1 h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycq6,YcyP in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(Yme _ _ _ _(Ybe _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(Yme _ _ _ _(Ybe _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycq4 entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(Yf7 _(@Yhb F)Y3E eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybi(strlit "si")Y3E eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf.
Theorem YdSK input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->exists hdr si pl arr n,Yo h hdr/\w2n hdr<=w2n Yz/\YcA h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\w2n YG<=w2n pl/\w2n pl+48<=w2n hdr/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoF h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpx input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room& (hp&Hp&Floor&_) &Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
unfold Yo in H;rewrite H in Hp;injection Hp as<-.
destruct(header_binding_scan_data st h pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(Pos&Mem&Gl&Dom&Byte&Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqk st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as<-;lia].
- split;[lia|apply(Ycq5 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
End QafC.
Module QafD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Import SourceSemantics.
Import QafB QafC Qg6 Qcl Qax QfB QaT Qaf QG Qaj Qav Qac.
Local Definition YdSL(f:funname):=bool_decide(f=strlit "payload_header").
Local Definition YdSM(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>YdSL f|_=>false end.
Local Example header_origins:forallb(YqQ YcUC YdSL)(functions guestAst)=true/\
forallb(YaG(YhY YcUC(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY YcUC(fun _=>false))(fun _=>true)QG.entry_call=true/\
YeY YdSM QG.entry_call=[YxO].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdSN {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start Yf6 en ->exists h ls rt,reached QG.entry_call start YxO h/\
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]Yf6 ls rt/\en=set_locals ls(dec_clock h).
Proof.
intros C At;destruct header_origins as(D&Ps&X&Sites).
destruct(Yf2 YcUC(fun _=>false)YdSL D Ps _ start en _ C X eq_refl At eq_refl)as(p&h&R&Edge& [Bad|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate|].
unfold YdSL in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:YdSM p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc4 YdSM _ _ _ _ C R Mark)as Hit;rewrite Sites in Hit;destruct Hit as[<-|[]].
change(strlit "payload_header"=strlit "payload_header" /\[Var Local(strlit "si")]=args)in Call.
destruct Call as[_<-];exists h,ls,rt;auto.
Qed.
Local Opaque guestAst.
Theorem YdSO input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->lreach Yf6 en site caller ->YN site(strlit "build_mpt_indexed")YcUh ->QJ.entry_call caller(strlit "build_mpt_indexed")YcUh(Yi guestFn_build_mpt_indexed)ls One ->YdRu start caller YcUh.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YcUE start en M(Yae _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
eapply(YdSJ start _ caller site hdr si pl Yc9 Yc8 arr n ls);first[exact Me|reflexivity|exact Obj|exact Ptr|exact Cap|exact Table|exact Layout|exact Low|exact Room|exact Arr|exact Count|exact Bound|exact Ord|exact Size|exact Values|exact Lex|exact Site|exact Enter].
Qed.
End QafD.
Module QafE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Import SourceSemantics.
Import QafB QafC Qg6 Qcl Qax QfB QaT Qaf QG Qaj Qav Qac.
Import lemmas.
Import QaRx QaTd QaS8 QaSY QaTe Qg3 QaO Qds Qaf Qay QaTY QaRw Qor.
Local Opaque evaluate Yh guestAst.
Definition Y89:list(exp 64):=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")].
Theorem YdSP {F}(start s caller:state 64 F)site hdr n ls:mapped s ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->eval s(Ykh(strlit "pl")56)=Some(ValWord(n2w n)) ->n<=2^32 ->lreach YwQ s site caller ->YN site(strlit "build_mpt_indexed")Y89 ->QJ.entry_call caller(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One ->YdRu start caller Y89.
Proof.
intros M(base&Hb&Before&Cap)Table Count Bound Path Here(vs&Args&Look&Tick).
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval s(Ykh(strlit "pl")56)=Some v)in V.
rewrite Count in V;injection V as<-.
set(en:=set_var(strlit "nwd")(ValWord(n2w n))s)in*.
destruct(YdRw _ _ _ _ _ _ _ Rest Here eq_refl)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")(n2w n))by reflexivity.
destruct(YccP en u base(n2w n) (proj1 M)Hb N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(hp:=Yab base((n2w n*n2w 16)+n2w 16)%w)in*.
specialize(Room Cap);rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(i& [= <-] &Phase)];[contradiction|].
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
change(lreach(Seq YccR YLz)head site caller)in Phase.
destruct(YdRw _ _ _ _ _ _ _ Phase Here eq_refl)as(b&Loop&B).
assert(Array:FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity).
assert(Hp:Yo head hp)by(unfold head,Yo;cbn[set_var set_locals globals];rewrite Gu,!FLOOKUP_UPDATE;reflexivity).
assert(Nn:Ya head(strlit "nwd")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N).
assert(Mh:mapped head)by exact(YQ _ _ _ _ Alloc M).
assert(Prefix:Ycck head base n 0(w2n hp))by(intros j J;lia).
destruct(YceE head b base hp 0 n Mh Hp Limit ltac:(lia)Array eq_refl Nn ltac:(lia)Bound Prefix Loop)as(top&Ht&TRange&Filled&Keys&Older).
change(lreach(Seq(Call(Some(None,None))(strlit "build_mpt_indexed")Y89)YJ7)b site caller)in B.
destruct(lreach_seq _ _ _ _ _ B)as[(-> &_)|[At|(z&_&Suffix)]];[contradiction| |exact(False_rect _(YfF _ _ _ _ _ _ Suffix Here))].
destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&st&Edge&_)];[|inversion Edge].
assert(Arr:FLOOKUP(globals b)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite Keys by discriminate;exact Array).
assert(Num:Ya b(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybi(strlit "nwd")YccR eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Tab:YcA b hdr).
{ apply(Yqk s b hdr hdr Table(N.le_refl _)).
- rewrite Keys by discriminate;change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- rewrite(proj2(YQ _ _ _ _ Loop Mh)),(proj2 M);reflexivity.
- intros a Bot Fit;rewrite Older by lia;change(memory u a=memory s a);rewrite Mem;reflexivity. }
unfold Y89 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Num in Args.
destruct(FLOOKUP(locals b)(strlit "wr"))as[out|]eqn:Out;[|discriminate].
exists hdr,top,base,n,out;split;[unfold Y89;cbn[extra.OPT_MMAP eval];rewrite Arr,Num,Out;reflexivity|].
split;[exact Ht|split;[exact Bound|split;[lia|split;[|split;[intro J;left;exact Before|split;[lia|split;[lia|exact Tab]]]]]]].
apply(Ycg2 b base top n Filled);[destruct Table as(bs&tab&_&_&Bot&Gap&Fit&_);lia|lia].
Qed.
End QafE.
Module QafF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaX QaZ1.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf QafC QaYm QaYk QZ QaYo QhQ.
Theorem YdSQ input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->YhA start si/\ w2n si+96<=w2n pl/\ exists rows count,YJP h(pl+n2w 48)%w rows count/\w2n count<=2^32/\
w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YxL start hdr(pl+n2w 48)%w.
Proof.
intros D start Site Ptr Si Obj;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycpx input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
unfold Yo in Ptr;rewrite G,Hp in Ptr;injection Ptr as<-.
assert(F:w2n(p+n2w 48)%w=w2n p+48)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[exact Digit|split;[exact W|]];exists rows,cnt;split.
- unfold YJP;rewrite Mem;split;[exact R|rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact N].
- split;[change(2^32)with 4294967296;change(w2n hp<=2952790016)in Limit;lia|].
rewrite F;split;[lia|split;[lia|right;intros x Hx;unfold start in Hx;rewrite Key in Hx;injection Hx as<-;rewrite F;lia]].
Qed.
Theorem YdSR input ctxt s0 k h hdr si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->Yo h hdr ->Ya h(strlit "si")si ->memory h si=Word pl ->exists rows count,YJP h(pl+n2w 48)%w rows count/\w2n count<=2^32/\
w2n YG<=w2n(pl+n2w 48)%w/\w2n(pl+n2w 48)%w+16<=w2n hdr/\YxL start hdr(pl+n2w 48)%w.
Proof. intros D start Site Ptr Si Obj;exact(proj2(proj2(YdSQ input ctxt s0 k h hdr si pl D Site Ptr Si Obj))). Qed.
End QafF.
Module QUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab Qhj Qhl Qg0 QfY QaN QaSH Qaw Qor QfE Qc4 QbL Qmd Qax Qgm.
Definition literal32(sh:shape)(args:list(exp 64)):bool:=match sh,args with One,[panLang.Const z]=>bool_decide(z=n2w 32)|_,_=>false end.
Lemma YdSS sh args:literal32 sh args=true ->sh=One/\args=[panLang.Const(n2w 32)].
Proof.
destruct sh,args as[|a rest];try discriminate;destruct a;try discriminate;destruct rest;try discriminate.
intro E;apply bool_decide_spec in E;subst;auto.
Qed.
Fixpoint reaches_alloc32(mark:prog 64->bool)key(p:prog 64):bool:=if mark p then false else match p with|Dec _ _ _ q|Seq _ q=>reaches_alloc32 mark key q|DecCall k sh f args q=>if(bool_decide(k=key/\f=strlit "alloc") &&literal32 sh args)%bool
then byte_spine_slot mark key q else reaches_alloc32 mark key q|_=>false end.
Lemma YdST {F} mark target(pre:state 64 F)p s root(start:state 64 F)key low:caller_path mark target pre p s ->reaches_alloc32 mark key p=true ->reached root start p s ->mapped start ->
(forall q t,reached root start(DecCall key One(strlit "alloc")[panLang.Const(n2w 32)]q)t ->YaJ low(globals t)) ->exists dst,Ya pre key dst/\low<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros Path;induction Path;intros Test At M Floor;cbn[reaches_alloc32]in Test.
- destruct target;cbn[reaches_alloc32]in Test;rewrite H in Test;discriminate.
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply dec_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply seq_right_run;eassumption]|exact M|exact Floor].
- rewrite H in Test;destruct(_&&_)%bool eqn:B in Test.
+apply andb_true_iff in B as(Name&Lit);apply bool_decide_spec in Name;destruct Name as(-> & ->);apply YdSS in Lit as(-> & ->).
destruct(Floor q s At)as(dst&Hp&Low&Cap).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yo3 s _ _ pc ls rt _ _ _[ValWord(n2w 32)] (proj1 Ms)Yew H0 eq_refl)as(-> & ->).
lazymatch type of H1 with evaluate(_,?en)=_=>destruct(YdU en mid(n2w 32)v(proj1 Ms)eq_refl H1)as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ptr))in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
exists dst;split;[unfold Ya;rewrite(Ycdi _ _ _ _ _ _ Path Test);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
specialize(Room Cap);change(w2n dst+32<=w2n(Yab dst(n2w 32)))in Room;lia.
+eapply IHPath;[exact Test|eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact M|exact Floor].
Qed.
Lemma YdSU {F}(en pre:state 64 F)hdr:mapped en ->Yo en hdr ->w2n hdr<=w2n Yz ->reached Yf6 en Qhg.indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yz.
Proof.
intros M Hp Cap Site;destruct header_trie_single_site as(Closed&Spine).
pose proof(YUs YccI YccL Closed Yf6 Spine en pre _(proj1 M)Site eq_refl)as Path.
assert(Test:reaches_alloc32 YccI(strlit "txr")Yf6=true)by(vm_compute;reflexivity).
apply(YdST _ _ _ _ _ _ en _ _ Path Test(reached_root _ _)M).
intros q t At;destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ynf Yf6 en(w2n hdr) (proj1 M)_ YccG(proj2(proj2 tx_root_steps))Marks Pure _ _ t At eq_refl).
- intros p y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj Hp(conj(N.le_refl _)Cap)).
Qed.
End QUj.
Module QafG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Import SourceSemantics.
Import QafB QafC Qg6 Qcl Qax QfB QaT Qaf QG Qaj Qav Qac QaYw QaYv QaYo QaUc QaTX QaRv Qgs QdA QfZ QaZ QaOS QaRu Qaet QaTe QUj Qai Qah Qda Qay.
Local Opaque evaluate Yh guestAst.
Theorem YdSV input ctxt s0 k pre b hdr dst arr(n:N)mark lower slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start indexed_transactions pre ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")YcUh,pre)=(None,b) ->YaJ(w2n hdr)(globals pre) ->YcA pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yz ->Yo pre mark ->eval pre(Ykh(strlit "pl")32)=Some(ValWord arr) ->eval pre(Ykh(strlit "pl")40)=Some(ValWord(n2w n)) ->
(0<n ->YxL start hdr arr) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoF pre arr mark n ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YxL start hdr slot ->w2n YG<=w2n slot ->w2n slot+16<=w2n hdr ->YJP pre slot first second ->lower<=clock b ->YaJ(w2n hdr)(globals b) /\locals b=locals pre/\YcA b hdr/\YJP b slot first second.
Proof.
intros D start At Call Floor Table Dest Low Fit Hp Ar Count Order Bound Room V Prior Saved SlotOrder Front SlotFit Pair Time;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
split;[exact(YccE pre b YcUh(w2n hdr)C Floor Call)|].
split;[exact(YhL _ _ _ _ Call)|].
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|exact(seq_left_run(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ pre)]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
rewrite Ar,Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(CallFields:Y99 entry mark arr n).
{ split;[exact Hp|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact(conj Bound(conj Room V))]]]. }
split;[exact(Ycfn input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved(Yci9 input ctxt s0 k hdr lower D Prior Saved entry mark arr n Enter CallFields Order)Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia))|].
exact(YcyJ input ctxt s0 k entry mid hdr dst lower rv mark arr n slot first second D Enter Prior Saved CallFields Order SlotOrder Front SlotFit Pair Floor Table O Low ltac:(pose proof(w2n_lt Yz);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QafG.
Module QafH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Import SourceSemantics.
Import QafB QafC Qg6 Qcl Qax QfB QaT Qaf QG Qaj Qav Qac.
Import lemmas.
Import QafE QafF QafG QUj QafD QaYo Qc8 Qch Qai Qay Qda Qor.
Local Opaque evaluate Yh guestAst.
Import Qd0.
Theorem YdSW input ctxt s0 k en caller site hdr si pl arr n rows count ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->YJP en(pl+n2w 48)%w rows count ->w2n count<=2^32 ->w2n YG<=w2n(pl+n2w 48)%w ->w2n(pl+n2w 48)%w+16<=w2n hdr ->YxL start hdr(pl+n2w 48)%w ->lreach Yf6 en site caller ->YN site(strlit "build_mpt_indexed")Y89 ->QJ.entry_call caller(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One ->Ya caller(strlit "nwd")count/\ YdRu start caller Y89.
Proof.
intros D start Sites ToEn Hp Cap Tbl Si Obj Bot Room Arr Num Bound Ord Size Values Pair CountBound Front Fit Order R Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M ToEn)as Me;pose proof(Yae _ _ _ D)as Base.
destruct(YgD start M Base(YgE _(proj1 M)Sites))as[Prior Saved].
destruct(YdSH en caller site Y89 hdr si pl _ _ Me Si Obj Hp ltac:(lia)Cap Tbl(YcUE start en M Base ToEn)R Here)as(pre&To&Sub&Mp&Pl& (mark&Hm&Grow&Limit) &T&Keep).
destruct(YdSU en pre hdr Me Hp Cap To)as(dst&Dest&Low&End).
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")YcUh)YwQ)pre site caller)in Sub.
destruct(lreach_seq _ _ _ _ _ Sub)as[(-> &_)|[Left|(post&Call&Tail)]];[contradiction| |].
{ destruct(lreach_first _ _ _ _ Left)as[(-> &_)|(p&st&Edge&_)];[destruct Here as[_ Bad];discriminate|inversion Edge]. }
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Num|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(Vpre:YoF pre arr mark n).
{ intros j J;destruct(Values j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YpY in*.
destruct(Ord ltac:(lia))as(L&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg0 hdr mark ptr len Grow Range)Nz))). }
assert(P:YJP pre(pl+n2w 48)%w rows count).
{ destruct Pair as[P1 P2];split;[rewrite Keep;[exact P1|exact Front|lia]|rewrite Keep;[exact P2|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]]. }
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&bindings&rt&val&mid&Args&_).
change(extra.OPT_MMAP(eval pre)[Ykh(strlit "pl")32;Ykh(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(Ykh(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(Ykh(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yg4 _ _ _ X)as(wx& ->);destruct(Yg4 _ _ _ Y)as(wy& ->).
destruct(YKZ _ _ _ _ X)as(px&Px&Ax);destruct(YKZ _ _ _ _ Y)as(py&Py&Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as<-;injection Py as<-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as<-;injection Ay as<-.
destruct(YdSV input ctxt s0 k pre post hdr dst arr n mark 0(pl+n2w 48)%w rows count D(Yn _ _ _ _ _ _ ToEn To)Call ltac:(exists mark;auto)T Dest Low End Hm X Y(fun J=>proj2(Ord J))Bound ltac:(lia)Vpre Prior Saved Order Front Fit P(N.le_0_l _))as(Floor&Loc&Tp& [_ Cnt]).
assert(Seen:eval post(Ykh(strlit "pl")56)=Some(ValWord count)).
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(w&Read&_)];[contradiction|].
change(eval post(Ykh(strlit "pl")56)=Some w)in Read.
destruct(Yg4 _ _ _ Read)as(sw& ->);destruct(YKZ _ _ _ _ Read)as(p&Pp&Cell).
unfold Ya in Pp;rewrite Loc,Pl in Pp;injection Pp as<-.
unfold Yj in Cell;rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cnt;change(memory post(pl+n2w 56)%w=panSem.Word count)in Cnt;rewrite Cnt in Cell;injection Cell as<-;exact Read. }
split.
{ destruct(lreach_dec _ _ _ _ _ _ _ Tail)as[(-> &_)|(v&V&Rest)];[contradiction|].
change(eval post(Ykh(strlit "pl")56)=Some v)in V;rewrite Seen in V;injection V as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiR(strlit "nwd")body st site caller eq_refl Rest)end;reflexivity. }
apply(YdSP start post caller site hdr(w2n count)ls(YQ _ _ _ _ Call Mp)Floor Tp);try assumption.
rewrite n2w_w2n;exact Seen.
Qed.
End QafH.
Module QafI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qaf5 Qaf7 Qaf4 Qge QaNm QaNr QdS Qcd QRm Qan QaO QQ QT QN QU QJ Qao SiteTracker Qaa Qae Qad Qgm QcE QaS Qag Qc9 Qa7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Ast.
Import Qaf8 Qhg Qaf9 QaNs QaNx Qam Qaf3 Qeq QcX Qg4 Qab QafA Qgs Qd0 QPX QeV QgD QgL QZ QfW QY.
Import extra.
Import SourceSemantics.
Import QafB QafC Qg6 Qcl Qax QfB QaT Qaf QG Qaj Qav Qac QafD QafE QafH QafF Qch Qaet.
Local Opaque guestAst.
Import QaYo Qcn QhQ QaZ0 Qc8 Qai Qay.
Import lemmas.
Theorem YdSX input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->lreach Yf6 en site caller ->YN site(strlit "build_mpt_indexed")Y89 ->QJ.entry_call caller(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One ->
(exists si pl count(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word count/\
Ya caller(strlit "nwd")count/\w2n count<=2^32/\w2n YG<=w2n(pl+n2w 56)%w/\
w2n(pl+n2w 56)%w+8<=w2n hdr/\YhA start(pl+n2w 56)%w/\
(forall rv fin,evaluate(Yf6,en)=(Some(panSem.Return rv),fin) ->YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word count)) /\YdRu start caller Y89.
Proof.
intros D start Sites At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YcUE start en M(Yae _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdSQ input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(Digit&Gap&rows&count&Pair&CountBound&Front&Fit&Order).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
destruct(YdSW input ctxt s0 k _ caller site hdr si pl arr n rows count ls D Sites At
Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair CountBound Front Fit Order Lex Site Enter)as(Num&Bounds).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Prior Saved].
assert(Eq56:((pl+n2w 48)+n2w 8)%w=(pl+n2w 56)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
split;[|exact Bounds];exists si,pl,count,hdr;split;[reflexivity|split;[exact Obj|split;[rewrite<-Eq56;exact(proj2 Pair)|]]].
split;[exact Num|split;[exact CountBound|split]].
- rewrite<-Eq56,Yq by(pose proof(w2n_lt hdr);lia);lia.
- assert(Off48:w2n(pl+n2w 48)%w=w2n pl+48)by(apply Yq;pose proof(w2n_lt hdr);lia).
pose proof Fit as Numeric;rewrite Off48 in Numeric.
assert(Slot:w2n(pl+n2w 56)%w=w2n pl+56)by(apply Yq;pose proof(w2n_lt hdr);lia).
split;[rewrite Slot;lia|split].
+intros ws W;specialize(Digit ws W);rewrite Slot;lia.
+intros rv fin Whole;split.
*eapply YcqT;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Whole].
*rewrite<-Eq56.
exact(proj2(YcyO input ctxt s0 k _ fin hdr si pl arr n rv 0(pl+n2w 48)%w rows count D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values Pair Front Fit Order Prior Saved Whole(N.le_0_l _))).
Qed.
Theorem YdSY input ctxt s0 k en caller site ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->lreach Yf6 en site caller ->YN site(strlit "build_mpt_indexed")Y89 ->QJ.entry_call caller(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One ->YdRu start caller Y89.
Proof.
intros D start Sites At Lex Here Enter;exact(proj2(YdSX input ctxt s0 k en caller site ls D Sites At Lex Here Enter)).
Qed.
End QafI.
Module QafJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaep Qaeq Qaes QaTV QaTT QgL QgD Qae Qad QcE QG SiteTracker QJ Qao Qaf QT QN QU Qav Qaj Qai Qac Qaem Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yh ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yi guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo3 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Import QQx Qaf2 QPX QafI QafD QafE Qaet QdS Qc8 Qch QQ.
Definition YdSZ {F}(start:state 64 F):=forall en site caller args ls,reached QG.entry_call start(Yi guestFn_execute_block)en ->lreach(Yi guestFn_execute_block)en site caller ->YN site(strlit "build_mpt_indexed")args ->QJ.entry_call caller(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->In args Y1m ->YdRq start(set_locals ls(dec_clock caller)).
Theorem YdSa input ctxt s0 k entry site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdRo start ->YdSZ start ->reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->lreach(Yi guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->exists mark,Ya caller(strlit "m")mark/\YFn caller mark.
Proof.
intros D start Sites Rows Exec At Path Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdRt start entry(proj1 M)At)as(body0&u&q&c&xs&ls&To&Lex&Here&Enter&Eq&Cases).
destruct Cases as[(-> &Args)|(-> &A)].
- assert(Facts:YdRu start c xs).
{ destruct Args as[<-|[<-|[]]].
- exact(YdSO input ctxt s0 k u c q ls D To Lex Here Enter).
- exact(YdSY input ctxt s0 k u c q ls D Sites To Lex Here Enter). }
pose proof(YdRv start c xs ls(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ To)Lex)Enter Facts)as F.
rewrite<-Eq in F;destruct F as(hdr&mark&arr&n&Fields&Order&Low&Cap&Table).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Prior Saved].
exists mark;exact(YdQy input ctxt s0 k entry site caller args hdr mark arr n 0 D At Path Call Prior Saved Fields Order Low Cap Table(N.le_0_l _)).
- pose proof(Exec u q c xs ls To Lex Here Enter A)as F;rewrite<-Eq in F.
destruct F as(mark&arr&n&Fields&Order&Cap);exists mark.
exact(YdRr input ctxt s0 k entry site caller args mark arr n D At Path Call Rows Fields Order Cap).
Qed.
Theorem YdSb input ctxt s0 k fill:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdRo start ->YdSZ start ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)fill ->exists h node,Ya fill(strlit "node")node/\node<>n2w 0/\
(Ycfa fill h node \/exists en site caller args,reached QG.entry_call start(Yi guestFn_compute_state_root)en/\
lreach(Yi guestFn_compute_state_root)en site caller/\YN site(strlit "mpt_root")args/\
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) /\
Yl caller=Yl fill/\memory caller h=panSem.Word node).
Proof.
intros D start Sites Rows Inputs Visit;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdQt start fill C Visit)as(root&h&node&Root&H&Dom&LoadNode&N&Nd&Frame&Typed).
exists h,node;split;[exact Nd|split;[exact N|]].
destruct(YdQv start root C Root)as(body&en&site&caller&args&ls&At&Path&Call&Enter& -> &Cases).
destruct Cases as[(-> & ->)|(-> &Cases)].
- left;apply Typed;destruct(YdSa input ctxt s0 k en site caller _ D Sites Rows Inputs At Path Call)as(mark&Mark&Handle).
pose proof(Yc2 _ _ _ _(YP _ _ C _ _ At)Path)as Code.
pose proof(root_handle_argument caller _ _ ls h Code Enter H)as Bound.
unfold Ya in Bound;rewrite Mark in Bound;injection Bound as<-;exact Handle.
- right;exists en,site,caller,args;refine(conj At(conj Path(conj Call(conj _(conj(eq_sym Frame)LoadNode))))).
pose proof(Yc2 _ _ _ _(YP _ _ C _ _ At)Path)as Code.
destruct Cases as[->| ->];[left|right];split;[reflexivity| |reflexivity|];exact(root_handle_argument caller _ _ ls h Code Enter H).
Qed.
End QafJ.
Module QafK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qael Qaet Qaeu Qaei QG QJ Qao SiteTracker QT QN QU Qac QQ Qav Qaj Qc8 Qch Qai.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qaep Qaex Qaey QBS Qaf0 Q8v QafJ Qaf2.
Theorem YdSc input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->YdRo start ->YdSZ start ->YdRn start ->YdQG QG.entry_call start.
Proof.
intros D start Pairs Row Entries Witness.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgD start M Base(YgE _(proj1 M)Pairs))as[Prior Saved].
apply(YdRi start(proj1 M)).
{ intros fill At;destruct(YdR0 start fill M Base Prior Saved At)as(Map&Arenas&_&Layout).
exact(conj Map(conj Arenas Layout)). }
intros fill At.
destruct(YdSb input ctxt s0 k fill D Pairs Row Entries At)as(h&node&Node&Non& [Typed|(en&site&caller&args&En&Path&Call&Args&Eq&Word)]).
- left;exists h,node;exact(conj Node Typed).
- right;right.
destruct(YdQq start fill(proj1 M)At)as(root&handle&n&_&_&_&_&_&N&_&_&Tag&_&Miss&_&Digest).
unfold Ya in N;rewrite Node in N;injection N as<-.
assert(Same:memory caller=memory fill)by exact(f_equal memory Eq).
destruct(Witness node h en site caller args En Path Call Args Word Non ltac:(now rewrite Same)ltac:(now rewrite Same)ltac:(now rewrite Same))as(hp&live&kinds&Pool&In).
exists node,hp,live,kinds;exact(conj Node(conj Tag(conj(YdRj caller fill hp live kinds Eq Pool)In))).
Qed.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q0v QT Qjd Qav Qaj QqB Qch QQ Qjj QJ Qia Qna Qm6 QN QAJ QXs QG QmX Q0q QmW.
Open Scope N_scope.
Import Qaf1 Qaet.
End QafK.
Module QafL.
Import Base.
Import words.
Import mlstring.
Import string.
Import panSem.
Import QaTh QaTm QaTW QaTV Q6q QPG QU1 QU.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YdSd `{pair_check:DescriptorPairCheck} {F}
(s t:state 64 F)h root ret arr n:Ya s(strlit "m")h ->Ya s(strlit "root")root ->YcgL s h root ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->evaluate(YcHs,s)=(Some(panSem.Return ret),t) ->YFn t h/\Ym1 t arr h n.
Proof.
intros M R Node Values Fit Run.
destruct(YcgM s t h root ret arr n M R Node Values Fit Run)as[Fields Final].
split;[apply Ycfk;[|exact Fields]|exact Final].
apply(path_store_result s t h ret);[|exact Run].
exists root;split;[exact M|split;[exact R|]].
apply(proj2(Y59 s h root)).
destruct Node as(hp&live&kinds&Pool&_&In).
exists hp,live,kinds;exact(conj Pool In).
Qed.
End QafL.
Module QafM.
Import QaTh Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Import QaTg QaTi QaTk QaTW QfD QaTV QeV QaOh QaKp QaTX QaOX Qaf2 QaUb.
Local Opaque guestAst.
Definition YdSe `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall s t h arr n ptr len ret,reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->YFn s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->(YtX h ptr len/\len<>n2w 0) ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->
(exists out key,FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YFn t h/\Ym1 t arr h n.
Theorem YdSf input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
@YdSe YcgC _ start ->YdRo start.
Proof.
intros D start Effect row t h arr n i Seen Hr Typed Ar Count Ix LT Bound Room Values(key&Key&Safe)Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHl _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yiu row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVs start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbE _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgH row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW9 start row Yiu M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n arr)by(exists out,key;rewrite Gl;auto).
destruct(YcgF st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVu st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcY _ _ _ _ Inc)as(val&_& ->).
exact(Effect(set_locals ls(dec_clock st))mid h arr n ptr len v Visit Hin(Ycfk st h Owned Fst)Ptr Len Good Vst Room Ord Call).
Qed.
End QafM.
Module QafN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QaB QU QqT QaTh Qan QaKy QaLq Q0C QfD QaTW Qbw QaN QQ QaUb QafL QaTm Qaf QrF QJ QaY QafM Qzl QaTo QaTp QFB QCh QG QaU1 QaTV QaUX QfT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YdSg `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):=forall(s t:state 64 F)h node vp vl arr count,mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yx4 s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->YXL s h ->memory s h=Word node ->node<>n2w 0 ->(theWord(memory s node)=n2w 2 \/theWord(memory s node)=n2w 3) ->YFn s h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vl ->YtX h vp vl ->Ym1 s arr h count ->w2n arr+16*count<=w2n h ->evaluate(Yx4,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\YcgL t h r/\Ym1 t arr h count.
Theorem YdSh `{pair_check:DescriptorPairCheck} {F}(start s t:state 64 F)h arr n old ptr len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YHP s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->memory s h=Word old ->YXL s h ->YFn s h ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->YtX h ptr len ->len<>n2w 0 ->Ym1 s arr h n ->w2n arr+16*n<=w2n h ->YdSg start ->evaluate(YHP,s)=(None,t) ->exists r,Ya t(strlit "m")h/\Ya t(strlit "root")r/\YcgL t h r/\Ym1 t arr h n.
Proof.
intros M B At H R Cell Paths Typed P L Range Nonzero V Room Internal Run.
destruct(decide(old=n2w 0))as[->|Nz].
{ apply(Ycgz start s t h arr n M B At H R Paths);[exists ptr,len;auto|exact Run]. }
assert(Pos:(n2w 0<+len)%w=true).
{ apply WORD_LO;change(0<w2n len);destruct(N.eq_dec(w2n len)0)as[Eq|Ne];[exfalso;apply Nonzero;rewrite<-(n2w_w2n len),Eq;reflexivity|lia]. }
assert(Ptr:ptr<>n2w 0).
{ intro Eq;subst ptr;destruct(proj2 Range Pos)as(_&Lo&_);change(w2n YG<=0)in Lo;vm_compute in Lo;lia. }
let g:=eval hnf in YHP in lazymatch g with If ?guard _ _=>change(evaluate(If guard YBy Yx4,s)=(None,t))in Run;assert(G:eval s guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite P,L;cbn[ValWord];assert(X:bool_decide(ptr=n2w 0)=false)by(destruct(bool_decide(ptr=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);assert(Y:bool_decide(len=n2w 0)=false)by(destruct(bool_decide(len=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]);rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G))as Visit;rewrite(YnW _ _ _ _ G)in Run.
destruct(decide(theWord(memory s old)=n2w 1))as[Tag|Other].
- exact(Ychz start s t h old ptr len arr n M B Visit H R Paths Cell Nz Tag Typed P L Range V Room Run).
- assert(Tags:theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3).
{ destruct Typed as(hp&r&live&kinds& (_&_&_&_&_&_&_&_&_&_&_&_&Graph&_) & (_&_&Edges) &Stored&Member).
rewrite Cell in Stored;injection Stored as<-;destruct Member as[Z|In];[contradiction|].
pose proof(proj1(Graph old In))as Tag;specialize(Edges old In);destruct(kinds old);cbn[Yn5]in Tag;intuition congruence. }
exact(Internal s t h old ptr len arr n M B Visit H R Paths Cell Nz Tags Typed P L Range V Room Run).
Qed.
Theorem YdSi `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YdSg start ->YdSe start.
Proof.
intros M B Internal s t h arr n ptr len ret At H Typed Ptr Len(Valid&Nz)V Size(out&dst&O&D&OL&DL)E.
pose proof(structural_typed_handle s h Typed)as Own.
destruct(YcHw _ _ _ _ _ _ _ _ E)as(en&last&Edge&Tail& ->).
pose proof(YcJq start s en h M B At H Own Edge)as(Hm&Data).
pose proof(YcgR start s setter_body M B eq_refl At out O)as Sponge.
assert(WS:Ygy out<=w2n arr)by(unfold Ygy;apply N.max_lub;lia).
destruct(YcgP start s en h arr n out M B At H Typed V O WS Size Edge)as(Fields&Ven).
assert(Args:Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")len).
{ destruct(Yma _ _ _ _ _ _ _ _ _ _ setter_binding_path(YP _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_&Read&Rest& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFR en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>destruct(YaD p q st end_ ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Data':YXL(set_var(strlit "root")(ValWord old)en)h).
{ destruct Data as(hpv&o0&d0&root&sec&live&kinds&key&sz&Graph&Pair&More).
exists hpv,o0,d0,root,sec,live,kinds,key,sz;split;[exact Graph|split;[|exact More]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pair. }
assert(HH:Ya(set_var(strlit "root")(ValWord old)en)(strlit "m")h)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm).
assert(RR:Ya(set_var(strlit "root")(ValWord old)en)(strlit "root")old)by reflexivity.
destruct Args as(PtrE&LenE).
set(row:=set_var(strlit "root")(ValWord old)en)in*.
assert(Args':Ya row(strlit "vptr")ptr/\Ya row(strlit "vlen")len)by(unfold row,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct(YdSh start row before h arr n old ptr len M B Site HH RR Cell Data' (Ycfk row h(YcJp row h Data')Fields) (proj1 Args') (proj2 Args')Valid Nz Ven Size Internal Step)as(r&Hafter&Rafter&Node&Vafter).
exact(YdSd before end_ h r ret arr n Hafter Rafter Node Vafter Size Store).
Qed.
End QafN.
Module QafO.
Import Base.
Import words.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QafN QafM Qaf2 QaUZ QaUW QaTh QQ QG QN QU Qaj Qav Qao QaO9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YdSj `{pair_check:DescriptorPairCheck} {F}(start:state 64 F):YdSg start.
Proof.
intros s t h node vp vl arr count M B At H Old Own Cell Nz Tags Typed P L Range Values Room Run.
exact(Yci4 false start s t h node vp vl arr count(n2w 0)M B At H Old Own Cell Nz Tags Typed P L Range Values Room(N.le_0_l _)I(Ychx false start h(n2w 0)arr count M B)Run).
Qed.
Theorem YdSk input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YdRo(set_clock k s0).
Proof.
intros D;apply(YdSf input ctxt s0 k D).
apply YdSi.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- exact(Yae _ _ _ D).
- apply YdSj.
Qed.
End QafO.
Module QafP.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qag QJ QN Qa7 QfB Qmw QaRx.
Definition YW3:=strlit "wd_rlp_slices".
Local Definition YdSl f:=Ydm f&&negb(bool_decide(f=strlit "payload_header")).
Local Example withdrawals_closed:forallb(entry_ok YW3 YdSl)(functions guestAst)=true/\
keeps_key YW3 YdSl YLz=true/\
keeps_key YW3 YdSl(YbCz YxO)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdSm {F}(header last resumed caller:state 64 F)r site:code header=Yh ->code resumed=Yh ->evaluate(YLz,header)=(r,last) ->FLOOKUP(globals resumed)YW3=FLOOKUP(globals last)YW3 ->reached(YbCz YxO)resumed site caller ->FLOOKUP(globals caller)YW3=FLOOKUP(globals header)YW3.
Proof.
intros C C' Run Resume Path. destruct withdrawals_closed as(Closed&Tail&Cont).
rewrite(proj2(Yal _ _ Closed _ _ _ _ C' Cont Path)),Resume.
exact(Yar _ _ Closed(_,header)C Tail _ _ Run).
Qed.
End QafP.
Module QafQ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbi QaZ1 QaT QfB QN QG QaB Qax QafP QaXI Qab Qam QeC QdS Qaf Qf8 Qbj.
Local Definition YdSn(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example header_before_execute:YeY YcyQ QG.entry_call=[YxO] /\
forallb(cut_entry YcyQ YdSn(fun _=>true))(functions guestAst)=true/\
Yfc YcyQ YdSn(fun _=>true)QG.entry_call=true/\
Yfc YcyQ YdSn(fun _=>true)Yoc=false/\
forallb(YaG YdSn YVp)(functions guestAst)=true/\
excludes_site YdSn YVp Yf6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qe8 QfY QaRx Qg0 Qah.
Local Definition YdSo(p:prog 64):=match p with|Seq(Call _ f(Var Global k::_))_=>bool_decide(f=strlit "build_mpt_indexed" /\k=strlit "wd_rlp_slices")
|_=>false end.
Local Definition YdSp f:=YccL f&&negb(bool_decide(f=strlit "execute_block")).
Local Example withdrawals_spine:forallb(YaG YdSo YdSp)(functions guestAst)=true/\
checked_spine YdSo YdSp Yf6=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdSq {F}(en rows caller h fin:state 64 F)ret site:code en=Yh ->reached Yf6 en YLz rows ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))site caller ->FLOOKUP(globals caller)YW3=FLOOKUP(globals rows)YW3.
Proof.
intros C At Run Path. destruct withdrawals_spine as(Closed&Spine).
pose proof(YUs YdSo YdSp Closed Yf6 Spine en rows YLz C At eq_refl)as P.
destruct(evaluate(YLz,rows))as[result last]eqn:E.
destruct(YrC _ _ _ _ _ P _ _ E)as(t&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
unfold Yy in Same;injection Same as Mem G.
eapply(YdSm rows last(set_var(strlit "hdr")ret(set_locals(locals h)fin))caller _ site);[exact(YP _ _ C _ _ At)|exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact E| |exact Path].
change(FLOOKUP(globals fin)YW3=FLOOKUP(globals last)YW3);rewrite G;reflexivity.
Qed.
Import Qyk Qds Qay.
Fixpoint returned_tail(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>returned_tail mark q|Seq a q=>if ordinary_with_bytes a then returned_tail mark q else None|_=>None end.
Lemma YdSr {F} mark p target:returned_tail mark p=Some target ->forall root(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start target u/\ evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Check root start st fin ret Path Run;cbn[returned_tail]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Test in Check end;try solve[injection Check as<-;eauto];try discriminate.
- destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Path Run)as(v&last&_&_&R&E&_).
eapply IHp;eassumption.
- destruct(ordinary_with_bytes p1)eqn:Fall;[|discriminate].
destruct(Qay.Ydv p1 p2 st fin ret(fun x y v E=>YfT p1 Fall x y _ E)Run)as(mid&A&B).
eapply IHp2;[exact Check|eapply reached_child;[exact Path|eapply seq_right_run;exact A]|exact B].
- destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Path Run)as(vs&b&ls&rt&val&z&last&_&_&_&_&R&E&_).
eapply IHp;eassumption.
Qed.
Local Example withdrawals_on_return:returned_tail YdSo Yf6=Some YLz.
Proof. vm_compute;reflexivity. Qed.
Import QbW Qag QQ.
End QafQ.
Module QafR.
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
Import QafP QafQ QaRx QafE QafI QPX QbW QQ Qaj Qav Qaf QJ QG SiteTracker QaN QfY Qch Qay QaB Qda Qg3 Qam QdS Qaa QT QN Qan Qae Qad QeV QgD QcE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YdSs {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall root st,lreach root st p s ->lreach root st target u.
Proof.
induction 1;intros root st Hit;try exact Hit.
all:apply IHcaller_path;eapply lrs;[exact Hit|];econstructor;eassumption.
Qed.
End QafR.
Module QafS.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QoM QgW QaNo QaN Qgs Qgm QdS Qab QfY Qhj Qg0 Qhl QaSa QafQ Qc1 Qeu QcG QeM QaRx QafE Qaj QU.
Local Definition YdSt(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example withdrawal_count_path:prefix_target YdSt[strlit "wr"]YcdZ=Some YwQ/\
YC0 YcdZ=true/\
forallb(YaG YdSt QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdSu {F}(s t rows:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->reached Yf6 s YLz rows ->exists dst arr,Ya rows(strlit "wr")dst/\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yz.
Proof.
intros M H Cap Run Hit;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf6 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ynf Yf6 s(w2n hdr) (proj1 M)_ YcdY Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Yf6(strlit "wr")YcdZ 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct withdrawal_count_path as(WP&Flow&Obs).
destruct(checked_prefix _ _ _ _ WP YcdZ bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(strlit "wr")dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yph YdSt YcdZ bound post YwQ(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct(YceG post last next dst ret(path_mapped _ _ _ _ Mb Path)HpPost W E)as(arr&top&count&u&end_&Pub&Phase&Count&Arr&Nwd&Wr&_&Fits&CapTop&_).
assert(U:u=rows).
{ destruct QafQ.withdrawals_spine as(Cl&Sp).
apply(YccK _ _ Cl Yf6 s u rows YLz Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
subst u;exists dst,arr;split;[exact Wr|split;[exact Arr|unfold next in*;lia]].
Qed.
End QafS.
Module QafT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QU Qch QY.
Import Ast.
Import SourceSemantics.
Import QaYv QgL QT QJ QG Qai QgD Qae QcE QaS Qan QeV QfW QaYo QZ QcX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdSv input ctxt s0 k s t hdr dst lower ret mark arr n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y99 s mark arr n ->(0<n ->YxL start hdr arr) ->
(0<n ->w2n YG<=w2n arr) ->YaJ(w2n hdr)(globals s) ->YcA s hdr ->Ya s(strlit "out")dst ->
(w2n arr+16*n<=w2n dst \/w2n dst+32<=w2n arr) ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YoF t arr mark n.
Proof.
intros D start At Prior Saved Call Order Floor Alloc Tab Out Apart Fit Run Time j J.
pose proof Call as(_&_&_&_&Room&Values).
destruct(Values j J)as(ptr&len&P&L&R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply Yq;pose proof(w2n_lt mark);lia).
assert(Len:(slot+n2w 8)%w=YpY arr j).
{ unfold YpY,slot;rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
assert(Ord:YxL start hdr slot).
{ destruct(Order ltac:(lia))as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]. }
destruct(YcyI input ctxt s0 k s t hdr dst lower ret mark arr n slot ptr len
D At Prior Saved Call Order Ord ltac:(specialize(Floor ltac:(lia));lia)ltac:(lia)
(conj P(eq_ind_r(fun a=>memory s a=Word len)L Len))Alloc Tab Out ltac:(lia)Fit Run Time)as(P2&L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End QafT.
Module QafU.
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
Import QafP QafQ QaRx QafE QafI QPX QbW QQ Qaj Qav Qaf QJ QG SiteTracker QaN QfY Qch Qay QaB Qda Qg3 Qam QdS Qaa QT QN Qan Qae Qad QeV QgD QcE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QafR QafS QafT QafC QafD Qc8 Qe8 QgL Qeq Qab Qd0 QY Qaj Qav QU.
Theorem YdSw input ctxt s0 k en rows ret last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->reached Yf6 en YLz rows ->evaluate(YLz,rows)=(Some(panSem.Return ret),last) ->exists after hdr mark arr n,reached QG.entry_call start YLz rows/\
FLOOKUP(globals rows)YW3=Some(ValWord arr) /\
evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y89,rows)=(None,after) /\
reached QG.entry_call start YJ7 after/\Yo rows mark/\ Ya rows(strlit "nwd")(n2w n) /\ w2n YG<=w2n arr/\ n<=2^32/\w2n arr+16*n<=w2n mark/\YoF after arr mark n/\
(0<n ->YxL start hdr arr) /\YcA rows hdr/\w2n mark<=w2n Yz.
Proof.
intros D start Sites En Hit Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ En)as Ce.
destruct QafQ.withdrawals_spine as(Closed&Spine).
pose proof(YUs _ _ Closed _ Spine en rows YLz Ce Hit eq_refl)as P.
destruct(YrC _ _ _ _ _ P _ _ Run)as(fin&Whole&Same).
destruct(YdSN start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YdSu en fin rows base ret(path_mapped _ _ _ _ M En)BaseEn Cap0 Whole Hit)as(dst&array&Dest&Array&Dlow&Apart&End).
pose proof(YdSs _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y89).
change(evaluate(Seq call YJ7,rows)=(Some(panSem.Return ret),last))in Run.
destruct(YaD call _ rows last ret eq_refl Run)as(mid&Called&_).
destruct(YbE _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yh)by exact(YP _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkH _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YJ7 rows))as CallSite.
destruct(YdSY input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as(hdr&mark&arr&n&out&A&Hp&Bound&Room&Values&Order&Low&Cap&Table).
assert(ArgVals:arr=array/\out=ValWord dst/\ Ya rows(strlit "nwd")(n2w n)).
{ unfold Y89 in A;cbn[OPT_MMAP eval]in A;rewrite Array,Dest in A.
unfold Ya;destruct(FLOOKUP(locals rows)(strlit "nwd"));[injection A;intros;subst;auto|discriminate]. }
destruct ArgVals as[-> [->Nwd]].
pose proof(Yn _ _ _ _ _ _ En Hit)as Rows.
assert(Site:reached QG.entry_call start call rows)by(eapply reached_child;[exact Rows|apply seq_left_run]).
assert(Enter:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)(set_locals ls(dec_clock rows))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=One);exact Entry]. }
assert(B:b=Yi guestFn_build_mpt_indexed/\sh=One).
{ unfold lookup_code in Look;rewrite Cr,builder_decl in Look;destruct(_&&_)%bool;split;congruence. }
destruct B as[-> ->].
destruct(Yo3 rows _ _ _ _ _ _ _ _ _ Cr builder_decl Entry A)as(_&EqLs);subst ls.
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Pr Sv].
assert(Front:w2n YG<=w2n array)by(destruct Tab0 as(bs&tab&_&_&Bot&Gap&Fit&_);lia).
exists mid,hdr,mark,array,n;split;[exact Rows|split;[exact Array|split;[exact Called|]]].
split;[eapply reached_child;[exact Rows|apply seq_right_run;exact Called]|].
split;[exact Hp|];split;[exact Nwd|];split;[exact Front|];split;[exact Bound|split;[exact Room|split;[|auto]]].
subst mid;unfold YoF;cbn[set_locals memory].
eapply(YdSv input ctxt s0 k _ u hdr dst 0 v mark array n D Enter Pr Sv).
- unfold Y99;split;[exact Hp|split;[reflexivity|split;[reflexivity|exact(conj Bound(conj Room Values))]]].
- exact Order.
- auto.
- exists mark;exact(conj Hp(conj Low Cap)).
- exact Table.
- reflexivity.
- right;exact Apart.
- pose proof(w2n_lt Yz);lia.
- exact Body.
- lia.
Qed.
End QafU.
Module QafV.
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
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import list.
Import QaSL Qae QaY QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QcE Qcd QaN ProtectedGlobal Qa2 QRm Qay.
Import QaXB QaSM Q4g QaP QeA QfH.
Theorem YdSx {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YJU s YPc YRC ->Yo s hp ->w2n hp<=w2n Yz ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n dst+32<=dimword 64 ->Yccn s base n(w2n hp) ->w2n YG<=w2n base ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\forall a,YcdP hdr a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Fit Prefix Before E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycdq entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Fit Prefix Run)as(G&W).
exact(conj G W).
Qed.
Theorem YdSy {F}(s t:state 64 F)dst ret:mapped s ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "bh")dst ->w2n dst+32<=dimword 64 ->evaluate(header_final_keccak,s)=(Some(panSem.Return ret),t) ->FLOOKUP(locals s)(strlit "h")=Some ret/\forall a,w2n YG<=w2n a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M(St&Pad&As&Ap&Rs&Rp)Dst Fit E.
destruct(YaD(discard "keccak256" header_keccak_args)_ _ _ _ eq_refl E)as(u&Hash&End).
pose proof(YhL _ _ _ _ Hash)as Lu.
assert(Len:exists n,eval s(Ykh(strlit "pl")72)=Some(ValWord n)).
{ destruct(YbE _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&rv&z&Args&_).
unfold header_keccak_args in Args;cbn[OPT_MMAP]in Args;destruct(eval s(Ykh(strlit "pl")64))in Args;[|discriminate Args].
destruct(eval s(Ykh(strlit "pl")72))as[value|]eqn:V in Args;[|discriminate Args].
destruct(Yg4 s _ _ V)as(w&Eq);exists w;rewrite Eq in V;exact V. }
destruct Len as(n&Len).
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc]in End;rewrite Lu in End.
destruct(FLOOKUP(locals s)(strlit "h"))as[val|]eqn:H in End;[|discriminate End];destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[exact H|intros a Above Apart].
apply(Ybmo s u(Ykh(strlit "pl")64)(Ykh(strlit "pl")72)(loc "bh")_ _ dst n(proj1 M)St Pad Dst Len As Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)Fit Hash(YiE a(memory s a))).
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QafV.
Module QafW.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT Qai QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA QaRu QgW QaRv Qg0 Qgs QfZ Qge QfB QdS QeC QaSX Qg3 QaSb QaV QaSd QaS9.
Definition after_request_encoding:=match YJ7 with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QafV QaSM QaXB QaX8 QaX9 QaSF QAg QAz Qcd QeV QfW QgL QZ Qay QaO.
Theorem YdSz {F}(start s t:state 64 F)mark arr nwd rh bh ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YJ7 s ->YaJ(w2n mark)(globals s) ->w2n YG<=w2n arr ->w2n arr+16*nwd<=w2n mark ->Ya s(strlit "rh")rh ->Ya s(strlit "bh")bh ->w2n rh+32<=w2n arr ->w2n bh+32<=w2n arr ->YoF s arr mark nwd ->evaluate(YJ7,s)=(Some(panSem.Return ret),t) ->YoF t arr mark nwd.
Proof.
intros M0 Base At(base&Hp&Low&Limit)Front Room Rh Bh Rfit Bfit Values E.
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Enter&Call&X&Site&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(Yi guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YceJ en z base val M Hp Limit Call)as(n&top&Bound& -> &Hz&Range&Pref&Keys&Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof(Yn _ _ _ _ _ _ At Site)as Pub.
pose proof(YcqE start u M0 Base Pub)as SG.
pose proof(YcqF start u M0 Base Pub)as Layout.
assert(R:Ya u(strlit "rh")rh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Rh).
assert(B:Ya u(strlit "bh")bh)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bh).
destruct(YaD(discard "compute_requests_hash" header_request_args)header_final_keccak u fin ret eq_refl Tail)as(y&SHA&Kec).
destruct(YdSx u y base top n rh mark(path_mapped _ _ _ _ M0 Pub)SG Hz(proj2 Range)eq_refl R Bound Low(proj1 Range)ltac:(pose proof(w2n_lt arr);lia)Pref ltac:(lia)SHA)as(G&Wsha).
assert(By:Ya y(strlit "bh")bh)by(unfold Ya;rewrite(YhL _ _ _ _ SHA);exact B).
assert(Ly:Yb5 y Yc9 Yc8 YG)by(unfold Yb5;rewrite G;exact Layout).
destruct(YdSy y fin bh ret(YQ _ _ _ _ SHA(path_mapped _ _ _ _ M0 Pub))Ly By ltac:(pose proof(w2n_lt arr);lia)Kec)as(_&Wkeccak).
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory fin a=memory s a).
{ intros a Lo Hi;rewrite Wkeccak by(try right;lia);rewrite Wsha by(first[split;lia|right;lia]);apply Older;lia. }
change(YoF fin arr mark nwd).
intros j J;destruct(Values j J)as(ptr&len&P&L&Rest).
exists ptr,len;split;[rewrite Same;try exact P|split;[rewrite Same;try exact L|exact Rest]];unfold YpY;rewrite Yq by(pose proof(w2n_lt mark);lia);lia.
Qed.
End QafW.
Module QafX.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB.
Import Qge QoM QgW QaNo QaN Qgs Qgm QdS Qab QfY Qhj Qg0 Qhl QaSa QafQ Qc1 Qeu QcG QeM QaRx QafE Qaj QU.
Import QafS QaXD QcA Qd0 QafR SiteTracker.
Local Definition at_count(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "nwd")|_=>false end.
Local Example digest_count_path which:prefix_target at_count[YcqL which] (YcqN which)=Some YwQ/\
YC0(YcqN which)=true/\
forallb(YaG at_count QcG.writer_family)(functions guestAst)=true/\
returned_tail QafQ.YdSo YwQ=Some YLz/\
checked_spine QafQ.YdSo QafQ.YdSp YwQ=true/\
keeps_local(YcqL which)YwQ&&nobind(YcqL which)YwQ=true/\
keeps_local(strlit "wr")YwQ&&nobind(strlit "wr")YwQ=true.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Theorem YdT0 {F} which(s t rows:state 64 F)hdr ret:mapped s ->Yo s hdr ->w2n hdr<=w2n Yz ->evaluate(Yf6,s)=(Some(panSem.Return ret),t) ->reached Yf6 s YLz rows ->exists dst arr,Ya rows(YcqL which)dst/\
FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr) /\
w2n hdr<=w2n dst/\ w2n dst+32<=w2n arr/\ w2n arr<=w2n Yz.
Proof.
intros M H Cap Run Hit;destruct(digest_steps which)as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb90 _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached Yf6 s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Ynf Yf6 s(w2n hdr) (proj1 M)_(YcqM which)Closed Marks Pure _ _ entry At ltac:(destruct which;reflexivity)).
- intros q y args Visit Here;pose proof(YaU _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcU0 s entry z Yf6(YcqL which) (YcqN which)32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&Globals&Room&Limit&Tail).
destruct(digest_count_path which)as(WP&Flow&Obs&RP&Sp0&Keep&KeepWr).
destruct(checked_prefix _ _ _ _ WP(YcqN which)bound bound fin ret(reached_root _ _)Tail)as(post&last&Path&Slots&E).
assert(W:Ya post(YcqL which)dst)by(unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;destruct which;reflexivity).
set(next:=Yab dst(n2w 32)).
assert(Hp:Yo bound next)by(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
pose proof(Yph at_count(YcqN which)bound post YwQ(w2n next)Obs(proj1 Mb)Flow(ex_intro _ next(conj Hp(conj(N.le_refl _)Limit)))Path eq_refl)as HpPost.
destruct QafQ.withdrawals_spine as(Cl&Sp).
assert(Unique:forall u,reached YwQ post YLz u ->u=rows).
{ intros u Pub;apply(YccK _ _ Cl Yf6 s u rows YLz Sp(proj1 M)eq_refl);
[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Pub))|exact Hit]. }
destruct(YdSr _ _ _ RP _ post post last ret(reached_root _ _)E)as(again&fin2&Pub&_).
pose proof(YUs _ _ Cl YwQ Sp0 post again YLz(proj1(path_mapped _ _ _ _ Mb Path))Pub eq_refl)as P.
pose proof(YdSs _ _ _ _ _ P _ _(lr0 _ _))as Lex.
pose proof(YiR _ _ _ _ _ Keep Lex)as KeyEq.
pose proof(YiR _ _ _ _ _ KeepWr Lex)as WrEq.
pose proof(Unique again Pub)as U1;subst again.
destruct(YdSu s t rows hdr ret M H Cap Run Hit)as(wd&arr&Wr&Arr&Dlow&Apart&End).
assert(Wpost:Ya post(strlit "wr")wd)by(unfold Ya in*;rewrite<-WrEq;exact Wr).
destruct(YceG post last next wd ret(path_mapped _ _ _ _ Mb Path)HpPost Wpost E)as(arr2&top&count&u&end_&Pub2&_&_&Arr2&_&_&_&Fits&_).
pose proof(Unique u Pub2)as U2;subst u;rewrite Arr in Arr2;injection Arr2 as<-.
exists dst,arr;split;[unfold Ya;rewrite KeyEq;exact W|split;[exact Arr|unfold next in*;lia]].
Qed.
End QafX.
Module QafY.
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
Import QafP QafQ QaRx QafE QafI QPX QbW QQ Qaj Qav Qaf QJ QG SiteTracker QaN QfY Qch Qay QaB Qda Qg3 Qam QdS Qaa QT QN Qan Qae Qad QeV QgD QcE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QafR Qe8 Qab Qd0 Qeq QY QU QaS QhQ.
Definition YdT1 {F}(start en fin:state 64 F)(n:N):=exists si pl(hdr:word 64),Ya en(strlit "si")si/\memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\
w2n YG<=w2n(pl+n2w 56)%w/\w2n(pl+n2w 56)%w+8<=w2n hdr/\YhA start(pl+n2w 56)%w/\
YaJ(w2n hdr)(globals fin) /\memory fin(pl+n2w 56)%w=Word(n2w n).
Theorem YdT2 input ctxt s0 k en fin ret rows after n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->reached Yf6 en YLz rows ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->evaluate(panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y89,rows)=(None,after) ->Ya rows(strlit "nwd")(n2w n) ->YdT1 start en fin n.
Proof.
intros D start Sites En Hit Whole Called Num.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ En)as Ce.
destruct QafQ.withdrawals_spine as(Closed&Spine).
pose proof(YUs _ _ Closed _ Spine en rows YLz Ce Hit eq_refl)as P.
pose proof(YdSs _ _ _ _ _ P _ _(lr0 _ _))as Lex.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y89).
destruct(YbE _ _ _ _ _ Called Logic.I)as(vs&b&ls&sh&v&u&Args&Look&Body&_&Mid).
assert(Cr:code rows=Yh)by exact(YP _ _ Ce _ _ Hit).
assert(Entry:QJ.entry_call rows(strlit "build_mpt_indexed")Y89(Yi guestFn_build_mpt_indexed)ls One).
{ exists vs;split;[exact Args|split;[|exact(YkH _ _ _ _ Called)]].
unfold lookup_code in Look|-*;rewrite Cr,builder_decl in Look|-*;destruct(_&&_)%bool;congruence. }
pose proof(lrs _ _ _ _ _ _ Lex(l_seql call YJ7 rows))as CallSite.
destruct(YdSX input ctxt s0 k en rows call ls D Sites En CallSite ltac:(split;reflexivity)Entry)as[(si&pl&count&hdr&Si&Obj&Original&Nwd&_&Front&Room&Digit&Kept)_].
unfold Ya in Num,Nwd;rewrite Num in Nwd;injection Nwd as<-.
exists si,pl,hdr;exact(conj Si(conj Obj(conj Original(conj Front(conj Room(conj Digit(Kept ret fin Whole))))))).
Qed.
End QafY.
Module QafZ.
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
Import QafP QafQ QaRx QafE QafI QPX QbW QQ Qaj Qav Qaf QJ QG SiteTracker QaN QfY Qch Qay QaB Qda Qg3 Qam QdS Qaa QT QN Qan Qae Qad QeV QgD QcE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QafR QafS QafT QafD Qc8 Qe8 QgL Qeq Qab Qd0 QY Qaj Qav QU QafU QafW QafX QaXD Qc1 QcG Qc4 QaS QaZ Qcn QbL Qfj Qa7 Qag Qeu Qah Qax QafC QaO.
Local Definition YdT3(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_execution_requests")|_=>false end.
Local Example withdrawals_heap_returns:forallb(YaG YdT3 QcG.writer_family)(functions guestAst)=true/\
YC0 YLz=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QafY.
Theorem YdT4 input ctxt s0 k en fin ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->exists rows arr n hdr mark,reached Yf6 en YLz rows/\
FLOOKUP(globals rows)YW3=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\
(0<n ->YxL start hdr arr) /\YcA rows hdr/\(exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals fin) /\(YoF fin arr mark n/\ YdT1 start en fin n).
Proof.
intros D start Sites En Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdSr _ _ _ QafQ.withdrawals_on_return _ en en fin ret(reached_root _ _)Run)as(rows&last&Hit&E).
destruct(YdSw input ctxt s0 k en rows ret last D Sites En Hit E)as(after&hdr&mark&arr&n&Rows&Addr&Called&After&Hp&Num&Front&Bound&Room&Values&Order&Table&Cap).
destruct QafQ.withdrawals_spine as(Closed&Spine).
pose proof(YUs _ _ Closed _ Spine en rows YLz(proj1 Me)Hit eq_refl)as P.
destruct(YrC _ _ _ _ _ P _ _ E)as(z&Whole&Same);rewrite Run in Whole;injection Whole as<-.
unfold Yy in Same;injection Same as Mem G.
destruct(YdSN start en(proj1 M)En)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(base&si&pl&tx&count&Base&Cap0&Tab0&_).
assert(BaseEn:Yo en base)by(rewrite Eq;exact Base).
destruct(YdT0 true en fin rows base ret Me BaseEn Cap0 Run Hit)as(rh&arr1&R&A1&RhBase&Rlow&_).
destruct(YdT0 false en fin rows base ret Me BaseEn Cap0 Run Hit)as(bh&arr2&B&A2&_&Blow&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr))in Addr;rewrite Addr in A1,A2;injection A1 as<-;injection A2 as<-.
set(call:=panLang.Call(Some(None,None))(strlit "build_mpt_indexed")Y89)in*.
assert(FinHeap:YaJ(w2n mark)(globals fin)).
{ rewrite G;eapply(Yhw YLz rows last(w2n mark)ret(YP _ _(proj1 Me)_ _ Hit));[reflexivity|reflexivity|reflexivity|exists mark;exact(conj Hp(conj(N.le_refl _)Cap))|exact E]. }
change(evaluate(Seq call YJ7,rows)=(Some(panSem.Return ret),last))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Called in E.
assert(Visit:reached YLz rows YJ7 after)by(eapply reached_child;[apply reached_root|eapply seq_right_run;exact Called]).
destruct withdrawals_heap_returns as(Obs&Flow).
pose proof(Yph YdT3 YLz rows after YJ7(w2n mark)Obs(YP _ _(proj1 Me)_ _ Hit)Flow(ex_intro _ mark(conj Hp(conj(N.le_refl _)Cap)))Visit eq_refl)as Floor.
assert(Local:locals after=locals rows)by exact(YhL _ _ _ _ Called).
assert(Rh:Ya after(strlit "rh")rh)by(unfold Ya;rewrite Local;exact R).
assert(Bh:Ya after(strlit "bh")bh)by(unfold Ya;rewrite Local;exact B).
assert(Bs:exists bs,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr).
{ destruct Tab0 as(bs&tab&B0&_&_&Gap&Fit&_).
exists bs;split;[|lia].
rewrite(Yar _ _(proj1 block_pointer_after_init)(Yf6,en)(proj1 Me)eq_refl _ _ Run).
rewrite Eq;exact B0. }
exists rows,arr,n,hdr,mark;split;[exact Hit|split;[exact Addr|split;[exact Num|split;[exact Bound|split;[exact Front|split;[exact Room|split;[exact Cap|split;[exact Order|split;[exact Table|split;[exact Bs|];split;[exact FinHeap|]]]]]]]]]].
split.
2:{ exact(YdT2 input ctxt s0 k en fin ret rows after n D Sites En Hit Run Called Num). }
unfold YoF;rewrite Mem;exact(YdSz start after last mark arr n rh bh ret M(Yae _ _ _ D)After Floor Front Room Rh Bh Rlow Blow Values E).
Qed.
End QafZ.
Module Qafa.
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
Import QaB QeC Qgi QaX Q7Z.
Local Definition YdT5(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "execute_block")|_=>false end.
Local Example outside_constructor:forallb(YaG YdT5 YVp)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdT6(ds:list lexical_edge)(from target:prog 64):=forall F(s sys:state 64 F),code s=Yh ->reached from s Yoc sys ->exists t,follows_route ds from s target t/\reached target t Yoc sys.
Lemma YdT7 ds a b target:YdT5(Seq a b)=false ->excludes_site YdT5 YVp a=true ->YdT6 ds b target ->YdT6(seq_second::ds)(Seq a b)target.
Proof.
intros Off Ex Next F s sys C R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(q&t&Edge&Tail)].
{ assert(M:YdT5 Yoc=true)by reflexivity;congruence. }
inversion Edge;subst;[pose proof(YaU _ _ outside_constructor _ _ _ _ C Ex Tail);discriminate|].
destruct(Next F _ sys(Yfi _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdT8 ds key sh f args q target:YVp f=true ->YdT6 ds q target ->YdT6(binding_tail::ds)(DecCall key sh f args q)target.
Proof.
intros Allowed Next F s sys C R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(cmd&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ outside_constructor _ _ _ _ _ _ C E Allowed)as No end.
pose proof(YaU _ _ outside_constructor _ _ _ _(Yfi _ _ _ _ C Edge)No Tail);discriminate.
- destruct(Next F _ sys(Yfi _ _ _ _ C Edge)Tail)as(last&Path&Rest).
exists last;split;[eexists;eexists;split;[reflexivity|split;[exact Edge|exact Path]]|exact Rest].
Qed.
Lemma YdT9 p:YdT6[]p p.
Proof. intros F s sys C R;exists s;split;[split;reflexivity|exact R]. Qed.
Theorem YdTA:YdT6 Ycs0 Yp5 YsQ.
Proof. unfold Ycs0;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]|apply YdT8;[reflexivity|]]. Qed.
Theorem YdTB:YdT6 Ycrx YsQ Yna.
Proof. unfold Ycrx;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]|apply YdT8;[reflexivity|]]. Qed.
End Qafa.
Module Qafb.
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
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import Qag Qa7 Qm2 Qaa ProtectedGlobal Qan Qgi QaXX Qg7 QcE Qai QyB QaM QaXd.
Import Qafa QaB.
Theorem YdTC {F}(start s sys:state 64 F)(hdr:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yp5 s ->reached Yp5 s Yoc sys ->YaJ(w2n hdr)(globals s) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->exists t,reached QG.entry_call start YsQ t/\reached Yp5 s YsQ t/\reached YsQ t Yoc sys/\
Y8 t/\YaJ(w2n hdr)(globals t) /\FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si") /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a) .
Proof.
intros M Base At Sys(floor&Ptr&Low&Cap)Prior Saved Cut.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YdTA F s sys(proj1 Ms)Sys)as(t&Path&End).
assert(To:reached Yp5 s YsQ t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(Ycs7 start s lower M Base Prior Saved At ltac:(pose proof(YaE _ _ _ _ Sys);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycs6 start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(Ymc _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yma[seq_second;binding_tail;seq_second;seq_second]Ycs2 _ _ _ _ _ YsQ s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YzZ _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b Yc9 Yc8 YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrz b u(loc "hdr")(loc "bh")next fp sp Yc9 Yc8 YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycs2 Ycs1 YsQ)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf7 _ Ycrt _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
exists t;split;[exact(Yn _ _ _ _ _ _ At To)|split;[exact To|split;[exact End|split]]].
- exists next,fp,sp;split;[unfold YaK;rewrite Gt;exact Pu|exact Om].
- split.
+exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]].
+exact(conj Si Keep).
Qed.
End Qafb.
Module Qafc.
Import Qan Qbw.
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
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import Qag Qa7 Qm2 Qaa ProtectedGlobal Qg7 QcE.
Import Qafa Qgi Qbj Qafb QaB Qf8.
Theorem YdTD {F}(start b sys:state 64 F)(hdr:word 64):mapped start ->reached QG.entry_call start YsQ b ->reached YsQ b Yoc sys ->Y8 b ->YaJ(w2n hdr)(globals b) ->exists s,reached QG.entry_call start Yna s/\reached YsQ b Yna s/\reached Yna s Yoc sys/\
Y8 s/\YaJ(w2n hdr)(globals s) /\FLOOKUP(locals s)(strlit "si")=FLOOKUP(locals b)(strlit "si") /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory s a=memory b a) .
Proof.
intros M V Sys(hp&fp&sp&Ptr&Order) (floor&Hp&Low&High);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M V)as Mb.
destruct(YdTB F b sys(proj1 Mb)Sys)as(s&Steps&End).
assert(To:reached YsQ b Yna s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct count_validation_path as(_&U&Slot&Spine&Pure).
pose proof(Ymc _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yma[seq_second;seq_second;seq_second] (YkG "validate_header")_ _ _ _ _ Yna b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yi guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yaj b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:Ycrm entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycru entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkG "validate_header")Ycry Yna)by(exact(proj2 U)).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf7 no_reads Yhb _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
exists s;split;[exact(Yn _ _ _ _ _ _ V To)|split;[exact To|split;[exact End|split]]].
- exists fin,fp,sp;split;[unfold YaK;rewrite Gl;exact Pf|exact Ofn].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[exact Si|intros;rewrite Mem;apply Cells;lia].
Qed.
Import Qc8 Qch Qav QafD.
Import Qai.
Theorem YdTE {F}(start resumed before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yoc before ->YaJ(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yna v/\reached constructor_tail resumed Yna v/\reached Yna v Yoc before/\
Y8 v/\YaJ(w2n floor)(globals v) /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Pr Sv Cut At Path Heap.
change(reached(Seq Skip Yp5)resumed Yoc before)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
assert(S:reached QG.entry_call start Yp5 resumed)by(eapply reached_child;[exact At|exact Edge]).
destruct(YdTC start resumed before floor lower M Base S Tail Heap Pr Sv Cut)as(b&V&ToB&Next&A&H&_&W).
destruct(YdTD start b before floor M V Next A H)as(v&Valid&ToV&Path' &Av&Hv&_&W').
assert(From:reached constructor_tail resumed Yp5 resumed)by(eapply reached_child;[apply reached_root|exact Edge]).
exists v;split;[exact Valid|];split;[exact(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _ ToB ToV))|split;[exact Path'|split;[exact Av|split;[exact Hv|]]]].
intros a L U;rewrite W',W by assumption;reflexivity.
Qed.
Theorem YdTF {F}(start resumed before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yoc before ->YaJ(w2n floor)(globals resumed) ->exists v,reached QG.entry_call start Yna v/\reached constructor_tail resumed Yna v/\reached Yna v Yoc before/\
Y8 v/\YaJ(w2n floor)(globals v) /\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory v a=memory resumed a).
Proof.
intros M Base Sites At Path Heap.
destruct(YgD start M Base(YgE _(proj1 M)Sites))as[Prior Saved].
exact(YdTE start resumed before floor 0 M Base Prior Saved(N.le_0_l _)At Path Heap).
Qed.
End Qafc.
Module Qafd.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QhG Qhx QcO Qg9 Qay Qafa Qafc QaB Qf8 QaXy Qfj QdK.
Theorem YdTG input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yna v ->reached Yna v Yoc before ->Y8 v ->YaJ(w2n(floor:word 64))(globals v) ->
(exists ws,FLOOKUP(globals v)Yhy=Some(ValWord ws) /\w2n ws+640<=low) ->exists env,reached QG.entry_call start Yow env/\reached Yow env Yoc before/\
YaJ(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next(hp&fp&sp&P&O) (top&Hp&Low&High) (ws&W&Region).
rewrite(proj1 P)in Hp;injection Hp as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycsp start v M(Yae _ _ _ D)Visit)as Sc.
change(reached(Seq YJ2 Yow)v Yoc before)in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaU _ _ Qafa.outside_constructor YJ2 _ _ before(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YJ2,v)=(None,_) |- _=>pose proof E as Normal;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->)end.
assert(Fn:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock v))in*.
assert(At:reached QG.entry_call start Yxn en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Normal)]]. }
destruct(Ycsl en mid floor ws hp fp sp rv Ms P O Low Sc(Ycum start en ws M At W)Body)as(H&Keep).
eexists;split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|split;[exact H|]]].
intros a A S U;apply Keep;lia.
Qed.
Theorem YdTH input ctxt s0 k v before floor low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yna v ->reached Yna v Yoc before ->Y8 v ->YaJ(w2n(floor:word 64))(globals v) ->
(exists bs,FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs) /\w2n bs<=low) ->exists env,reached QG.entry_call start Yow env/\reached Yow env Yoc before/\
YaJ(w2n floor)(globals env) /\
forall a,low<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n floor ->memory env a=memory v a.
Proof.
intros D start Visit Next Arenas Floor(bs&B&Low).
destruct(Ycsi input ctxt s0 k v D Visit)as(bb&ws&Bs&W&Room).
rewrite B in Bs;injection Bs as<-.
eapply(YdTG input ctxt s0 k v before floor low D Visit Next Arenas Floor).
exists ws;split;[exact W|lia].
Qed.
End Qafd.
Module Qafe.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QhG Qhx QcO Qg9 Qay QhJ Qht QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag Qdk QnP Qf4 Qafa Qa7 QeC QgX QaB Qg7 Qafc Qc8 Qch QdK.
Local Example outside_execute_call:forallb(YaG Qafa.YdT5 Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdTI {F}(s t:state 64 F):code s=Yh ->reached Yzb s Yoc t ->s=t.
Proof.
intros C At;destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya2 _ _ _ _ Tail)as[(_&Eq)|(child&child_state&E&Rest)];[congruence|].
inversion E;subst.
match goal with A:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ outside_execute_call _ _ _ _ _ _ C A eq_refl)as No end.
pose proof(YaU _ _ outside_execute_call _ _ _ _(Yfi _ _ _ _ C E)No Rest)as Bad;discriminate Bad.
- pose proof(YaU _ _ outside_execute_call Yauo u Yoc t(Yfi _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
Local Lemma YdTJ:YdT6 YcrB Yow Yzb.
Proof. unfold YcrB;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]]. Qed.
Import Qai.
Theorem YdTK {F}(start s before:state 64 F)(floor:word 64)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start Yow s ->reached Yow s Yoc before ->YaJ(w2n floor)(globals s) ->YaJ(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Prior Saved Cut Site Next(ptr&Ptr&Low&High).
pose proof(YaE _ _ _ _ Next)as Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycuq start s lower M Base Prior Saved Site ltac:(lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YdTJ _ s before(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdJ _ _ _ _ _ Path)as At.
pose proof(YdTI t before(YP _ _(proj1 Ms)_ _ At)Rest)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg).
split.
- rewrite<-(f_equal snd Mg:globals last=globals before);refine(YpQ _(YsP _)_(YbJE _) (before_mark(YkG "execute_block")Yow)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
- intros a Bound;rewrite<-(f_equal fst Mg:memory last=memory before);apply(Ycr5 s last hp fp sp Ms P O Run);lia.
Qed.
Theorem YdTL {F}(start s before:state 64 F)(floor:word 64):mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start Yow s ->reached Yow s Yoc before ->YaJ(w2n floor)(globals s) ->YaJ(w2n floor)(globals before) /\
forall a,w2n a+8<=w2n floor ->memory before a=memory s a.
Proof.
intros M Base Sites Site Next H.
destruct(YgD start M Base(YgE _(proj1 M)Sites))as[Prior Saved].
exact(YdTK start s before floor 0 M Base Prior Saved(N.le_0_l _)Site Next H).
Qed.
End Qafe.
Module Qaff.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaB Qafc Qafd Qafe QQ QG QJ Qch QfB Qf8 Qan QaS Qaj Qav Qaa QhQ QaZ4 QjC QN QT Qfj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdTM input ctxt s0 k resumed before(floor slot:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yoc before ->YhA start slot ->w2n YG<=w2n slot ->w2n slot+8<=w2n floor ->YaJ(w2n floor)(globals resumed) ->memory before slot=memory resumed slot.
Proof.
intros D start Sites At Path Digit Front Fit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTF start resumed before floor M Base Sites At Path Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcyX start v Yna M Base(YGW _ _ D)eq_refl Root)as(ws&HpW&W).
destruct(YdTG input ctxt s0 k v before floor(w2n slot)D Root Next Arenas Floor(ex_intro _ ws(conj W(Digit ws HpW))))as(env&E&Rest&Ae&Words).
destruct(YdTL start env before floor M Base Sites E Rest Ae)as(_&End).
rewrite(End slot Fit),(Words slot(N.le_refl _)Front Fit);apply Earlier;assumption.
Qed.
End Qaff.
Module Qafg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaX QaZ1.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf QafC QaYm QaYk QZ QaYo QhQ QdD.
Lemma YdTN input ctxt s0 k h si pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->Ya h(strlit "si")si ->memory h si=Word pl ->w2n YG<=w2n si/\ w2n si+96<=w2n pl/\YhA start si/\
(forall x,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si).
Proof.
intros D start Site Si Obj;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Site)as(st&Reach&Route).
destruct(Ycpx input ctxt s0 k st D Reach)as(si0&p&fin&key&Si0&Pl&Obj0&Gap&Key&Front&Room&_&_&arr&n&Arr&Num&Bound&_).
destruct(header_binding_scan_data st h p arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)as(_&Mem&G&_&_&Loc).
unfold Ya in Si,Si0;rewrite Loc,Si0 in Si;injection Si as<-.
rewrite Mem,Obj0 in Obj;injection Obj as<-.
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &p' &fin' &bs&Digit&S&P&O&Bot&W&Top& (hp&Hp&Floor&Limit) & (rows&cnt&R&N&_&Small) &_).
unfold Ya in S,P;rewrite Si0 in S;injection S as<-;rewrite Obj0 in O;injection O as<-.
split;[lia|split;[exact W|split;[exact Digit|]]].
intros x X;unfold start in X;rewrite Key in X;injection X as<-;lia.
Qed.
Import QaZ0 QdS QaS QQ Qab Qav Qam QafC QafD Qeq Qcn Qch Qc8 Qai Qay QU.
Import extra.
Theorem YdTO input ctxt s0 k en fin ret si0 pl0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start Yf6 en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->exists(hdr:word 64),YhA start si0/\w2n YG<=w2n si0/\w2n si0+16<=w2n hdr/\
YaJ(w2n hdr)(globals fin) /\memory fin si0=Word pl0.
Proof.
intros D start Sites At Input Payload Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdTN input ctxt s0 k h si pl D To Si Obj)as(Front&Gap&Digit&Keys).
destruct(YgD start M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as[Prior Saved].
exists hdr;split;[exact Digit|split;[exact Front|split;[lia|split]]].
- eapply YcqT;[exact(proj1 Me)|exists hdr;exact(conj Ptr(conj(N.le_refl _)Cap))|exact Run].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YcyO input ctxt s0 k _ fin hdr si pl arr n ret 0 si pl other D At Ptr Cap Table eq_refl Obj Low Room Arr Count Bound Ord Size Values(conj Obj Other)Front ltac:(lia) (or_intror Keys)Prior Saved Run(N.le_0_l _))).
Qed.
Import QafS QaRx QafF QafP.
Theorem YdTP input ctxt s0 k en fin ret rows si0 pl0 arr0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Ya en(strlit "si")si0 ->memory en si0=Word pl0 ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->reached Yf6 en YLz rows ->FLOOKUP(globals rows)YW3=Some(ValWord arr0) ->w2n(pl0+n2w 56)%w+8<=w2n arr0.
Proof.
intros D start At Input Payload Run Hit Array.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdSN start en(proj1 M)At)as(h&bindings&rt&To&Act&Eq).
destruct(YdSK input ctxt s0 k h D To)as(hdr&si&pl&tx&n&Ptr&Cap&Table&Si&Obj&Low&Room&_).
destruct(YdSR input ctxt s0 k h hdr si pl D To Ptr Si Obj)as(wr&count&_&_&_&Fit&_).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ To)Fn Act A)as(_&B);subst en;subst bindings.
change(Some(ValWord si)=Some(ValWord si0))in Input;injection Input as<-.
change(memory h si=Word pl0)in Payload;rewrite Obj in Payload;injection Payload as<-.
destruct(YdSu _ fin rows hdr ret Me Ptr Cap Run Hit)as(dst&a&_&Published&Before&Apart&_).
change(FLOOKUP(globals rows)(strlit "wd_rlp_slices")=Some(ValWord arr0))in Array;rewrite Array in Published;injection Published as<-.
rewrite Yq in Fit by(pose proof(w2n_lt hdr);lia).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
Qed.
End Qafg.
Module Qafh.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qbi QaZ1 QaT QfB QN QG QaB Qax QafP QaXI Qab Qam QeC QdS Qaf Qf8 Qbj.
Import extra.
Import QafQ Qeq.
Theorem YdTQ {F}(start caller:state 64 F):code start=Yh ->reached QG.entry_call start Yoc caller ->exists h en ret fin,reached QG.entry_call start YxO h/\
reached QG.entry_call start Yf6 en/\
evaluate(Yf6,en)=(Some(panSem.Return ret),fin) /\
reached QG.entry_call start constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin)) /\
reached constructor_tail(set_var(strlit "hdr")ret(set_locals(locals h)fin))Yoc caller/\ FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals h)(strlit "si").
Proof.
intros C At. destruct QafQ.header_before_execute as(Unique&Closed&Good&Bad&Outside&Safe).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good Bad At)as(q&h&Mark&H&Path).
pose proof(Yc4 YcyQ _ _ _ _ C H Mark)as Member.
rewrite Unique in Member;destruct Member as[<-|[]].
pose proof(YP _ _ C _ _ H)as Ch.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yoc caller)in Path.
destruct(Ya2 _ _ _ _ Path)as[(BadEq&_)|(q&b&Edge&Tail)];[discriminate BadEq|].
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
pose proof(YaU _ _ Outside Yf6(set_locals ls(dec_clock h))Yoc caller Ch Safe Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Ch Fn L)as ->end.
do 4 eexists;split;[exact H|split;[eapply reached_child;[exact H|eapply bound_run;exact Origin]|split;[eassumption|split;[eapply reached_child;[exact H|exact Edge]|split;[exact Tail|]]]]].
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "si"))as[value|]eqn:Si;[injection Args as<-|discriminate].
assert(A:OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[value])by(cbn[OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h _ _ _ _ _ _ _ _ _ Ch Fn Origin A)as(_& ->);reflexivity.
Qed.
Import Qc5 QU QbW.
Lemma YdTR {F}(s block:state 64 F)si:code s=Yh ->child_run Yoc s YiU block ->Ya s(strlit "si")si ->Ya block(strlit "si")si.
Proof.
intros C Edge Si;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Look&Tick)end.
change(OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[hdr|]eqn:H;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
assert(A:OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some[ValWord si;hdr])by(cbn[OPT_MMAP eval loc];rewrite Si,H;reflexivity).
destruct(Yo3 _ _ _ _ _ _ _ _ _ _ C Fn Origin A)as(_& ->);reflexivity.
Qed.
End Qafh.
Module Qafi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgX Qafa Qbw Qbj Qeq Qafe QeC QJ Qaf Qax QfB QaB QcA QaO Qao Qf8 Qam QN QT QbW Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition YdTS(p:prog 64):=forall F(s caller:state 64 F),code s=Yh ->reached p s Yoc caller ->FLOOKUP(locals caller)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Local Lemma YdTT p q:excludes_site Qafa.YdT5 YVp p=true ->keeps_local(strlit "si")p=true ->YdTS q ->YdTS(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaU _ _ Qafa.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);exact(YeJ _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YdTU key sh f args q:YVp f=true ->key<>strlit "si" ->YdTS q ->YdTS(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ Qafa.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaU _ _ Qafa.outside_constructor _ _ _ _(Yfi _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma input_decl key sh exp q:key<>strlit "si" ->YdTS q ->YdTS(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YdTV:YdTS constructor_tail.
Proof.
assert(Stop:YdTS Yzb)by(intros F s caller C Path;rewrite(YdTI s caller C Path);reflexivity).
repeat first[exact Stop|apply YdTT;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YdTU;[vm_compute;reflexivity|discriminate|]|apply input_decl;[discriminate|]].
Qed.
End Qafi.
Module Qafj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO QaXI QafQ QafZ QafU QafS QG Qch QgD QeV QcE QaS Qan Qae Qaf QfB Qf8 Qaa Qaj Qav QdS QaRx QafP Qmw QafE.
Import SourceSemantics.
Import QafY Qaff Qafg Qafh Qafi.
Lemma YdTW {F}(start en:state 64 F):mapped start ->reached QG.entry_call start YiU en ->exists u,reached QG.entry_call start Yoc u/\child_run Yoc u YiU en.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf2 Ycr6 YlH Ycr7 Decl Parents QG.entry_call start en YiU(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU Ycr8(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr9 p args Actual Good)as(-> & ->).
exists u;exact(conj At Edge).
Qed.
Theorem YdTX input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->reached YiU block site caller ->exists resumed before rows arr n hdr mark,reached QG.entry_call start constructor_tail resumed/\ reached constructor_tail resumed Yoc before/\ reached Yoc before site caller/\
FLOOKUP(globals caller)YW3=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\
reached QG.entry_call start YLz rows/\(0<n ->YxL start hdr arr) /\
YcA rows hdr/\(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) /\YaJ(w2n mark)(globals resumed) /\YoF resumed arr mark n/\ child_run Yoc before YiU block/\
(exists en si pl,reached QG.entry_call start Yf6 en/\Ya en(strlit "si")si/\
memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory before(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Inside.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YdTW start block M At)as(before&A&Edge).
destruct(YdTQ start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ To Edge)Inside)as Rest.
destruct(YdT4 input ctxt s0 k en fin ret D Sites En Whole)as(rows&arr&n&hdr&mark&Hit&Addr&Num&Bound&Front&Room&Cap&Order&Table&Bs&Heap&Values&Payload).
assert(Ptr:FLOOKUP(globals caller)YW3=FLOOKUP(globals rows)YW3)by(exact(YdSq en rows caller h fin ret site(YP _ _(proj1 M)_ _ En)Hit Whole Rest)).
destruct Payload as(si&pl&initial&Si&Obj&Count&FrontCell&Fits&Digit&InitialFloor&FinalCount).
assert(CountBefore:memory before(pl+n2w 56)%w=Word(n2w n)).
{ rewrite(YdTM input ctxt s0 k resumed before initial(pl+n2w 56)%w D Sites Resume To Digit FrontCell Fits InitialFloor);exact FinalCount. }
destruct(YdTO input ctxt s0 k en fin ret si pl D Sites En Si Obj Whole)as(orig&SiDigit&SiFront&SiFit&SiFloor&SiValue).
assert(PtrBefore:memory before si=Word pl).
{ rewrite(YdTM input ctxt s0 k resumed before orig si D Sites Resume To SiDigit SiFront ltac:(lia)SiFloor);exact SiValue. }
assert(SiBefore:Ya before(strlit "si")si).
{ unfold Ya in*;rewrite(YdTV _ resumed before(YP _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;rewrite<-SiCall;exact Si. }
pose proof(YdTR before block si(YP _ _(proj1 M)_ _ A)Edge SiBefore)as SiBlock.
assert(PtrBlock:memory block si=Word pl)by(inversion Edge;subst;exact PtrBefore).
pose proof(YdTP input ctxt s0 k en fin ret rows si pl arr D En Si Obj Whole Hit Addr)as CountRoom.
exists resumed,before,rows,arr,n,hdr,mark;split;[exact Resume|];split;[exact To|].
split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact Inside]|].
split;[rewrite Ptr;exact Addr|];split;[exact Num|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|].
split;[exact(Yn _ _ _ _ _ _ En Hit)|];split;[exact Order|];split;[exact Table|];split;[exact Bs|];split;[exact Heap|];split;[exact Values|];split;[exact Edge|].
exists en,si,pl;repeat first[assumption|split].
Qed.
End Qafj.
Module Qafk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO QaXI QafQ QafZ QafU QafS QG Qch QgD QeV QcE QaS Qan Qae Qaf QfB Qf8 Qaa Qaj Qav QdS QaRx QafP Qmw QafE.
Import SourceSemantics.
Import Qafc Qafd Qafe QcO QfC QeB QZ QwB Qag Qc9 QfW QI3 Qbi QbC Qa7 QaT Qda QFi QdD.
Theorem YdTY input ctxt s0 k resumed before arr(mark:word 64)n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start constructor_tail resumed ->reached constructor_tail resumed Yoc before ->w2n YG<=w2n arr ->w2n arr+16*n<=w2n mark ->(exists bs,FLOOKUP(globals resumed)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n arr) ->YaJ(w2n mark)(globals resumed) ->YoF resumed arr mark n ->
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals before) /\ YoF before arr mark n.
Proof.
intros D start Sites At Path Front Room(bs&B&Low)Alloc Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTF start resumed before mark M Base Sites At Path Alloc)as(v&V&From&Next&Arenas&Av&Wv).
assert(Bv:FLOOKUP(globals v)(strlit "bs")=Some(ValWord bs)).
{ rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)constructor_tail resumed _ v(YP _ _(proj1 M)_ _ At)eq_refl From));exact B. }
destruct(YdTH input ctxt s0 k v before mark(w2n arr)D V Next Arenas Av(ex_intro _ bs(conj Bv Low)))as(env&E&Rest&Ae&We).
destruct(YdTL start env before mark M Base Sites E Rest Ae)as(A&W).
split.
{ intros key K;destruct validation_after_init_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad V)as(q&st&Q&R&T).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)R Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcVA input ctxt s0 k st _ v D R T)as(kk&bb&KR&BR&Order).
fold start in KR;rewrite K in KR;injection KR as<-;rewrite Bv in BR;injection BR as<-;lia. }
split;[exact A|].
assert(Same:forall a,w2n arr<=w2n a ->w2n a+8<=w2n mark ->memory before a=memory resumed a).
{ intros a Lo Hi;rewrite W,We,Wv;auto;lia. }
intros j J;destruct(Rows j J)as(ptr&len&P&L&R);exists ptr,len.
assert(Poff:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yq;pose proof(w2n_lt mark);lia).
assert(Loff:w2n(YpY arr j)=w2n arr+(16*j+8))by(unfold YpY;apply Yq;pose proof(w2n_lt mark);lia).
rewrite !Same by lia;auto.
Qed.
Import Qafj.
Theorem YdTZ input ctxt s0 k block site caller:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->reached YiU block site caller ->exists rows arr n hdr mark,reached QG.entry_call start YLz rows/\
FLOOKUP(globals caller)YW3=Some(ValWord arr) /\
Ya rows(strlit "nwd")(n2w n) /\n<=2^32/\w2n YG<=w2n arr/\
w2n arr+16*n<=w2n mark/\w2n mark<=w2n Yz/\(0<n ->YxL start hdr arr) /\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\ YaJ(w2n mark)(globals block) /\YoF block arr mark n/\
(exists en si pl,reached QG.entry_call start Yf6 en/\Ya en(strlit "si")si/\
memory en si=Word pl/\memory en(pl+n2w 56)%w=Word(n2w n) /\memory block(pl+n2w 56)%w=Word(n2w n) /\Ya block(strlit "si")si/\memory block si=Word pl/\w2n(pl+n2w 56)%w+8<=w2n arr).
Proof.
intros D start Sites At Path.
destruct(YdTX input ctxt s0 k block site caller D Sites At Path)as(resumed&before&rows&arr&n&hdr&mark&A&To&_&Ptr&Count&Bound&Front&Room&Cap&Hit&Order&_&Bs&Alloc&Values&Edge&Source).
destruct(YdTY input ctxt s0 k resumed before arr mark n D Sites A To Front Room Bs Alloc Values)as(Key&Heap&Rows).
exists rows,arr,n,hdr,mark;split;[exact Hit|];split;[exact Ptr|];split;[exact Count|];split;[exact Bound|];split;[exact Front|];split;[exact Room|];split;[exact Cap|];split;[exact Order|].
split;[exact Key|];inversion Edge;subst;exact(conj Heap(conj Rows Source)).
Qed.
End Qafk.
Module Qafl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbT Qhp QaXz Qgz QaP QaS QQ Qak QJ Qaf SiteTracker Qeq Qdd QZ Qae QT QN QU Qaa Qad Qam Qao Qd0 Qaep Qc4 ProtectedGlobal QaG QaL QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YdTa(p:prog 64):=forall F(s caller:state 64 F)target args bo frame,mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->lreach p s target caller ->YN target(strlit "build_mpt_indexed")args ->exists t,reached p s Yww t/\lreach Yww t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Lemma YdTb off val q:off<88 ->YdTa q ->YdTa(Seq(Store(Yfs(strlit "bo")off)val)q).
Proof.
intros O Next F s caller target args bo frame M Bo Floor Below Held Path Here.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&W&Right)]];[contradiction| |].
{ exact(False_rect _(YfF _ _ _ _ _ _ Left Here)). }
destruct(Ybl _ _ _ _ W)as(_&G).
assert(Word:w2n(bo+n2w off)%w=w2n bo+off).
{ destruct Floor as(h&_&Hi&_);apply Yq;pose proof(w2n_lt h);lia. }
assert(Keep:holds frame(memory u)).
{ apply(YbBp frame bo(memory s)(memory u));[|exact Below|exact Held].
intros a A;apply(Yr6 s u(Yfs(strlit "bo")off)val(bo+n2w off)%w(w2n bo)M(YdC s _ bo off Bo));[lia|exact W|lia]. }
destruct(Next F u caller target args bo frame(YQ _ _ _ _ W M)ltac:(rewrite G;exact Bo)ltac:(rewrite G;exact Floor)Below Keep Right Here)as(t&R&Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact W]|exact R]|exact Rest].
Qed.
Lemma YdTc kind key sh args q:YOw kind<>strlit "build_mpt_indexed" ->YdTa q ->YdTa(DecCall key sh(YOw kind)args q).
Proof.
intros Ne Next F s caller target xs bo frame M Bo Floor Below Held Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(a&u&Edge&Tail)].
{ destruct Here as[Eq _];congruence. }
pose proof(Yvh _ _ _ _ Edge)as Step;inversion Edge;subst.
match goal with C:QJ.entry_call _ _ _ _ _ _|- _=>rename C into Call end.
match goal with W:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename W into Run end.
assert(Fits:forall a,cells frame a ->w2n a+8<=w2n bo+88)by(intros addr Cell;specialize(Below addr Cell);lia).
destruct(Ycuu kind _ _ _ _ _ _ _(w2n bo+88)frame M Call Floor Fits Held Run)as(Floor' &Held').
pose proof(Ycuw kind _ _ _ _ _ _ _(proj1 M)Call Run(strlit "bo")(or_introl eq_refl))as B.
pose proof(YQ _ _ _ _ Run M)as Map.
lazymatch type of Tail with lreach _ ?st _ _=>set(resume:=st)in*end.
destruct(Next F resume caller target xs bo frame Map(eq_trans B Bo)Floor' Below Held' Tail Here)as(t&R&Rest).
exists t;split;[eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact R]|exact Rest].
Qed.
Theorem YdTd:YdTa Ysj.
Proof.
assert(Stop:YdTa Yww).
{ intros F s caller target args bo frame M Bo Floor Below Held Path Here;exists s;split;[apply reached_root|auto]. }
repeat first[exact Stop|apply YdTb;[vm_compute;reflexivity|]|apply(YdTc BlockAllocate);[discriminate|]|apply(YdTc BlockList);[discriminate|]].
Qed.
End Qafl.
Module Qafm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbT Qhp QaXz Qgz QaP QaS QQ Qak QJ Qaf SiteTracker Qeq Qdd QZ Qae QT QN QU Qaa Qad Qam Qao Qd0 Qaep Qc4 ProtectedGlobal QaG QaL QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qafl Qab QbW Qaa QG QMC Qcw Qc8 Qch Qai QaXH QaZ8 QhP Qau Qay QcX QaY QaB Qav Qor Qml.
Import SourceSemantics Parameters.
Lemma YdTe {F}(en caller:state 64 F)target args:lreach YiU en target caller ->YN target(strlit "build_mpt_indexed")args ->exists s,reached YiU en Yas s/\lreach Yas s target caller/\
memory s=memory en/\globals s=globals en.
Proof.
intros Path Here.
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q&t&E&Rest)];[contradiction|].
pose proof(Yvh _ _ _ _ E)as First;inversion E;subst.
destruct(lreach_first _ _ _ _ Rest)as[(-> &_)|(q&s&E2&More)];[contradiction|].
pose proof(Yvh _ _ _ _ E2)as Second;inversion E2;subst.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact First]|exact Second]|split;[exact More|split;reflexivity]].
Qed.
Theorem YdTf {F}(start en caller:state 64 F)target args(mark:word 64)frame:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start YiU en ->lreach YiU en target caller ->YN target(strlit "build_mpt_indexed")args ->YaJ(w2n mark)(globals en) ->owned_below frame mark ->holds frame(memory en) ->exists t bo,reached YiU en Yww t/\lreach Yww t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n mark<=w2n bo/\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Floor Below Held.
destruct(YdTe _ _ _ _ Path Here)as(s&Out&Rest&Mem&G).
pose proof(Yn _ _ _ _ _ _ At Out)as Begin.
destruct(YgD _ M Base(YgE _(proj1 M)Sites))as(Stand&Pair).
assert(Arenas:Y8 s).
{ refine(YkO Yh2 start s Yas 0 output_observer_external output_observer_init eq_refl eq_refl _ _ _ M Base Stand Pair eq_refl Begin(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Arenas as(bo&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(a&Alloc&R1)]];[contradiction|exact(False_rect _(YfF _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(u&Clear&R2)]];[contradiction|exact(False_rect _(YfF _ _ _ _ _ _ Left Here))|].
destruct Floor as(h&H&Lo&Cap);rewrite<-G in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycyj s a u mark bo fp sp Ms P O Lo Alloc Clear)as(_&_&Keep).
assert(Fu:holds frame(memory u))by(eapply(YbBp frame mark(memory s));[exact Keep|exact Below|rewrite Mem;exact Held]).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo&Pa&Oa&Space).
pose proof(YQ _ _ _ _ Alloc Ms)as Ma.
assert(Gu:globals u=globals a)by(exact(Ycqv a u bo(proj1 Ma)Bo(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Clear)).
assert(Au:YaJ(w2n bo+88)(globals u))by(rewrite Gu;exists(Yab bo(n2w 88));exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa))))).
destruct(YdTd F u caller target args bo frame(YQ _ _ _ _ Clear Ma)ltac:(rewrite Gu;exact Bo)Au ltac:(intros x X;specialize(Below x X);lia)Fu R2 Here)as(t&R&T&B&Fl&Fh).
exists t,bo;split;[|exact(conj T(conj B(conj Lo(conj Fl Fh))))].
eapply Yn;[exact Out|];eapply Yn;[|exact R];eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Alloc]|eapply seq_right_run;exact Clear].
Qed.
End Qafm.
Module Qafn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbT Qhp QaXz Qgz QaP QaS QQ Qak QJ Qaf SiteTracker Qeq Qdd QZ Qae QT QN QU Qaa Qad Qam Qao Qd0 Qaep Qc4 ProtectedGlobal QaG QaL QY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qb2 QeS Qau Qay Qag QfS Qab QG Qch Qc8 Qai QY QaB Qml.
Import SourceSemantics Parameters.
Theorem YdTg {F}(start s caller:state 64 F)target args bo frame:mapped start ->base_addr start=n2w sourceBase ->YgJ start ->reached QG.entry_call start Yww s ->lreach Yww s target caller ->YN target(strlit "build_mpt_indexed")args ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->YaJ(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->exists t,reached Yww s YaV t/\lreach YaV t target caller/\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\holds frame(memory t).
Proof.
intros M Base Sites At Path Here Bo Floor Below Held.
destruct(YgD _ M Base(YgE _(proj1 M)Sites))as(Prior&Saved).
destruct(YcvD start s 0 M Base Prior Saved At(N.le_0_l _))as(hp&fp&sp&P&O).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Floor as(h&H&Low&High);rewrite(proj1 P)in H;injection H as<-.
rewrite bal_site_shape in Path.
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&R1)]];[contradiction|exact(False_rect _(YfF _ _ _ _ _ _ Left Here))|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Left|(t&Skip&R2)]];[contradiction|exact(False_rect _(YfF _ _ _ _ _ _ Left Here))|].
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Visit:reached Yww s YaV u).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "bal_init")=Some([],(Yi guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcvC entry mid hp rv Ms(proj1 P)(proj1 O)High(proj1(proj2(proj2(proj2(proj2(proj2 O))))))Body)as(buf&stop&Stop&_&Lo&_&Space&_&_&Mem).
assert(Kept:FLOOKUP(globals mid)(strlit "bo")=FLOOKUP(globals s)(strlit "bo")).
{ refine(Yar _ YSd _(Yi guestFn_bal_init,entry) (proj1 Ms)_ _ _ Body);vm_compute;reflexivity. }
eexists;split;[exact Visit|split;[exact R2|split;[exact(eq_trans Kept Bo)|split]]].
- exists stop;split;[exact Stop|lia].
- apply(YbBp frame bo(memory s)(memory mid));[intros a Bound;apply Mem;lia|exact Below|exact Held].
Qed.
End Qafn.
Module QSI.
Import Base Classical.
Import words.
Import panSem.
Import QaP QfD QeV QfW QZ QgL QwB.
Open Scope N_scope.
Definition Y7g(arr h:word 64)(count:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists j,j<count/\(a=(arr+n2w(16*j))%w \/a=YpY arr j);holds:=fun m=>forall j,j<count ->exists ptr len,m(arr+n2w(16*j))%w=Word ptr/\
m(YpY arr j)=Word len/\YtX h ptr len/\len<>n2w 0|}.
intros m next Same Old j J;destruct(Old j J)as(ptr&len&P&L&R).
exists ptr,len;rewrite !Same;[auto|exists j;auto|exists j;auto].
Defined.
Theorem YdTh {F}(s t:state 64 F)arr h i ptr len:w2n arr+16*(i+1)<=w2n h ->YoF s arr h i ->YtX h ptr len ->len<>n2w 0 ->memory t(arr+n2w(16*i))%w=Word ptr ->memory t(YpY arr i)=Word len ->
(forall a,a<>(arr+n2w(16*i))%w ->a<>YpY arr i ->memory t a=memory s a) ->YoF t arr h(i+1).
Proof.
intros Room Old R Nz Ptr Len Keep.
set(written:=fun a=>a=(arr+n2w(16*i))%w \/a=YpY arr i).
assert(W:YvQ written(memory s)(memory t))by(intros a N;apply Keep;unfold written in N;tauto).
assert(Apart:Yin(cells(Y7g arr h i))written).
{ intros a(j&J& [->| ->])[Eq|Eq];apply(f_equal w2n)in Eq;unfold YpY in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt h);lia);lia. }
pose proof(Y3k(Y7g arr h i)written(memory s)(memory t)W Apart Old)as Prior.
intros j J;destruct(N.eq_dec j i)as[->|Ne];[exists ptr,len;auto|apply Prior;lia].
Qed.
End QSI.
Module Qafo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qak Qd0 QcX QdS Qor QY Qc5 Qaa Qaf.
Import lemmas.
Lemma YdTi {F}(en caller:state 64 F)site args si pl:Ya en(strlit "si")si ->memory en si=Word pl ->lreach YiU en site caller ->YN site(strlit "build_mpt_indexed")args ->Ya caller(strlit "pl")pl.
Proof.
intros Si Obj Path Here.
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v&Read&Rest)];[contradiction|].
destruct(Yg4 _ _ _ Read)as(w& ->);destruct(YKZ _ _ _ _ Read)as(x&X&W).
unfold Ya in X;rewrite Si in X;injection X as<-.
unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<-.
unfold Ya;lazymatch type of Rest with lreach ?body ?st _ _=>rewrite(YiR(strlit "pl")body st site caller eq_refl Rest)end;reflexivity.
Qed.
Definition YdTj pl arr mark n:=YbBn(YiE(pl+n2w 56)%w(Word(n2w n))) (Y7g arr mark n).
Theorem YdTk input ctxt s0 k block site caller args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->reached QG.entry_call start YiU block ->lreach YiU block site caller ->YN site(strlit "build_mpt_indexed")args ->exists t bo pl arr n mark,reached YiU block YaV t/\lreach YaV t site caller/\
Ya caller(strlit "pl")pl/\FLOOKUP(globals caller)YW3=Some(ValWord arr) /\
n<=2^32/\w2n(pl+n2w 56)%w+8<=w2n arr/\w2n arr+16*n<=w2n mark/\ w2n mark<=w2n bo/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\YaJ(w2n bo+88)(globals t) /\
owned_below(YdTj pl arr mark n)mark/\ holds(YdTj pl arr mark n)(memory t).
Proof.
intros D start Sites At Path Here.
destruct(YdTZ input ctxt s0 k block site caller D Sites At(Yac _ _ _ _ Path))as(rows&arr&n&hdr&mark&Hit&Ptr&Count&Bound&Front&Room&Cap&Order&Key&Alloc&Values&en&si&pl&_&_&_&_&Cnt&Si&Obj&Fits).
pose proof(YdTi block caller site args si pl Si Obj Path Here)as Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
set(frame:=YdTj pl arr mark n).
assert(Geometry:forall a,cells(Y7g arr mark n)a ->w2n arr<=w2n a/\w2n a+8<=w2n mark).
{ intros a(j&J& [->| ->]);unfold YpY;rewrite Yq by(pose proof(w2n_lt mark);lia);lia. }
assert(Held:holds frame(memory block)).
{ split;[|exact(conj Cnt Values)];intros a Eq Cell;change(a=(pl+n2w 56)%w)in Eq;subst a;specialize(Geometry _ Cell);lia. }
assert(Below:owned_below frame mark).
{ intros a[Eq|Cell];[change(a=(pl+n2w 56)%w)in Eq;subst a;lia|exact(proj2(Geometry _ Cell))]. }
destruct(YdTf start block caller site args mark frame M(Yae _ _ _ D)Sites At Path Here Alloc Below Held)as(mid&bo&Reach&Tail&Bo&Before&Fl&F).
destruct(YdTg start mid caller site args bo frame M(Yae _ _ _ D)Sites(Yn _ _ _ _ _ _ At Reach)Tail Here Bo Fl
ltac:(intros a Cell;specialize(Below a Cell);lia)F)as(t&Next&To&Bt&Ft&V).
exists t,bo,pl,arr,n,mark;split;[exact(Yn _ _ _ _ _ _ Reach Next)|];repeat first[assumption|split].
Qed.
End Qafo.
Module Qafp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qafk Qafm Qafn Qb2 QSI QaP QgD Qae QZ QfW QeV Qhp QafP QaRx Qan QdD Qaa QJ Qao SiteTracker QbW Qch QQ QG QaS Qaj Qav Qam QU Qad QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import extra.
Import Qc1 QcG Qc4 Qeu Qax QRm QPX QgL QfD Qaf Qaa Qeq Qa4 QT Qav Qam.
Local Definition YdTl(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "build_mpt_indexed")|_=>false end.
Local Example frontier_checks:forallb(YaG YdTl writer_family)(functions guestAst)=true/\
YC0 YaV=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdTm {A B}(f:A->option B)x y z a b vs:f x=Some a ->f y=Some b ->OPT_MMAP f[x;y;z]=Some vs ->exists c,OPT_MMAP f[x;y;z]=Some[a;b;c].
Proof. intros X Y;cbn[OPT_MMAP];rewrite X,Y;destruct(f z)as[c|];[intros _;exists c;reflexivity|discriminate]. Qed.
End Qafp.
Module QTc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SiteTracker Qeq Qaep QJ Qao Qaf QN QT QmO QPX Qd0 Qaa.
Fixpoint prefix_before_calls(depth:nat)(name:mlstring)(p:prog 64):option(prog 64):=match depth with|O=>Some p|S n=>match p with|Dec _ _ _ q=>prefix_before_calls n name q|DecCall _ _ f _ q=>if bool_decide(f=name)then None else prefix_before_calls n name q|Seq a b=>match allcalls name a with[]=>prefix_before_calls n name b|_=>None end|_=>None end end.
Lemma YdTn {F} depth name p q(s u:state 64 F)target args:prefix_before_calls depth name p=Some q ->lreach p s target u ->YN target name args ->exists mid,reached p s q mid/\lreach q mid target u.
Proof.
revert p s;induction depth as[|d IH];intros p s Pr Path Here.
- injection Pr as ->;exists s;split;[apply reached_root|exact Path].
- destruct p;cbn[prefix_before_calls]in Pr;try discriminate Pr.
+destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)];[contradiction|].
pose proof(Yvh _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
+lazymatch type of Pr with context[allcalls name ?a]=>destruct(allcalls name a)eqn:No in Pr end;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[contradiction| |].
*pose proof(YfF _ _ _ _ _ _ Left Here)as Bad;rewrite No in Bad;contradiction.
*destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact At].
+destruct(bool_decide _)eqn:N in Pr;[discriminate|].
destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&st&Edge&Rest)].
*destruct Here as[Same _];subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate.
*pose proof(Yvh _ _ _ _ Edge)as Step;inversion Edge;subst.
destruct(IH _ _ Pr Rest Here)as(mid&At&Final);exists mid;split;[|exact Final].
eapply Yn;[eapply reached_child;[apply reached_root|exact Step]|exact At].
Qed.
Example receipt_binding_before_builders:prefix_before_calls 6(strlit "build_mpt_indexed")(Yi guestFn_execute_block)=Some YtQ.
Proof. reflexivity. Qed.
End QTc.
Module Qafq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QmO Qb2 QbW QcV QTc Qao Qeq Qc5 QaZ Qak QN SiteTracker QJ QU QPX.
Open Scope N_scope.
Local Definition binding name:=match find_binding(strlit name)YiU with Some p=>p|None=>Skip end.
Definition tx_root_allocation:=binding "txroot".
Definition YdTo:=binding "rroot".
Definition YBd:=binding "bloom".
Definition withdrawal_root_allocation:=binding "wroot".
Definition YdTp key size next:=DecCall(strlit key)One(strlit "alloc")[Const(n2w size)]next:prog 64.
Definition YdTq args:=discard "build_mpt_indexed" args.
Example final_execution_builder_shapes:tx_root_allocation=YdTp "txroot" 32(Seq(YdTq[loc "txs";loc "ntx";loc "txroot"])YdTo) /\
YdTo=YdTp "rroot" 32(Seq(YdTq[loc "rcs";loc "ntx";loc "rroot"])YBd) /\
YBd=YdTp "bloom" 256(Seq(discard "logs_bloom"[panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]);loc "bloom"])withdrawal_root_allocation).
Proof. repeat split;reflexivity. Qed.
Local Fixpoint tx_allocation_depth(p:prog 64):nat:=match p with DecCall k _ _ _ q=>if decide(k=strlit "txroot")then O else S(tx_allocation_depth q)
|Dec _ _ _ q|Seq _ q=>S(tx_allocation_depth q)|_=>O end.
Import finite_map.
Import extra.
Import Qad QaP Qae Qaf QT Qaw Qd0.
Lemma YdTr {F}(s caller:state 64 F)key size tail site args hp:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->lreach(YdTp key size tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,lreach(YdTp key size tail)s tail u/\lreach tail u site caller/\
Ya u(strlit key)hp/\memory u=memory s/\Yo u(Yab hp(n2w size)) /\
w2n hp+w2n(n2w size:word 64)<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz.
Proof.
intros C Hp Cap Path Here.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w size)]=Some[ValWord(n2w size)])by reflexivity.
assert(Rt:rt=One).
{ destruct Entry as(vs&Ar&L&_);rewrite A in Ar;injection Ar as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate]. }
subst rt.
destruct(Yo3 s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val C eq_refl Run)as(ptr&P&Space&Limit& -> &Mem&G)end.
change(Yo s ptr)in P;unfold Yo in Hp,P;rewrite Hp in P;injection P as<-.
lazymatch type of Rest with lreach _ ?next _ _=>exists next end.
split;[eapply lrs;[apply lr0|eapply l_cont;[exact Entry|exact Run|reflexivity|reflexivity]]|].
split;[exact Rest|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit key=strlit key));congruence|split;[exact Mem|split;[|auto]]]].
unfold Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdTs {F}(s caller:state 64 F)call tail site args:
~In args(allcalls(strlit "build_mpt_indexed")call) ->lreach(Seq call tail)s site caller ->YN site(strlit "build_mpt_indexed")args ->exists u,evaluate(call,s)=(None,u) /\lreach(Seq call tail)s tail u/\lreach tail u site caller.
Proof.
intros Ex Path Here;destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(u&Run&Rest)]].
- contradiction.
- exact(False_rect _(Ex(YfF _ _ _ _ _ _ Left Here))).
- exists u;split;[exact Run|split;[eapply lrs;[apply lr0|apply l_seqr;exact Run]|exact Rest]].
Qed.
Lemma YdTt {F} p(s:state 64 F)q u r v:lreach p s q u ->lreach q u r v ->lreach p s r v.
Proof. intros H R;induction R;[exact H|eapply lrs;eassumption]. Qed.
End Qafq.
Module Qafr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmO QaZ Qc5 QaP Qae Qaf QN QT QJ SiteTracker Qao Qad QU Qd0 Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdTu {F}(s caller:state 64 F)key actual site args next hp frame:let call:=YdTq actual in let tail:=Seq call next in let root:=YdTp key 32 tail in
code s=Yh ->lreach root s site caller ->YN site(strlit "build_mpt_indexed")args ->
~In args(allcalls(strlit "build_mpt_indexed")call) ->Yo s hp ->w2n hp<=w2n Yz ->holds frame(memory s) ->
(forall u z,lreach root s call u ->Ya u(strlit key)hp ->Yo u(Yab hp(n2w 32)) ->w2n hp+32<=w2n(Yab hp(n2w 32)) ->w2n(Yab hp(n2w 32))<=w2n Yz ->holds frame(memory u) ->evaluate(call,u)=(None,z) ->holds frame(memory z) /\Yo z(Yab hp(n2w 32))) ->exists z,lreach root s next z/\lreach next z site caller/\holds frame(memory z) /\
Yo z(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32)) /\w2n(Yab hp(n2w 32))<=w2n Yz.
Proof.
intros call tail root C Path Here Apart Hp Cap Held Preserve.
destruct(YdTr s caller key 32 tail site args hp C Hp Cap Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
destruct(YdTs u caller call next site args Apart Rest Here)as(z&Run&Edge&Fin).
assert(Call:lreach root s call u)by(eapply lrs;[exact Step|apply l_seql]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
destruct(Preserve u z Call Out H Room Limit HeldU Run)as(Kept&Hafter).
exists z;split;[exact(YdTt _ _ _ _ _ _ Step Edge)|auto 8].
Qed.
End Qafr.
Module Qafs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq Qafr QmO QbW QaZ Qc5 QaP Qae Qaf QN QT QJ SiteTracker Qao Qad QU Qd0 Qeq QPX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdTv {F}(block s caller:state 64 F)site args hp frame:code block=Yh ->lreach YiU block tx_root_allocation s ->lreach tx_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->Some args=List.nth_error Y1m 2 ->Yo s hp ->w2n hp<=w2n Yz ->holds frame(memory s) ->
(forall u z key x y dest mark,let actual:=[x;y;Var Local(strlit key)]in(Some actual=List.nth_error Y1m 0 \/Some actual=List.nth_error Y1m 1) ->lreach YiU block(YdTq actual)u ->Ya u(strlit key)dest ->Yo u mark ->w2n hp<=w2n dest ->w2n dest+32<=w2n mark ->w2n mark<=w2n Yz ->holds frame(memory u) ->evaluate(YdTq actual,u)=(None,z) ->holds frame(memory z) /\Yo z mark) ->exists b top,lreach YiU block YBd b/\lreach YBd b site caller/\
Yo b top/\w2n hp+64<=w2n top/\w2n top<=w2n Yz/\holds frame(memory b).
Proof.
intros C Start Trail Here Which Hp Bound Held Preserve.
destruct final_execution_builder_shapes as(Tx&Rc&_).
assert(C0:=Yc2 _ _ _ _ C Start).
rewrite Tx in Start,Trail.
destruct(YdTu s caller "txroot" [loc "txs";loc "ntx";loc "txroot"]site args YdTo hp frame C0 Trail Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hp Bound Held
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[left;reflexivity|exact(YdTt _ _ _ _ _ _ Start P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(r&Step&Rest&Fr&Hr&Grow&Cap).
pose proof(YdTt _ _ _ _ _ _ Start Step)as AtR.
assert(Cr:=Yc2 _ _ _ _ C AtR).
rewrite Rc in AtR,Rest.
destruct(YdTu r caller "rroot" [loc "rcs";loc "ntx";loc "rroot"]site args YBd _ frame Cr Rest Here
ltac:(injection Which as ->;cbn;intros[Eq|[]];discriminate Eq)Hr Cap Fr
ltac:(intros u z P O H Room Limit F0 Run;eapply Preserve;[right;reflexivity|exact(YdTt _ _ _ _ _ _ AtR P)|exact O|exact H|lia|exact Room|exact Limit|exact F0|exact Run]))as(b&StepB&RestB&Fb&Hb&GrowB&CapB).
exists b,(Yab(Yab hp(n2w 32))(n2w 32));split;[exact(YdTt _ _ _ _ _ _ AtR StepB)|];repeat first[assumption|split|lia].
Qed.
End Qafs.
Module Qaft.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qae Qaw QaOJ QgG QaNn QaL QaOK QaOL QH2 Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOP QaOQ QaOR QaOT QRR.
Import QaOU QaDb QnL Qi3 Qdk Qam ProtectedGlobal Qa2.
Import QaST QaTU.
Definition YdTw {F}(s:state 64 F)(hdr:word 64):=exists hp,Yo s hp/\ w2n hdr<=w2n hp/\ w2n hp<=w2n Yz/\
Yb5 s Yc9 Yc8 YG.
Lemma YdTx {F}(s t:state 64 F)hdr:globals t=globals s ->YdTw s hdr ->YdTw t hdr.
Proof. unfold YdTw,Yo,Yb5;intros ->;auto. Qed.
Lemma YdTy {F}(s t:state 64 F)hdr ret:mapped s ->YdTw s hdr ->evaluate(Yi guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YdTw t hdr.
Proof.
intros M(hp&Hp&Low&Fit&St&Pad&A&P&H&H2)E.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(YpQ _(YsP _)_(Yce4 _)_ Yce3 s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|]]].
split;[|split;[|auto]].
- rewrite(YbI _ _(Ybx(strlit "keccak_st")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbI _ _(Ybx(strlit "keccak_pad")12)(Yi guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
Theorem YdTz {F} root(start s t:state 64 F)hp hdr node ret:mapped start ->Ycfb root start ->reached root start(Yi guestFn_node_rlp)s ->Yo s hp ->w2n hdr<=w2n hp ->Ya s(strlit "node")node ->evaluate(Yi guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len,ret=panSem.RStruct[ValWord ptr;ValWord len] /\YdTw t hdr.
Proof.
intros M(Runtime&_)At Hp Low Nd E.
destruct(YcVb root start s t node ret M At Nd E)as(ptr&len& -> &Arms).
destruct(Runtime s hp At Hp)as(Cap&Layout).
assert(Initial:YdTw s hdr)by(exists hp;auto).
exists ptr,len;split;[reflexivity|].
destruct Arms as[(_&G&_)|(en&z&rv&Ent&_&Same&_&Run&_&G&_)].
- exact(YdTx s t hdr G Initial).
- apply(YdTx z t hdr G).
eapply YdTy;[exact(path_mapped _ _ _ _ M Ent)| |exact Run].
apply(YdTx s en hdr);[rewrite Same;reflexivity|exact Initial].
Qed.
End Qaft.
Module Qafu.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QRR QPG Qyk QaOR QaOS Qda QlM Qay QaOO Qam QaKt QBz.
Import QH2 QaTU QaOI QaOK QaSk QpC QaON QaYq QaTV Qaft QaYu QaYt.
Theorem YdU0 {F}(root:prog 64)(start s t:state 64 F)h hp hdr live kinds node ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start YcVV s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(YcVV,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Low Runtime At Pool Data In Nd E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_rlp")=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Ycy5 root start en z h hp hdr live kinds node val M Low Runtime Enter Pool Data In N Run)as First.
pose proof Pool as(_&_&_&Hp0&_&_&Floor&_).
destruct(YdTz root start en z hp hdr node val M Runtime Enter Hp0 ltac:(lia)N Run)as(ptr&len& -> &next&Hp&Base&Cap&Scratch).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Addr:w2n hdr<=w2n(node+n2w 24)%w).
{ destruct Pool as(out&dst&sec&_&_&_&_&_&_&High&_&Blocks&_).
specialize(High node In).
destruct Blocks as(Bounds&_);specialize(Bounds node In).
rewrite Yq;[lia|].
destruct(kinds node);cbn in Bounds;pose proof(w2n_lt hp);lia. }
pose proof(YcyB after last hdr node next ptr len ret(YP _ _(proj1 M)_ _ Site)Scratch Hp Cap Na eq_refl Addr Base Tail)as K.
intros addr Lo Top;change(memory last addr=memory en addr);rewrite(K addr Lo Top);apply First;assumption.
Qed.
Theorem YdU1 {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start(Yi guestFn_node_hash)s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "node")node ->evaluate(Yi guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->Ycy3 s t hdr.
Proof.
intros M Low Runtime At P Data In Nd E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yzj s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
assert(Next:reached root start YcVV en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
change(Ycy3 en last hdr);apply(YdU0 root start en last h hp hdr live kinds node ret M Low Runtime Next P Data In);[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd|exact Run].
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;intros a _ _;reflexivity.
Qed.
Theorem YdU2 {F} (root:prog 64)(start s t:state 64 F)h hp live kinds hdr node dst ret:mapped start ->w2n hdr<=w2n h ->Ycfb root start ->reached root start nonempty_root_hash s ->Yd3 s h hp live kinds ->YmJ s h live kinds ->live node ->Ya s(strlit "root")node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(nonempty_root_hash,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At Pool Data In R Out Fit E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "node_hash")=Some([(strlit "node",One)],(Yi guestFn_node_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Tz:Ycy3 en z hdr).
{ exact(YdU1 root start en z h hp live kinds hdr node val M Hlow Runtime Enter Pool Data In N Run). }
lazymatch type of Tail with evaluate(Seq ?copy ?p,?st)=_=>set(after:=st)in*;destruct(YaD copy p after last ret eq_refl Tail)as(u&Copy&Return)end.
destruct(Yl7 u last(panLang.Const(n2w 0))(n2w 0)ret eq_refl Return)as(-> & ->).
assert(O:Ya after(strlit "out")dst)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
pose proof(QeA.copy_call_range after u(Var Local(strlit "out"))(Var Local(strlit "h"))(panLang.Const(n2w 32))dst 32 C O eq_refl eq_refl Fit Copy)as Away.
intros a A B Apart;change(memory u a=memory s a);rewrite Away by exact Apart;apply Tz;assumption.
Qed.
Theorem YdU3 {F} (origin:prog 64)(start s t:state 64 F)h hdr dst ret:mapped start ->w2n hdr<=w2n h ->Ycfb origin start ->reached origin start(Yi guestFn_mpt_root)s ->YFn s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At(hp&root&live&kinds&Pool&Data&Cell&Valid)H O Fit E.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(decide(root=n2w 0))as[->|Nz].
- destruct(empty_index_root_around s t h dst ret C H Cell O Fit E)as(G&Before).
intros a A B Apart;apply Before;exact Apart.
- destruct Valid as[Z|In];[contradiction|].
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(YcFR s v Read)as(m&old&Key&Stored& ->);unfold Ya in Key;rewrite H in Key;injection Key as<-;rewrite Cell in Stored;injection Stored as<-.
set(en:=set_var(strlit "root")(ValWord root)s)in*.
assert(R:Ya en(strlit "root")root)by reflexivity.
lazymatch type of Run with evaluate(Seq ?p ?q,_)=_=>set(test:=p)in*end.
pose proof(branch_guard en _ root(n2w 0)R)as G;destruct(bool_decide(root=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|].
assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite(YnW _ _ _ _ G);rewrite evaluate_eqn;reflexivity).
assert(Next:reached origin start nonempty_root_hash en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(YdU2 origin start en last h hp live kinds hdr root dst ret M Hlow Runtime Next Pool Data In R O Fit Run).
Qed.
Theorem YdU4 {F} (origin:prog 64)(start s t:state 64 F)h hdr dst mark ret:mapped start ->w2n hdr<=w2n h ->Ycfb origin start ->reached origin start index_root_tail s ->YFn s h ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->Ya s(strlit "mark")mark ->w2n dst+32<=dimword 64 ->evaluate(index_root_tail,s)=(Some(panSem.Return ret),t) ->YcyE s t hdr dst.
Proof.
intros M Hlow Runtime At Graph Mh Dh Mark Fit E.
destruct(YaD(panLang.Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ s t ret eq_refl E)as(after&Root&Rest).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YbE _ _ _ _ _ Root Logic.I)as(args&root&rs&shape&value&mid&A&Find&Call&_& ->).
cbn[OPT_MMAP eval]in A;rewrite Mh,Dh in A;injection A as<-.
assert(Decl:FLOOKUP Yh(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Decl Find)as ->.
assert(Entry:reached origin start(Yi guestFn_mpt_root)(set_locals rs(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_left_run]|].
apply called_run with(rt:=shape);exists[ValWord h;ValWord dst];split;[cbn[OPT_MMAP eval];rewrite Mh,Dh;reflexivity|];split;[exact Find|exact(YkH _ _ _ _ Root)]. }
unfold lookup_code in Find;rewrite C,Decl in Find;destruct(_&&_)%bool in Find;[|discriminate Find];injection Find as<- <-.
pose proof(YdU3 origin start _ mid h hdr dst value M Hlow Runtime Entry Graph eq_refl eq_refl Fit Call)as Tmid.
destruct(YaD(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ _ t ret eq_refl Rest)as(released&Release&End).
destruct(YbVL(set_locals(locals s)mid)released mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Mark Release)as(_&Mem&Gr).
destruct(Yl7 released t(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
intros a A B Apart;change(memory released a=memory s a);rewrite Mem;apply Tmid;assumption.
Qed.
End Qafu.
Module Qafv.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QaKu QbJ QaOX QaKv QcE.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import Qds QaOl QaOk Q6q QRR QaOm QaPD QaPB Qai.
Import QgD Qav Qaj Qae QaN QaTW QgL QaTe QaTX QeV QfD QaSk QaRt QaKq Qzl Qdf QaTV QaKp QQ Qaf2 QaP.
Theorem YdU5 {F}(start head t:state 64 F)mark arr n frame:mapped start ->base_addr start=n2w sourceBase ->YdRo start ->reached QG.entry_call start Yu4 head ->Ya head(strlit "m")mark ->YFn head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoF head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->holds frame(memory head) ->
(forall s u i,reached QG.entry_call start Yiu s ->Ya s(strlit "m")mark ->YFn s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<n ->YoF s arr mark n ->holds frame(memory s) ->evaluate(Yiu,s)=(None,u) ->holds frame(memory u)) ->evaluate(Yu4,head)=(None,t) ->YFn t mark/\holds frame(memory t).
Proof.
intros M Base RowResult Site Hm Initial Arr Count Bound Room V Order Held RowFrame Loop.
assert(All:forall fuel s,clock s=fuel ->reached Yu4 head Yu4 s ->Ya s(strlit "m")mark ->YFn s mark ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "n")(n2w n) ->YoF s arr mark n ->holds frame(memory s) ->evaluate(Yu4,s)=(None,t) ->YFn t mark/\holds frame(memory t)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s<- Path Tree Typed A N Values Fs E.
change(evaluate(While(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))Yiu,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n"))))as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact(conj Typed Fs)].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as Visit;pose proof(Yn _ _ _ _ _ _ Site Visit)as Row.
rewrite fix_clock_evaluate in E;destruct(evaluate(Yiu,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfT Yiu eq_refl _ _ _ B)as Exit;destruct r;discriminate||contradiction.
- destruct(lower_true s _ _ _ G Nz)as(ix&up&Ix&U&Lt);change(FLOOKUP(locals s)(strlit "n")=Some(ValWord up))in U;rewrite N in U;injection U as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
assert(Iw:Ya s(strlit "i")(n2w(w2n ix)))by(now rewrite n2w_w2n).
destruct(YcHX start(dec_clock s)Yiu M Base eq_refl Row)as(key&K&Kr&_).
destruct(RowResult(dec_clock s)u mark arr n(w2n ix)Row Tree Typed A N Iw Lt Bound Room Values(ex_intro _ key(conj Kr(Order ltac:(lia)key K)))B)as(Tu&Vu).
pose proof(RowFrame(dec_clock s)u(w2n ix)Row Tree Typed A N Iw Lt Values Fs B)as Fu.
assert(TreeU:Ya u(strlit "m")mark)by(unfold Ya;rewrite(Ybi(strlit "m")Yiu eq_refl _ _ _ B Logic.I);exact Tree).
pose proof(evaluate_clock _ _ _ _ B)as Drop;change(clock u<=clock s-1)in Drop.
apply(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))TreeU Tu);try assumption.
+unfold Ya;rewrite(Ybi(strlit "slice_arr")Yiu eq_refl _ _ _ B Logic.I);exact A.
+unfold Ya;rewrite(Ybi(strlit "n")Yiu eq_refl _ _ _ B Logic.I);exact N. }
exact(All _ head eq_refl(reached_root _ _)Hm Initial Arr Count V Held Loop).
Qed.
End Qafv.
Module Qafw.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QbB QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QdD QM0 QaKr QaKq QBz QF1 QaKt QaOY Qgs QaOX QcE Qab Qaj QG QaS Qav QGO QaKk.
Import SourceSemantics.
Local Opaque guestAst Yh evaluate.
Import QaOf Qda Qay Qa6R Qam QaOk QaOi QaOW QRR Q6q QaKv Qa0 QbJ.
Local Opaque guestAst Yh evaluate.
Import QaPC QaPB Qai QaOl.
Import QaTg QaTi QaTk QfD QaTV QeV QaOh QaKp QaTX QaOX QaOm QaTW Qfu QaTh QaUb QaTl QaYo QafN QafM QafO.
Theorem YdU6 input ctxt s0 k row t h arr n i key slot first second:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yiu row ->YFn row h ->Ya row(strlit "m")h ->Ya row(strlit "slice_arr")arr ->Ya row(strlit "n")(n2w n) ->Ya row(strlit "i")(n2w i) ->i<n ->n<=2^32 ->w2n arr+16*n<=w2n h ->YoF row arr h n ->FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr ->w2n key+16<=w2n slot ->w2n slot+16<=w2n h ->YJP row slot first second ->evaluate(Yiu,row)=(None,t) ->YJP t slot first second.
Proof.
intros D start Seen Typed Hr Ar Count Ix LT Bound Room Values Key Safe Before Fits W Run.
pose proof(structural_typed_handle row h Typed)as Graph.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YcHl _ _ _ _ _ _ _ Run)as(st&last&Bind&Tail& ->).
destruct(Ya3 _ _ _ _ Tail)as(done_&Step&Inc).
assert(Path:follows_route[binding_tail;seq_first]Yiu row indexed_set_call st).
{ do 2 eexists;split;[reflexivity|split;[exact Bind|]];do 2 eexists;split;[reflexivity|split;[apply seq_left_run|split;reflexivity]]. }
pose proof(YcHJ _ _ _ _ _ _ _ Seen Path)as At.
destruct(YcVs start row st h(n2w i)M Base Seen Hr Ix Graph Path)as(H&Owned).
destruct(YbE _ _ _ _ _ Step Logic.I)as(vs&pc&ls&rt&v&mid&Args&Look&Call&_&EndState).
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Yb1b Look)as ->.
assert(Enter:QJ.entry_call st(strlit "mpt_set")YcHf setter_body ls rt)by(exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Step]]).
assert(Visit:reached QG.entry_call start setter_body(set_locals ls(dec_clock st)))by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
assert(ArgLocal:forall k,k<>strlit "klen" ->FLOOKUP(locals st)k=FLOOKUP(locals row)k).
{ destruct Path as(b&en& [= <-] &Bind0&b2&en2& [= <-] &Edge&_& <-);inversion Edge;subst.
destruct(Yma _ _ _ _ _ _ _ _ _ _ index_encoder_path(YP _ _(proj1 M)_ _ Seen)Bind0)as(pc0&ls0&rt0&val&z&_&_& ->).
intros name N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Ast:Ya st(strlit "slice_arr")arr)by(unfold Ya;rewrite ArgLocal by discriminate;exact Ar).
assert(Ist:Ya st(strlit "i")(n2w i))by(unfold Ya;rewrite ArgLocal by discriminate;exact Ix).
destruct(YcgH row st h arr key(n2w i)n(YP _ _(proj1 M)_ _ Seen)Ix Key Safe Room Values
Typed Path)as(Fst&Vst&Gl).
destruct(YcW9 start row Yiu M Base eq_refl Seen)as(out&dst&Hash&Dst&Range);rewrite Key in Dst;injection Dst as<-.
assert(Wst:YJP st slot first second)by(apply(Ycy0 row st key(n2w i)slot first second(YP _ _(proj1 M)_ _ Seen)Ix Key Before);[pose proof(w2n_lt h);lia|exact W|exact Path]).
assert(Ord:exists out key,FLOOKUP(globals st)(strlit "mpt_hash_scratch")=Some(ValWord out) /\FLOOKUP(globals st)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n out+40<=w2n key/\w2n key+16<=w2n slot)by(exists out,key;rewrite Gl;auto).
destruct(YcgF st arr h n i ls rt C Ast Ist Vst LT Enter)as(ptr&len&Ptr&Len&Good).
pose proof(YcVu st h(strlit "m")_ _ _ _ ls rt C H Enter)as Hin.
subst done_;destruct(YcY _ _ _ _ Inc)as(val&_& ->).
pose proof(YdSi(pair_check:=Ycxy first second)start M Base(YdSj start))as Effect.
destruct(Effect(set_locals ls(dec_clock st))mid h slot 1 ptr len v Visit Hin(Ycfk st h Owned Fst)Ptr Len Good(proj1(Ycxz st slot h first second)Wst)ltac:(lia)Ord Call)as(_&After).
exact(proj2(Ycxz mid slot h first second)After).
Qed.
End Qafw.
Module Qafx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafv Qafw QafO QaP QaYo Qaf2 QaKp QdD QT QU QaKt QBz QaOm QfD QeV QaTV QG QQ QN QJ Qaj Qav Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdU7 input ctxt s0 k head t mark arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yu4 head ->Ya head(strlit "m")mark ->YFn head mark ->Ya head(strlit "slice_arr")arr ->Ya head(strlit "n")(n2w n) ->n<=2^32 ->w2n arr+16*n<=w2n mark ->YoF head arr mark n ->
(0<n ->forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr) ->
(forall a,cells frame a ->w2n a+16<=w2n mark/\
(forall key,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n a)) ->holds frame(memory head) ->evaluate(Yu4,head)=(None,t) ->YFn t mark/\holds frame(memory t).
Proof.
intros D start Site H Typed Arr Count Bound Room Values Order Cells Held Loop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
apply(YdU5 start head t mark arr n frame M Base(YdSk input ctxt s0 k D)Site H Typed Arr Count Bound Room Values Order Held);[|exact Loop].
intros row u i Row Tree Tr A N Ix Lt V Keep Run.
destruct(YcHX start row Yiu M Base eq_refl Row)as(key&K&Kr&_).
apply(holds_local frame(memory row)(memory u));[|exact Keep].
intros slot Read;destruct(Cells slot Read)as(Fit&Low).
destruct(memory row slot)as[first]eqn:P;destruct(memory row(slot+n2w 8)%w)as[second]eqn:S.
exact(proj1(YdU6 input ctxt s0 k row u mark arr n i key slot first second D Row Tr Tree A N Ix Lt Bound Room V Kr(Order ltac:(lia)key K) (Low key K)Fit(conj P S)Run)).
Qed.
End Qafx.
Module Qafy.
Import Qch.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbB QJ QaX Qbw QbC QJt QIs QC6 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qa0 QaO Qtl Qbc QaC QiP QQ Qfz Qt5 QKM Qt8 QEz QKL Qak.
Import lemmas.
Import QLc Qjb QGr Qqo Qql Qds Qlt QlB QlF Qh1.
Import Parameters.
Import QLM Qlt Qcl QaT QcP QaM Qjb Qao QqT QHP QlB QlF Qri QGO Qjy QL4 QMd QMc Qan Qcd QaP QfH QeA Qrr Quy QpC Qw0 QZ QaS QFB QdD.
Import Parameters.
Import QrF QlF QlB QL3 QMb QpC QMx Qt9 Qlt Qau QfT QaC QaO QLy Qub QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv.
Import QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Local Opaque guestAst Yh evaluate.
Import QaO8 QaOI QPG Qyk QCe Qzl QbI Qaw QaOJ QgG QaNn QaL QaOK QaOL Qmt QcX Qa8G Q5q Qda Qay QlM QaOM QaON QaOO QaKt QBz QaOQ QaOR QaOT QH2 Qam QaOU QaRt QaOm QRR QaKp QaKr Qae Qrr QdA.
Import QaTW QaTV QaTU Qcw QaOP Qai QfZ QaYo QaYs QaYu QaYq QaTX QgL QgD QaTg QaUc Qhf QaUb Qafu Qafx QQx QaP.
Theorem YdU8 input ctxt s0 k s t mark dst lower ret arr n frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y99 s mark arr n ->(0<n ->Y2p start arr) ->w2n mark<=w2n Yz ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YG<=w2n a/\ w2n a+16<=w2n mark/\
Y2p start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(Yi guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->holds frame(memory t).
Proof.
intros D start At Prior Saved Call Order Fit Out Dfit Cells Held E Time.
pose proof(proj1 Call)as Hp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcHd start u M B(Yn _ _ _ _ _ _ At Init))as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq Yu4 index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(Yu4,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfT Yu4 eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(LocalHead:reached(Yi guestFn_build_mpt_indexed)s Yu4 head)by(eapply reached_child;[exact To|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ At LocalHead)as Head.
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply Yn;[exact At|];eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya head(strlit "i")(n2w 0))by(injection Read as<-;unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall key,In key[strlit "slice_arr";strlit "n"] ->FLOOKUP(locals head)key=FLOOKUP(locals s)key)by(intros key[<-|[<-|[]]];unfold head,u,en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Old:forall a,w2n a+8<=w2n mark ->memory head a=memory s a)by(intros a Small;change(memory fin a=memory s a);apply Mem;left;lia).
destruct Call as(_&Arr0&N0&Bound&Size&V0).
destruct(Ycg3 s head mark arr n(conj Hp(conj Arr0(conj N0(conj Bound(conj Size V0)))))Keys Old)as(Ah&Nh&Vh).
assert(Hm:Ya head(strlit "m")mark)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
assert(Typed:YFn head mark)by(apply Ycfk;[exact(YcJk u mark Owned)|exact(YcgA head mark Owned)]).
assert(HeldHead:holds frame(memory head)).
{ apply(holds_local frame(memory s)(memory head));[|exact Held];intros a Cell;apply Old;destruct(Cells a Cell)as(_&Small&_);lia. }
destruct(YdU7 input ctxt s0 k head post mark arr n frame D Head Hm Typed Ah Nh Bound Size Vh Order
ltac:(intros a Cell;destruct(Cells a Cell)as(_&Small&KeyBefore&_);exact(conj Small KeyBefore))HeldHead Loop)as(Tree&HeldPost).
assert(Handle:Ya post(strlit "m")mark)by(unfold Ya;rewrite(Ybi(strlit "m")Yu4 eq_refl head post None Loop Logic.I);exact Hm).
assert(EndFrame:YcyE post final mark dst).
{ apply(YdU4 index_root_tail post post final mark mark dst mark ret(path_mapped _ _ _ _ M Post) (N.le_refl _) (Ycfl start post final ret lower M B Prior Saved Post Finish Time) (reached_root _ _)Tree Handle);try assumption.
- unfold Ya;rewrite(Ybi(strlit "out")Yu4 eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybi(strlit "mark")Yu4 eq_refl head post None Loop Logic.I);exact Mark. }
change(holds frame(memory final));apply(holds_local frame(memory post)(memory final));[|exact HeldPost].
intros a Cell;destruct(Cells a Cell)as(Base&Small&_&Apart);apply EndFrame;try assumption;lia.
Qed.
End Qafy.
Module Qafz.
Import Base Classical.
Import finite_map.
Import extra.
Import panSem.
Import Ast.
Import QN.
Lemma YdU9 {F}(s:state 64 F)f(vs:list(panSem.v 64))ps fn sh b ls rt:code s=Yh ->FLOOKUP Yh f=Some(ps,(fn,sh)) ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->b=fn/\ls=FEMPTY|++list.ZIP(List.map fst ps,vs) /\rt=sh.
Proof.
intros C Decl L;unfold lookup_code in L;rewrite C,Decl in L;destruct(_&&_)%bool in L;[injection L;auto|discriminate L].
Qed.
End Qafz.
Module Qag0.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qafy QQx QgL Qaf QN QT QJ QU Qeq Qay Qda QaRu Qae QaP QG QQ Qch Qc8 Qav Qam QaZ Qan Qaj Qai QPX Qao Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qafz.
Local Lemma YdUA {A B}(f:A->option B)x y z c vs:f z=Some c ->OPT_MMAP f[x;y;z]=Some vs ->exists a b,vs=[a;b;c].
Proof. intros Z;cbn[OPT_MMAP];rewrite Z;destruct(f x), (f y);try discriminate;intros[= <-];eauto. Qed.
Theorem YdUB input ctxt s0 k s t x y out dst hp frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->let args:=[x;y;Var Local out]in
reached QG.entry_call start(discard "build_mpt_indexed" args)s ->
(forall ls,QJ.entry_call s(strlit "build_mpt_indexed")args(Yi guestFn_build_mpt_indexed)ls One ->YdRq start(set_locals ls(dec_clock s))) ->Ya s out dst ->Yo s hp ->w2n dst+32<=dimword 64 ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+16<=w2n hp/\
Y2p start a/\ (w2n a+8<=w2n dst \/w2n dst+32<=w2n a)) ->holds frame(memory s) ->evaluate(discard "build_mpt_indexed" args,s)=(None,t) ->holds frame(memory t) /\Yo t hp.
Proof.
intros D start Sites args Site Inputs Out Hp Dest Cells Held Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ Site)as C.
destruct(YgD _ M(Yae _ _ _ D)(YgE _(proj1 M)Sites))as(Prior&Saved).
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
destruct(YdUA(eval s)x y(Var Local out)_ _ Out A)as(v&w& ->).
assert(E:QJ.entry_call s(strlit "build_mpt_indexed")args body ls rt)by(exists[v;w;ValWord dst];exact(conj A(conj Look(YkH _ _ _ _ Run)))).
destruct(YdU9 s _ _ _ _ _ _ _ _ C builder_decl Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Inputs _ E)as(mark&arr&n&Call&Order&Cap).
pose proof(proj1 Call)as H;change(Yo s mark)in H;unfold Yo in H;rewrite Hp in H;injection H as<-.
assert(At:reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[|exact(YccD entry z hp val C Hp Body)].
exact(YdU8 input ctxt s0 k entry z hp dst 0 val arr n frame D At Prior Saved Call Order Cap O Dest Cells Held Body(N.le_0_l _)).
Qed.
End Qag0.
Module Qag1.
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
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu.
Definition finish_list_tail:=match Yi guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Import QaS0 Qa86 Qa88 QaY.
Theorem YdUC {F}(s t:state 64 F)dst h n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w h) ->Ya s(strlit "payload")(n2w n) ->1<=h<=9 ->w2n dst+9+n+32<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(h+n)) /\globals t=globals s/\YdH s t(w2n dst)(9+n).
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaD header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w h)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Pos:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yq;lia).
destruct(QgA.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P
ltac:(lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YAP copy eq_refl s u _(proj1 M)Copy)).
pose proof(YQ _ _ _ _ Copy M)as Mu.
destruct(YbE _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(Ybfs entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(h+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w h+(n2w n+n2w 0))%w)=Some(ValWord(n2w(h+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(Yl7 _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
Theorem YdUD {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->w2n dst+9+n+32<dimword 64 ->evaluate(Yi guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Ykv(n2w n)+n)) /\globals t=globals s/\YdH s t(w2n dst)(9+n).
Proof.
intros M D P Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YccY st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w(Ykv(n2w n))))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YdUC entry fin dst _ n ret Me Ds H Pn(YbH6 _)Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qag1.
Module Qag2.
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
Import QaD3 Qa88 Qag1 Qa86 Qa0 QPU Q7q.
Definition older_words {F}(s t:state 64 F)floor:=forall a,w2n a+8<=floor ->memory t a=memory s a.
Lemma YdUE {F}(s u:state 64 F)a b dst endp:mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->evaluate(YNk(strlit "rlp_finish_list")[a;b],s)=(None,u) ->exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\
globals u=globals s/\older_words s u(w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yi guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUD entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbH6(n2w n))as Size.
exists(Ykv(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;left;lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qag2.
Module Qag3.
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
Import Qag2 QaD3.
Lemma YdUF {F} (s u:state 64 F)dest src size p:mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->evaluate(YNk(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHE p/\
globals u=globals s/\older_words s u(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbHH entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Lo|split;[exact Bound|split;[exact G|split;[intros a Low;apply Mem;left;exact Low|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qag3.
Module Qag4.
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
Import QaD3.
Lemma YdUG {F} (s u:state 64 F)dest src width p:mapped s ->eval s dest=Some(ValWord p) ->9<=width<=55 ->w2n p+128<dimword 64 ->evaluate(YNk(strlit "rlp_encode_bytes")[dest;src;Const(n2w width)],s)=(None,u) ->Ya u(strlit "w")(n2w(1+width)) /\w2n p+(1+width)<=heapEnd+31/\
globals u=globals s/\YdH s u(w2n p)(1+width) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Width Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Id:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;lia).
destruct(Ybfl entry z p _ val M Base Nn ltac:(rewrite Id;exact Width)Fit Run)as(R&Bound&G&Mem).
rewrite Id in R,Bound,Mem;subst val;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Bound|split;[exact G|split;[exact Mem|]]];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _) ;congruence.
Qed.
End Qag4.
Module Qag5.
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
Import QaD3 Qa0 Qag4 Qec QxG.
Definition YdUH:=match first_loop(Yi guestFn_encode_logs)with Some(_,p)=>p|None=>Skip end.
Definition YdUI:exp 64:=Op asm.Add[panLang.Load One(Op asm.Add[loc "log";Const(n2w 8)]);Panop Mul[loc "j";Const(n2w 32)]].
Definition YdUJ:=YNk(strlit "rlp_encode_bytes")[loc "t";YdUI;Const(n2w 32)].
Definition topic_step:=Seq YdUJ(Seq(Assign Local(strlit "t")(Op asm.Add[loc "t";loc "w"]))(Assign Local(strlit "j")(increment(strlit "j")(n2w 1)))).
Definition YdUK:=Cmp asm.Less(loc "j")(loc "nt").
Definition YdUL {F}(start s:state 64 F)base limit:=mapped s/\ exists ptr,Ya s(strlit "t")ptr/\ base<=w2n ptr<=limit/\
globals s=globals start/\(forall a,w2n a+8<=base ->memory s a=memory start a) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YdUM {F}(start s u:state 64 F)base limit:heapEnd+31<=limit ->limit+128<dimword 64 ->YdUL start s base limit ->evaluate(topic_step,s)=(None,u) ->YdUL start u base limit.
Proof.
intros Max Fit(M&p&P&Bound&G&Mem&Local)Run.
destruct(Ya3 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya3 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdUG s x(loc "t")YdUI 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcY _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(YcY _ _ _ _ Inc)as(z&_& ->).
split;[exact(YQ _ _ _ _ Run M)|exists(p+n2w 33)%w].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Gx G)|split]].
- intros a A;change(memory x a=memory start a);rewrite Writes by(left;lia);apply Mem,A.
- intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YdUN {F}(s t:state 64 F)p limit:mapped s ->Ya s(strlit "t")p ->w2n p<=limit ->heapEnd+31<=limit ->limit+128<dimword 64 ->evaluate(While YdUK topic_step,s)=(None,t) ->YdUL s t(w2n p)limit.
Proof.
intros M P Bound Max Fit;apply(Ybn2(fun u=>YdUL s u(w2n p)limit)YdUK topic_step).
- reflexivity.
- intros;assumption.
- intros;eapply YdUM;eassumption.
- split;[exact M|exists p;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
End Qag5.
Module Qag6.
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
Import QaD3 Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec Qag5.
Definition YdUO k src:prog 64:=Assign Local(strlit k)(Op asm.Add[loc src;loc "w"]).
Lemma YdUP {F} k src(s t:state 64 F)p n:Ya s(strlit src)p ->Ya s(strlit "w")(n2w n) ->evaluate(YdUO k src,s)=(None,t) ->t=set_var(strlit k)(ValWord(p+n2w n)%w)s.
Proof.
intros P W E;destruct(YcY _ _ _ _ E)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite P,W in Read.
change(Some(ValWord(p+(n2w n+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-;reflexivity.
Qed.
Definition YdUQ n:=panLang.Load One(Op asm.Add[loc "log";Const(n2w n)]).
Definition YdUR a b:=YNk(strlit "rlp_finish_list")[loc a;loc b].
Definition YdUS:=YNk(strlit "rlp_encode_bytes")[loc "r";YdUQ 24;YdUQ 32].
Definition YdUT:=Seq(YdUR "tstart" "t")(Seq(YdUO "r" "tstart")
(Seq YdUS(Seq(YdUO "r" "r")(Seq(YdUR "q" "r")(Seq(YdUO "q" "q")
(Assign Local(strlit "i")(increment(strlit "i")(n2w 1)))))))).
Fixpoint YaPZ(p:prog 64):option(prog 64):=match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>YaPZ q|Seq(While _ _)q=>Some q|Seq _ q=>YaPZ q|_=>None end.
Theorem YdUU {F}(s t:state 64 F)row topics endp:mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp<=heapEnd+40 ->evaluate(YdUT,s)=(None,t) ->exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=heapEnd+49/\globals t=globals s/\older_words s t(w2n row).
Proof.
intros M Q T E R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya3 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya3 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(YdUE s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdUP "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yq;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya3 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya3 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Finish M).
destruct(YdUF b c(loc "r")(YdUQ 24)(YdUQ 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C&Lc).
unfold YbHE in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUP "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yq;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya3 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya3 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(YdUE d e(loc "q")(loc "r")row pc(YQ _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdUP "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcY _ _ _ _ Inc4)as(z&_& ->).
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yq by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
intros addr Low;change(memory e addr=memory s addr);rewrite Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia.
Qed.
End Qag6.
Module Qag7.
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
Theorem YdUV {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdUH,s)=(None,t) ->exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t(w2n q).
Proof.
intros M Q Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdV _ _ _ _ _ _ Run)as(logval&z&_&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybe _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yq;lia).
destruct(Yhf _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";YdUQ 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(YdUQ 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ybfl entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya3 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdUP "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yq;lia).
destruct(YdV _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(YdV _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybe _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(YdV _ _ _ _ _ _ Decl3)as(nt&z4&_&Decl4& ->).
destruct(YdV _ _ _ _ _ _ Decl4)as(j&z5&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdUK topic_step)YdUT,head)=(None,z5))in Both.
destruct(Ya3 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yq;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YQ _ _ _ _ Call M).
destruct(YdUN head v ptr(heapEnd+40)Mh Hp ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(Mv&endp&End&Interval&Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
destruct(YdUU v z5 q ts endp Mv Qv Tv End ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old).
exists next;split;[repeat(apply YcI;[discriminate|]);exact Result|split;[exact Bound|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by lia;change(memory mid a=memory s a);apply W;left;lia.
Qed.
End Qag7.
Module Qag8.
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
Definition YdUW:=match first_loop(Yi guestFn_add_to_bloom)with Some(_,p)=>p|None=>Skip end.
Definition YdUX:=Cmp asm.Less(loc "idx")(Const(n2w 6)).
Lemma YdUY {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(YdUW,s)=(None,t) ->Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom).
Proof.
intros B Fit Run.
destruct(YdV _ _ _ _ _ _ Run)as(bit&z&_&Run1& ->).
destruct(YdV _ _ _ _ _ _ Run1)as(index&z1&_&Run2& ->).
destruct(YdV _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct index as[[w]| |];try discriminate Shift;injection Shift as<-.
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=2305843009213693951)by(unfold offset;rewrite w2n_lsr;change(w2n w/8<=2305843009213693951);pose proof(w2n_lt w)as Bound;change(w2n w<18446744073709551616)in Bound;lia).
destruct(YdV _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya3 _ _ _ _ Stage)as(a&Store&Advance);destruct(YcY _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;lia).
destruct(YEV _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply YcI;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;left;lia.
Qed.
Theorem YdUZ {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(While YdUX YdUW,s)=(None,t) ->older_words s t(w2n bloom).
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\older_words s t(w2n bloom)).
{ refine(Ybn2(fun u=>Ya u(strlit "bloom")bloom/\older_words s u(w2n bloom))YdUX YdUW eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YdUY u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End Qag8.
Module Qag9.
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
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri.
Definition YdUa:=discard "keccak256"[loc "entry";loc "n";loc "h"].
Lemma YdUb {F}(s t:state 64 F)st pad front dst n:mapped s ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YdUa,s)=(None,t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybmn entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(YiE a(memory entry a)))end.
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YdUc {F}(s t:state 64 F)hp bloom st pad front n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(Yi guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bloom ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc55 _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Gb;exact Heap).
destruct(Ycce b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaD YdUa _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YdUb c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yz);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybi(strlit "bloom")YdUa eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(Ydv(While YdUX YdUW)_ head z ret(fun a b w E=>YfT(While YdUX YdUW)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaD Yc4w _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YQ _ _ _ _ Hash Mc)as Mu;pose proof(YQ _ head _ _ Loop Mu)as Mv.
pose proof(Yc4y v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YdUZ head v bloom Bh Cap Loop a Older);change(memory u a=memory s a);rewrite W,Mem by assumption;exact(f_equal(fun x=>fst x a)Data).
Qed.
End Qag9.
Module QagA.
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
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc.
Lemma YdUd {F}(s t:state 64 F)hp:Ya s(strlit "mark")hp ->evaluate(While YdUX YdUW,s)=(None,t) ->Ya t(strlit "mark")hp.
Proof.
intros H;apply(Ybn2(fun u=>Ya u(strlit "mark")hp)YdUX YdUW eq_refl(fun _ I=>I));[|exact H].
intros u v U E;pose proof(Yo2(strlit "mark")YdUW 0 eq_refl u hp U)as Keep;rewrite E in Keep;cbn[YuN]in Keep;rewrite(proj1 WORD_ADD_0)in Keep;exact Keep.
Qed.
Theorem YdUe {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yo t hp.
Proof.
intros M H Fit Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Mark&Alloc& ->).
injection Args as<-;assert(Fn:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Mark with evaluate(_,?en)=_=>change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),en)=(Some(panSem.Return val),mid))in Mark end.
rewrite evaluate_eqn in Mark;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Mark;unfold Yo in H;rewrite H in Mark;destruct(_<=?_)in Mark;[injection Mark as<- <-|discriminate Mark].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mk:Ya b(strlit "mark")hp)by(unfold b;at_words).
destruct(Ycce b last(strlit "h")(Const(n2w 32))_ 32 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&fin&Mc&Lc&_&_&_&_&Body&_&G&_).
assert(Kc:Ya c(strlit "mark")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;exact Mk).
destruct(YaD YdUa _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Ku:Ya u(strlit "mark")hp)by(unfold Ya;rewrite(Ybi(strlit "mark")YdUa eq_refl _ _ _ Hash Logic.I);exact Kc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->);set(head:=set_var(strlit "idx")idx u)in*.
assert(Kh:Ya head(strlit "mark")hp)by(unfold head;at_words).
destruct(Ydv(While YdUX YdUW)_ head z ret(fun a b w E=>YfT(While YdUX YdUW)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaD Yc4w _ _ _ _ eq_refl Tail2)as(e&Rel&R).
pose proof(YQ _ _ _ _ Hash Mc)as Mu;pose proof(YQ _ head _ _ Loop Mu)as Mv.
destruct(YbVL v e hp(proj1 Mv)(YdUd head v hp Kh Loop)Rel)as(_&_&Store).
pose proof(return_state _ _ _ _ R)as ->;unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;change(FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp));rewrite Store,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YdUf {F}(s t:state 64 F)st pad front ret:code s=Yh ->Yb5 s st pad front ->evaluate(Yi guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->Yb5 t st pad front.
Proof.
intros C(St&Pad&Bounds)Run;destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(A&B).
pose proof(Yar _ _ A(Yi guestFn_add_to_bloom,s)C eq_refl _ _ Run)as S.
pose proof(Yar _ _ B(Yi guestFn_add_to_bloom,s)C eq_refl _ _ Run)as P.
unfold Yb5;rewrite S,P;auto.
Qed.
End QagA.
Module QagB.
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
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yz.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n addr+8<=w2n hp.
Hypothesis Olow:w2n addr+8<=w2n out.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yo s hp/\
Yb5 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcQ s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply YcI;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdV _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya3 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(Ybn2 bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcY _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YQ _ _ _ _ Call M)as Mt.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yi guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdUe entry z hp val M H Hi Run)|split;[exact(YdUf entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YdUc entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yi guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yi guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YdUg {F}(s t:state 64 F)hp out st pad front ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "out")out ->w2n out<=heapEnd ->evaluate(Yi guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->w2n addr+8<=w2n out ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaD(YFt(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YPC s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ydv bloom_rows _ head z2 ret(fun a b w E=>YfT bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yo head hp)by(change(Yo u hp);unfold Yo;rewrite G;exact H).
assert(Sh:Yb5 head st pad front)by(change(Yb5 u st pad front);unfold Yb5;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;left;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End QagB.
Module QagC.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE Qi3 QaP Qay Qda Qc5 QaZ.
Definition YdUh(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "logs_bloom")|_=>false end.
Lemma YdUi:forallb(YaG YdUh YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdUj {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site YdUh YJx a=true ->YdUh p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ YdUi _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YdUk {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YdUh p=true ->reached QG.entry_call s p u ->Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YdUj Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdUj Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdUj YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7u entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QagC.
Module QagD.
Import extra.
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
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE Qi3 QagB QaP Qay Qda Qc5 QaZ QagC Qab Qafz.
Theorem YdUl {F}(start s t:state 64 F)expr out hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(discard "logs_bloom"[expr;loc "bloom"])s ->Ya s(strlit "bloom")out ->Yo s hp ->w2n hp<=w2n Yz ->w2n out<=heapEnd ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp/\w2n a+8<=w2n out) ->holds frame(memory s) ->evaluate(discard "logs_bloom"[expr;loc "bloom"],s)=(None,t) ->holds frame(memory t).
Proof.
intros M Base At Out Hp Cap Fit Cells Held Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YdUk start s(discard "logs_bloom"[expr;loc "bloom"])M Base eq_refl At)as Scratch.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&body&ls&rt&val&z&A&Look&Body&_& ->).
change(OPT_MMAP(eval s)[expr;loc "bloom"]=Some vs)in A.
cbn[OPT_MMAP eval loc]in A;rewrite Out in A;destruct(eval s expr)as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
destruct(YdU9 s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(holds_local frame(memory s)(memory z));[|exact Held];intros a Own.
destruct(Cells a Own)as(High&Low&Before);exact(YdUg entry z hp out _ _ _ val Ms Hp Cap Scratch O Fit Body a High Low Before).
Qed.
End QagD.
Module QagE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QmO Qb2 QbW QcV QTc Qao Qeq Qc5 QaZ Qak QN SiteTracker QJ QU QPX.
Open Scope N_scope.
Import extra.
Import Qafq Qad Qaf QT Qaw Qd0.
Local Definition YdUm:=match withdrawal_root_allocation with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition YdUn:=match YdUm with Seq _ q=>q|_=>Skip end.
Local Definition YdUo:=List.nth 2 Y1m[].
Local Example actual_withdrawal_output:withdrawal_root_allocation=YdTp "wroot" 32(Seq(YdTq YdUo)YdUn) /\
allcalls(strlit "build_mpt_indexed")YdUn=[].
Proof. split;reflexivity. Qed.
Theorem YdUp {F}(s caller:state 64 F)site args:code s=Yh ->lreach withdrawal_root_allocation s site caller ->YN site(strlit "build_mpt_indexed")args ->memory caller=memory s.
Proof.
intros C Path Here;rewrite(proj1 actual_withdrawal_output)in Path.
destruct(Yl0 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&val&z&Entry&Run&Shape&Rest)];
[destruct Here as[Bad _];discriminate Bad|].
assert(A:OPT_MMAP(eval s)[Const(n2w 32)]=Some[ValWord(n2w 32)])by reflexivity.
destruct(Yo3 s _ _ _ _ _ _ _ _ _ C Yew Entry A)as(-> & ->).
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdU en z _ val C eq_refl Run)as(ptr&_&_&_& -> &Mem&_)end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Left|(u&_&Right)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Left)as[(_& ->)|(p&st&Edge&_)];[exact Mem|inversion Edge].
- pose proof(YfF _ _ _ _ _ _ Right Here)as Bad;rewrite(proj2 actual_withdrawal_output)in Bad;contradiction.
Qed.
End QagE.
Module QagF.
Import Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QagD Qafq QagE QaZ Qc5 QaP Qae Qaf QN QT QJ SiteTracker Qao Qad QQ QG Qan Qaj QU Qab Qd0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YdUq {F}(start s caller:state 64 F)site args hp frame:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YBd s ->lreach YBd s site caller ->YN site(strlit "build_mpt_indexed")args ->Yo s hp ->w2n hp<=w2n Yz ->
(forall a,cells frame a ->w2n YG<=w2n a/\w2n a+8<=w2n hp) ->holds frame(memory s) ->holds frame(memory caller).
Proof.
intros M Base At Path Here Hp Bound Cells Held.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct final_execution_builder_shapes as(_&_&Shape).
rewrite Shape in Path,At.
destruct(YdTr s caller "bloom" 256 _ site args hp C Hp Bound Path Here)as(u&Step&Rest&Out&Mem&H&Room&Limit).
set(expr:=panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 40)]):exp 64).
set(call:=discard "logs_bloom"[expr;loc "bloom"]).
change(lreach(Seq call withdrawal_root_allocation)u site caller)in Rest.
destruct(YdTs u caller call withdrawal_root_allocation site args
ltac:(change(~In args[]);auto)Rest Here)as(z&Bloom&Next&To).
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Step))as A.
assert(B:reached QG.entry_call start call u)by(eapply reached_child;[exact A|apply seq_left_run]).
assert(HeldU:holds frame(memory u))by(now rewrite Mem).
assert(Phys:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(HeldZ:holds frame(memory z)).
{ apply(YdUl start u z expr hp(Yab hp(n2w 256))frame M Base B Out H Limit ltac:(lia));try assumption.
intros a Cell;destruct(Cells a Cell)as(Front&Old);repeat split;try assumption;lia. }
rewrite(YdUp z caller site args(Yc2 _ _ _ _(YP _ _(proj1 M)_ _ A)Next)To Here);exact HeldZ.
Qed.
End QagF.
Module QagG.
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
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import QaNy QEi QeA Qbm QlM QaO Qak QdA QaXY QaXa Qfu Qam Qaw Qae QaNw QaM Qew Qfw Qaf Qac QlJ QaXb Q9C QaXc Qgi.
Import ProtectedGlobal Qa2.
Import Qaa QaXd QaXe QJH.
 
Definition YdUr {F}(s:state 64 F)si pl frontier:=exists hp fp sp st pad,YaK s hp fp sp/\Ybz hp fp sp/\Yb5 s st pad frontier/\
w2n frontier<=w2n si/\w2n si+8<=w2n hp/\memory s si=panSem.Word pl/\
w2n frontier<=w2n(pl+n2w 40)%w/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8c(memory s)pl 40.
Lemma YdUs {F}(s:state 64 F)si pl fr:YdUr s si pl fr ->Ycs3 s si.
Proof. intros(hp&fp&sp&st&pad&H);exists hp,fp,sp,pl,st,pad,fr;exact H. Qed.
Lemma counted_same {F}(s t:state 64 F)si pl fr:Yy t=Yy s ->YdUr s si pl fr ->YdUr t si pl fr.
Proof.
intros Same(hp&fp&sp&st&pad&H).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gr;change(memory t=memory s)in Mem;change(globals t=globals s)in Gr.
exists hp,fp,sp,st,pad;unfold YaK,Yb5,Yc8c in*;rewrite Gr,Mem;exact H.
Qed.
Section Explicit.
Variable Q:word 64->word 64->Prop.
Definition YdUt {F}(s:state 64 F)si:=exists pl fr,YdUr s si pl fr/\Q si pl.
Theorem YdUu {F}(s t:state 64 F)si pl fr ret:mapped s ->YdUr s si pl fr ->evaluate(Yi guestFn_is_valid_versioned_hashes,s)=(Some(panSem.Return ret),t) ->YdUr t si pl fr.
Proof.
intros M(hp&fp&sp&st&pad&P&O&Sc&Lo&Sr&Obj&PlLo&Pr&k&Bound&Count)Run.
assert(Init:Ycrm s s hp fp sp)by(split;[exact M|exists hp;split;[exact P|split;[exact O|split;[reflexivity|intros;reflexivity]]]]).
destruct(Ycru s s t hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&G&Cells).
assert(Keys:forall key,List.In key[strlit "keccak_st";strlit "keccak_pad"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key)by(intros key K;exact(YbI key _(@Qa2.Ybx F key 14)_(YcsX key K)s t _(proj1 M)Run)).
exists fin,fp,sp,st,pad;split;[exact Pf|split;[exact Ofn|split;[unfold Yb5;rewrite !Keys by(simpl;auto);exact Sc|]]].
split;[exact Lo|split;[lia|split;[rewrite Cells by exact Sr;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Bound|rewrite Cells by exact Pr;exact Count]]]]]].
Qed.
End Explicit.
End QagG.
Module QagH.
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
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QeC Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq QhQ QaZ0 QaYk QaZ1 QfA Qaz Qc2 Qcz QaO QcD QaNB Qac Qld QdP QaX5 Qqo QcX QaX4 QaV6 QaX6 QdD QaYm QaXX Qbi Qfj QaYn Qgi Qcn QaYo QagG.
Example allocation_after_state_init:forallb(cut_entry Yd4 Y95 YM8)(functions guestAst)=true/\
Yfc Yd4 Y95 YM8 QG.entry_call=true/\
Yfc Yd4 Y95 YM8 Yp5=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example allocation_excluded:forallb(YaG Y95 YVp)(functions guestAst)=true/\
excludes_site Y95 YVp Yf6=true/\Y95 Yp5=true/\
Y95 constructor_tail=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdUv f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt"]).
Definition YdUw:=match Yp5 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example allocation_once:forallb(YaG Y95 YdUv)(functions guestAst)=true/\
excludes_site Y95 YdUv YdUw=true/\YdUv(strlit "alloc")=true/\
Yp5=DecCall(strlit "bh")One(strlit "alloc")[panLang.Const(n2w 32)]YdUw.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdUx:Y95 Yp5=true.
Proof. exact(proj1(proj2(proj2 allocation_excluded))). Qed.
 
Lemma YdUy {F}(s u:state 64 F):code s=Yh ->reached Yp5 s Yp5 u ->u=s.
Proof.
intros C R;destruct(Ya2 _ _ _ _ R)as[(_& ->)|(a&t&Edge&Rest)];[reflexivity|exfalso].
destruct allocation_once as(Table&Cont&Alloc&Shape).
pose proof YdUx as Mk;revert Edge;rewrite Shape;intro Edge;rewrite Shape in Mk.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ Table _ _ _ _ _ _ C E Alloc)as No end.
pose proof(YaU _ _ Table _ _ _ _(Yfi _ _ _ _ C Edge)No Rest)as Off;rewrite Shape in Off;congruence.
- pose proof(YaU _ _ Table _ _ _ _(Yfi _ _ _ _ C Edge)Cont Rest)as Off;rewrite Shape in Off;congruence.
Qed.
Lemma YdUz {F} p q(s u:state 64 F):Y95(Seq p q)=false ->excludes_site Y95(fun _=>false)p=true ->code s=Yh ->reached(Seq p q)s Yp5 u ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t Yp5 u.
Proof.
intros Off Ex C Visit;destruct(Ya2 _ _ _ _ Visit)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdUx as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;[pose proof(YaU Y95(fun _=>false)ltac:(vm_compute;reflexivity)_ _ _ _ C Ex Sub)as No;pose proof YdUx;congruence|eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]]].
Qed.
Lemma YdV0 {F} k e p(s u:state 64 F):Y95(Dec k One e p)=false ->reached(Dec k One e p)s Yp5 u ->exists v,eval s e=Some v/\reached(Dec k One e p)s p(set_var k v s) /\reached p(set_var k v s)Yp5 u.
Proof.
intros Off Path;destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(r&st&Edge&Sub)].
{ pose proof YdUx as Bad;rewrite<-Eq in Bad;congruence. }
inversion Edge;subst;eexists;split;[eassumption|split;[eapply reached_child;[apply reached_root|exact Edge]|exact Sub]].
Qed.
Theorem YdV1 {F}(s sys:state 64 F)pl arr n:code s=Yh ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->reached Yeo s Yp5 sys ->exists h,reached Yeo s YxO h/\reached YxO h Yp5 sys/\Ycq1 h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycq6 in Path.
lazymatch type of Path with reached(Seq ?a ?b)?st _ _=>destruct(YdUz a b st sys eq_refl eq_refl C Path)as(s1&Skip&R1&P1)end;rewrite evaluate_eqn in Skip;injection Skip as<-.
lazymatch type of P1 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdV0 k e b st sys eq_refl P1)as(v&Read&R2&P2)end.
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(Yme _ _ _ _(Ybe _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
lazymatch type of P2 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdV0 k e b st sys eq_refl P2)as(v&ReadN&R3&P3)end.
destruct(Yg4 _ _ _ ReadN)as(w& ->);pose proof(Yme _ _ _ _(Ybe _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
lazymatch type of P3 with reached(Dec ?k One ?e ?b)?st _ _=>destruct(YdV0 k e b st sys eq_refl P3)as(v& [= <-] &R4&P4)end.
lazymatch type of P4 with reached _ ?en _ _=>set(entry:=en)in*end.
lazymatch type of P4 with reached(Seq ?a ?b)?st _ _=>destruct(YdUz a b st sys eq_refl eq_refl C P4)as(mid&Scan&R5&Suffix)end.
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycq4 entry mid arr n Cap T Nn I Scan)as(Pos&Same).
lazymatch type of Suffix with reached(Seq ?a ?b)?st _ _=>destruct(YdUz a b st sys eq_refl eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)Suffix)as(h&Final&R6&End)end;rewrite evaluate_eqn in Final;injection Final as<-.
exists mid;split;[rewrite checked_header_scan_shape;unfold Ycq6;eapply Yn;[exact R1|];eapply Yn;[exact R2|];eapply Yn;[exact R3|];eapply Yn;[exact R4|];eapply Yn;[exact R5|exact R6]|].
pose proof(Yf7 _(@Yhb F)Y3E eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact End|split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybi(strlit "si")Y3E eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YdV2 input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yp5 sys ->exists h hdr si pl key bs arr n,YhA start si/\reached QG.entry_call start YxO h/\
reached YxO h Yp5 sys/\
Yo h hdr/\w2n hdr<=w2n Yz/\YcA h hdr/\Ya h(strlit "si")si/\
memory h si=Word pl/\FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\w2n si+96<=w2n pl/\
w2n pl+136<=w2n bs/\w2n bs<=w2n hdr/\FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\Ycxp(memory h)pl/\
memory h(pl+n2w 32)%w=Word arr/\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=2^32/\
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) /\w2n arr+16*n<=w2n hdr/\YoF h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct allocation_after_state_init as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Root)as(q&st&K&Reach&From).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTH input ctxt s0 k st D Reach)as(hdr&H&Hi&Layout).
destruct(Ycpx input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Floor&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
destruct(Ycxw input ctxt s0 k st D Reach)as(si' &pl' &cap&bs&Digit&Si' &Pl' &Obj' &_&_&Gap' &_&Slice&Bs&Above).
unfold Ya in Si',Pl';rewrite Si in Si';injection Si' as<-;rewrite Pl in Pl';injection Pl' as<-.
destruct(YdV1 st sys pl arr n(YP _ _ C _ _ Reach)Pl Arr Num ltac:(lia)From)as(h&Here&Rest&Pos&Mem&Gl&Dom&Byte&Loc).
assert(Htop:w2n bs<=w2n hdr)by(destruct Layout as(owner&tab&B&_&_&Sep&End&_);rewrite Bs in B;injection B as<-;lia).
exists h,hdr,si,pl,key,bs,arr,n;split;[exact Digit|];split;[exact(Yn _ _ _ _ _ _ Reach Here)|split;[exact Rest|]].
split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqk st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];assert(Fin:w2n fin<=w2n hdr)by(destruct Floor as(stop&G&Lo&_);unfold Yo in H;rewrite H in G;injection G as<-;lia).
split;[rewrite Mem;exact Obj|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Gap|split;[lia|split;[exact Htop|split;[rewrite Gl;exact Bs|split;[rewrite Mem;exact Slice|]]]]]]]]].
split;[rewrite Mem;exact Arr|split;[rewrite Mem;exact Num|split;[lia|]]].
split;[intro PosN;specialize(Order PosN);split;[lia|right;intros key' Z;unfold start in Z;rewrite Key in Z;injection Z as<-;lia]|].
split;[lia|apply(Ycq5 st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
 
Theorem YdV3 input ctxt s0 k s si lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yp5 s ->Ya s(strlit "si")si ->lower<=clock s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists pl(hdr:word 64),YdUr s si pl YG/\YhA start si/\w2n si+96<=w2n pl/\w2n pl+136<=w2n hdr.
Proof.
intros D start At SiS Cut Prior Saved;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YdV2 input ctxt s0 k s D At)as(h&hdr&si0&pl&key&bs&arr&n&Digit&Site&Path&H&Hi&Table&Si&Obj&Key&Front&KeyHi&Gap&PlHi&BsHi&Bs&Slice&Arr&Count&Bound&Ord&Room&V).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
pose proof YdUx as Mk.
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h Yp5 s)in Path.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&b&Edge&Tail)].
{ exfalso;pose proof(f_equal Y95 Bad)as E;rewrite Mk in E;vm_compute in E;discriminate E. }
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mh)Fn L)as ->end.
pose proof(YaU _ _(proj1 allocation_excluded)Yf6(set_locals ls(dec_clock h))Yp5 s(proj1 Mh) (proj1(proj2 allocation_excluded))Tail)as No;congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&L&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 Mh),Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS SH;subst;try clear SH|discriminate L].
lazymatch goal with E:evaluate(Yf6,?en)=(Some(panSem.Return ?rv),?last) |- _=>set(entry:=en)in*;rename E into Run end.
assert(AtE:reached QG.entry_call start Yf6 entry)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(S:Ya entry(strlit "si")si0)by reflexivity.
pose proof(YaE _ _ _ _ Tail)as Cl.
lazymatch type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?last)=>set(fin:=last)in*;set(ret:=rv)in*end.
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
change(clock s<=clock fin)in Cl.
assert(Keep:forall a,w2n si0<=w2n a ->w2n a+16<=w2n hdr ->memory fin a=memory h a).
{ intros a Lo Top;destruct(memory h a)as[first]eqn:A;destruct(memory h(a+n2w 8)%w)as[second]eqn:B.
assert(OrdA:YxL start hdr a)by(right;intros k' K;unfold start in K;rewrite Key in K;injection K as<-;lia).
exact(proj1(YcyO input ctxt s0 k entry fin hdr si0 pl arr n ret lower a first second D AtE H Hi Table S Obj ltac:(lia)ltac:(lia)Arr Count Bound Ord Room V ltac:(split;[exact A|exact B])ltac:(lia)Top OrdA Prior Saved Run ltac:(lia))). }
 
change(reached(Seq panLang.Skip Yp5)out Yp5 s)in Tail.
destruct(YdUz panLang.Skip Yp5 out s eq_refl eq_refl(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Tail)as(t&Skip&_&Self).
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(YdUy out s(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site Edge)))Self)as ->.
assert(SiEq:si=si0)by(unfold Ya in SiS;unfold out in SiS;cbn[set_var set_locals locals]in SiS;rewrite FLOOKUP_UPDATE in SiS;destruct(decide _)as[Eq|_];[discriminate Eq|];unfold Ya in Si;rewrite Si in SiS;injection SiS as<-;reflexivity).
subst si.
destruct(Ycs7 start out lower M(Yae _ _ _ D)Prior Saved At Cut)as(hp&fp&sp&P&O).
assert(Floor:YaJ(w2n hdr)(globals out))by(exact(YcqT entry fin(w2n hdr)ret(proj1 Mh)ltac:(exists hdr;split;[exact H|lia])Run)).
assert(HpHi:w2n hdr<=w2n hp)by(destruct Floor as(z&Z&Lo&_);pose proof(proj1 P)as Hp0;change(FLOOKUP(globals out)(strlit "heap_ptr")=Some(ValWord hp))in Hp0;rewrite Hp0 in Z;injection Z as<-;lia).
assert(Pl40:w2n(pl+n2w 40)%w=w2n pl+40)by(rewrite Yq;[reflexivity|pose proof(w2n_lt hdr);lia]).
exists pl,hdr;split;[|split;[exact Digit|split;[exact Gap|lia]]].
exists hp,fp,sp,Yc9,Yc8;split;[exact P|split;[exact O|split;[exact(Ycs6 start out M(Yae _ _ _ D)At)|]]].
split;[lia|split;[lia|split;[change(memory fin si0=Word pl);rewrite Keep by lia;exact Obj|split;[lia|split;[lia|]]]]].
exists n;split;[exact Bound|change(memory fin(pl+n2w 40)%w=Word(n2w n));rewrite Keep by lia;exact Count].
Qed.
End QagH.
Module QagI.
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
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import QaNy QEi QeA Qbm QlM QaO Qak QdA QaXY QaXa Qfu Qam Qaw Qae QaNw QaM Qew Qfw Qaf Qac QlJ QaXb Q9C QaXc Qgi.
Import ProtectedGlobal Qa2.
Import Qaa QaXd QaXe QJH QagG Qhx QdK QaXy QaZ4.
 
Theorem YdV4 {F} root(start s t:state 64 F)si pl fr ret(I:state 64 F ->Prop):mapped start ->reached root start Yxn s ->I(Yl s) ->
(forall u,I(Yl u) ->YdUr u si pl fr) ->Yxj root start I YcsT ->evaluate(Yxn,s)=(Some(panSem.Return ret),t) ->YdUr t si pl fr.
Proof.
intros M Site Count Layout Writers Run.
destruct installed_header_fee_prefix as(Route&Check).
destruct(YgK _ _ _ _ Route _ _ _ _ _ Site Run)as(u&last&Path&Reach&_&End).
pose proof(YcsW root start I(proj1 M)Writers _ _ _ _ Path Site Check Count)as Inv.
destruct(Layout u Inv)as(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell).
destruct(YcsS u last hp fp sp st pad fr ret(path_mapped _ _ _ _ M Reach)P O Sc End)as(Ptr&Scratch&W).
destruct(YrC _ _ _ _ _ Path _ _ End)as(z&Body&Mg);rewrite Run in Body;injection Body as<-.
apply(counted_same last t si pl fr Mg);exists hp,fp,sp,st,pad;split;[exact Ptr|split;[exact O|split;[exact Scratch|]]].
split;[exact Lo|split;[exact Hi|split;[rewrite W by assumption;exact Obj|split;[exact PlLo|split;[exact PlHi|]]]]].
exists k;split;[exact Cap|rewrite W by assumption;exact Cell].
Qed.
Theorem YdV5 {F}(start en t:state 64 F)ws si pl fr ret:mapped start ->reached QG.entry_call start Yxn en ->FLOOKUP(globals en)Yhy=Some(ValWord ws) ->YdUr en si pl fr ->w2n ws+640<=w2n si ->w2n ws+640<=w2n(pl+n2w 40)%w ->evaluate(Yxn,en)=(Some(panSem.Return ret),t) ->YdUr t si pl fr.
Proof.
intros M Root Ws(hp&fp&sp&st&pad&P&O&Sc&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell)Above AbovePl Run.
pose proof(Ycum start en ws M Root Ws)as Words.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M Root)).
set(I:=fun u:state 64 F=>YaK u hp fp sp/\Yb5 u st pad fr/\memory u si=panSem.Word pl/\ memory u(pl+n2w 40)%w=panSem.Word(n2w k)).
apply(YdV4 Yxn en en t si pl fr ret I Men(reached_root _ _)ltac:(unfold I;auto 6));[| |exact Run].
- intros u(Ptr&Scratch&A&B);exists hp,fp,sp,st,pad;repeat first[assumption|split|exists k].
- intros f vs pc ls sh H L u v val Reach E(Ptr&Scratch&A&B).
assert(Keys:forall key,List.In key YcsP ->FLOOKUP(globals v)key=FLOOKUP(globals u)key)by(intros key K;exact(Qa2.Ybx key 9 f(digit_writer_keys f key H K)vs pc ls sh L u v _(YP _ _(proj1 Men)_ _ Reach)E)).
pose proof(Words f vs pc ls sh H L u v val Reach E si Above)as W.
pose proof(Words f vs pc ls sh H L u v val Reach E(pl+n2w 40)%w AbovePl)as V.
unfold I,YaK,Yb5;change(globals(Yl v))with(globals v);change(memory(Yl v))with(memory v).
rewrite !Keys by(simpl;auto 6);rewrite W,V;auto 6.
Qed.
Import Qaj Qan QJ QagH QhQ QdD QjC Qav Qc8 Qch Qai Qag.
Definition YdV6 {F}(start:state 64 F)(si pl:word 64):=forall ws,Yo(YcC start)ws ->w2n ws+640<=w2n si/\w2n ws+640<=w2n(pl+n2w 40)%w.
 
 
End QagI.
Module QagJ.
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
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import QaNy QEi QeA Qbm QlM QaO Qak QdA QaXY QaXa Qfu Qam Qaw Qae QaNw QaM Qew Qfw Qaf Qac QlJ QaXb Q9C QaXc Qgi.
Import ProtectedGlobal Qa2.
Import Qaa QaXd QaXe QJH Qao Qax QaXF QcP QagG QagI QagH QaZ4 QdK QjC Qaj Qav Qan QJ Qag Qai Qcl.
Lemma YdV7 {F} ds p(s:state 64 F)q t:follows_route ds p s q t ->clock t<=clock s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[_ ->];lia|].
destruct R as(b&u&_&Edge&Tail);pose proof(YAr _ _ _ _ Edge);pose proof(IH _ _ Tail);lia.
Qed.
 
Definition YdV8 {F}(start:state 64 F)lower:=forall s si,reached QG.entry_call start Yow s ->lower<=clock s ->Ya s(strlit "si")si ->exists hp fp sp pl,YaK s hp fp sp/\Ybz hp fp sp/\w2n si+8<=w2n hp/\
memory s si=panSem.Word pl/\w2n(pl+n2w 40)%w+8<=w2n hp/\Yc8c(memory s)pl 40.
Section Timed.
Variable Q:word 64->word 64->Prop.
Variable lower:N.
Theorem YdV9 {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start Yp5 s ->lower<=clock s ->Ya s(strlit "si")si ->YdUt Q s si) ->forall t si,reached QG.entry_call start YsQ t ->lower<=clock t ->Ya t(strlit "si")si ->YdUt Q t si.
Proof.
intros M Counts t si Site Cut Si;destruct allocated_hash_route as(U&Slot&Check&Pure).
destruct(YeG _ _ _ _ _ _ U(proj1 M)Site)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Ymc _ _ _ _ _ _ _ U Slot(proj1 Ms)Path)as Vars;pose proof(YdV7 _ _ _ _ _ Path)as Later.
destruct(Counts s si At ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Si))as(pl&front& (hp&fp&sp&st&pad&P&O&Scratch&Lo&Hi&Obj&PlLo&PlHi&k&Cap&Cell) &Qp).
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Yma[seq_second;binding_tail;seq_second;seq_second]Ycs2 _ _ _ _ _ YsQ s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YzZ _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YQ _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b st pad front).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybx(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa2.Ybx(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yab hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycrz b u(loc "hdr")(loc "bh")next fp sp st pad front hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycs2 Ycs1 YsQ)by(exact(proj2(proj2 U))).
pose proof(YQ _ _ _ _ Hash Mb)as Mu.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yy t=Yy u)by(rewrite<-Mg;exact(Yf7 _ Ycrt _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
exists pl,front;split;[|exact Qp];exists next,fp,sp,st,pad;unfold YaK,Yb5;rewrite Gt,Mt.
split;[exact Pu|split;[exact Om|split;[exact Su|split;[exact Lo|split;[lia|]]]]].
assert(Keep:forall a,w2n front<=w2n a ->w2n a+8<=w2n hp ->memory u a=memory s a)by(intros a A B;rewrite W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[rewrite Keep by assumption;exact Obj|split;[exact PlLo|split;[lia|exists k;split;[exact Cap|rewrite Keep by assumption;exact Cell]]]].
Qed.
Theorem YdVA {F}(start:state 64 F):mapped start ->
(forall s si,reached QG.entry_call start Yp5 s ->lower<=clock s ->Ya s(strlit "si")si ->YdUt Q s si) ->
(forall si pl fr s en out ret,reached QG.entry_call start Yna s ->Ya s(strlit "si")si ->reached YJ2 s Yxn en ->YdUr en si pl fr ->Q si pl ->evaluate(Yxn,en)=(Some(panSem.Return ret),out) ->YdUr out si pl fr) ->YdV8 start lower.
Proof.
intros M Counts Writers t si At Cut Si.
destruct count_validation_path as(Entry&U&Slot&Spine&Pure).
destruct(YeG _ _ _ _ start t Entry(proj1 M)At)as(s&Vs&q&z& [= <-] &Edge&_& ->).
assert(Check:evaluate(YJ2,s)=(None,t))by(inversion Edge;subst;assumption);pose proof(YAr _ _ _ _ Edge)as Late1.
assert(Sis:Ya s(strlit "si")si)by(unfold Ya in*;rewrite(proj1(YxZ _ _ _ _ Check))in Si;exact Si).
destruct(YeG _ _ _ _ start s U(proj1 M)Vs)as(b&V&Steps).
pose proof(path_mapped _ _ _ _ M V)as Mb.
pose proof(Ymc _ _ _ _ _ _ _ U Slot(proj1 Mb)Steps)as Vars;pose proof(YdV7 _ _ _ _ _ Steps)as Late2.
destruct(YdV9 start M Counts b si V ltac:(lia)ltac:(unfold Ya in*;rewrite<-Vars;exact Sis))as(pl&fr&Pre&Qp).
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Yma[seq_second;seq_second;seq_second] (YkG "validate_header")_ _ _ _ _ Yna b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yh(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yi guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yaj b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(YdUu Q en mid si pl fr rv Mb Pre Run)as Post end.
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YQ _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (YkG "validate_header")Ycry Yna)by(exact(proj2 U)).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yy s=Yy mid)by(rewrite<-Mg;exact(Yf7 no_reads Yhb _ Pure c last _(proj1 Mc)Prefix)).
assert(PreS:YdUr s si pl fr)by(exact(counted_same mid s si pl fr Same Post)).
destruct(YbE _ _ _ _ _ Check Logic.I)as(args&pc2&ps&sh&ret&out&Args2&L&Eval&_& ->).
assert(Clock:clock s<>0)by(intro Z;pose proof Check as Bad;rewrite(evaluate_eqn YJ2)in Bad;cbn[evaluate_body YJ2]in Bad;rewrite Args2,L,Z in Bad;discriminate Bad).
assert(Fn2:FLOOKUP Yh(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxn,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Vs)as Ms.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn2 L)as ->.
assert(HeaderEntry:reached YJ2 s Yxn(set_locals ps(dec_clock s))).
{ eapply reached_child;[apply reached_root|eapply called_run with(rt:=sh);exists args;repeat split;eassumption]. }
apply Ycs4;apply(YdUs _ _ pl fr);exact(Writers si pl fr s _ out ret Vs Sis HeaderEntry PreS Qp Eval).
Qed.
End Timed.
Theorem YdVB {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")n ->exists en si pl,reached QG.entry_call start YiU en/\clock pub<=clock en/\Ya en(strlit "si")si/\
memory en si=panSem.Word pl/\Yj en pl 40=panSem.Word n.
Proof.
intros M Site N;destruct(YeG _ _ _ _ _ _ block_array_path(proj1 M)Site)as(st&At&Tail).
pose proof(YdV7 _ _ _ _ _ Tail)as T0;destruct Tail as(q&after& [= <-] &Edge&Steps).
assert(Alloc:evaluate(YtE,st)=(None,after))by(inversion Edge;subst;assumption).
pose proof(Ymc[seq_second;binding_tail;seq_second]Ycqw(Seq Yp7 Ysj)YtQ(strlit "ntx")after pub(proj2 block_array_path) (proj2 count_read_path) (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1(path_mapped _ _ _ _ M At)))Steps)as Slots.
rewrite(Yauj _ _ _ _ _ Alloc)in Slots.
destruct(YeG _ _ _ _ _ _(proj1 count_read_path) (proj1 M)At)as(en&Re&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
pose proof(YAr _ _ _ _ E1)as T1;pose proof(YAr _ _ _ _ E2)as T2;inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(pl& ->);destruct(YKZ en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(count& ->);destruct(YKZ _(strlit "pl")40 count V)as(pl2&Pl&C)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
unfold Ya in N;rewrite Slots in N;cbn[locals set_var set_locals]in N;rewrite FLOOKUP_UPDATE in N;injection N as<-.
exists en,si,pl;split;[exact Re|split;[lia|];split;[exact Si|split;[unfold Yj in Object;rewrite(proj1 WORD_ADD_0)in Object;exact Object|exact C]]].
Qed.
Theorem timed_execute_caller {F}(start en:state 64 F):mapped start ->reached QG.entry_call start YiU en ->exists u,reached QG.entry_call start Yoc u/\clock en<=clock u/\
globals en=globals u/\memory en=memory u/\memaddrs en=memaddrs u/\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf2 Ycr6 YlH Ycr7 Decl Parents QG.entry_call start en YiU(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) & ->)]);[discriminate Impossible|].
pose proof(YAr _ _ _ _ Edge)as T;apply bool_decide_spec in Name;subst f.
pose proof(YaU Ycr8(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr9 p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[exact T|repeat split;try reflexivity]].
cbn[extra.OPT_MMAP loc eval]in A;destruct(FLOOKUP(locals u)(strlit "si"))as[tx|]eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr"))as[idx|]eqn:Ix in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(YiU,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
cbn[set_locals locals];rewrite Si;reflexivity.
Qed.
Theorem YdVC {F}(start pub:state 64 F)n:mapped start ->reached QG.entry_call start YtQ pub ->Ya pub(strlit "ntx")n ->exists s si,reached QG.entry_call start Yow s/\clock pub<=clock s/\Ya s(strlit "si")si/\
forall hp fp sp previous,YaK s hp fp sp ->Ybz hp fp sp ->w2n si+8<=w2n hp ->memory s si=panSem.Word previous ->w2n(previous+n2w 40)%w+8<=w2n hp ->Yj s previous 40=panSem.Word n.
Proof.
intros M Site N;destruct(YdVB start pub n M Site N)as(en&si&pl&At&T0&Si&Obj&Count).
destruct(timed_execute_caller start en M At)as(c&Call&T1&_&Mc&_&SiC).
destruct execute_from_setup as(Q&U&Ch&Slot).
destruct(YeG _ _ _ _ start c Q(proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(YeG _ _ _ _ start c U(proj1 M)Z)as(s&Src&Steps).
pose proof(YdV7 _ _ _ _ _ Steps)as T2;pose proof(path_mapped _ _ _ _ M Src)as Ms.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Ms)Steps))as(last&Run&Mg).
change(follows_route(seq_second::seq_second::Y2J)Yow s Yzb c)in Steps.
destruct Steps as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
pose proof(Ymc _ _ _ _ _ _ _ U' Slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest)as Slots.
exists s,si;split;[exact Src|split;[lia|];split;[unfold Ya in*;rewrite SiC,Slots,(Yauj _ _ _ _ _ Alloc)in Si;exact Si|]].
intros hp fp sp previous P O Low Orig Lp;pose proof(Ycr5 s last hp fp sp Ms P O Run)as Frame.
assert(Rel:forall a,w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a Bound;rewrite Mc,<-(f_equal fst Mg:memory last=memory c);apply Frame,Bound).
rewrite(Rel si Low),Orig in Obj;injection Obj as<-;unfold Yj in*;rewrite<-(Rel _ Lp);exact Count.
Qed.
Lemma YdVD {F}(start:state 64 F)lower:mapped start ->YdV8 start lower ->forall u n,reached QG.entry_call start YtQ u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros M Count u n Site Cut N;destruct(YdVC start u n M Site N)as(s&si&At&Late&Si&Transfer).
destruct(Count s si At ltac:(lia)Si)as(hp&fp&sp&pl&P&O&SiFit&Obj&PlFit&k&Cap&Word).
pose proof(Transfer _ _ _ _ P O SiFit Obj PlFit)as Stored;unfold Yj in Stored;rewrite Word in Stored;injection Stored as<-.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia).
change(dimword 64)with 18446744073709551616;change(k<=4294967296)in Cap;lia.
Qed.
Example validation_call_keeps_workspace':keeps_key Yhy YKp YJ2=true/\YkG "validate_header" Yna=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YdVE input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->YdV8 start lower.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YdVA(YdV6 start)lower start M).
- intros s si At Cut Si.
destruct(YdV3 input ctxt s0 k s si lower D At Si Cut Prior Saved)as(pl&hdr&Layout&Digit&Gap&PlHi).
exists pl,YG;split;[exact Layout|].
intros ws Hw;specialize(Digit ws Hw).
rewrite Yq by(pose proof(w2n_lt hdr);lia);lia.
- intros si pl fr s en out ret Vs Sis Entry Layout Above Run.
destruct validation_call_keeps_workspace' as(Keeps&Mark).
destruct(YcyX start s Yna M(Yae _ _ _ D) (YGW _ _ D)Mark Vs)as(ws&Hw&Ws).
assert(Root:reached QG.entry_call start Yxn en)by(eapply Yn;[eapply reached_child;[exact Vs|apply seq_left_run]|exact Entry]).
assert(Wen:FLOOKUP(globals en)Yhy=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ workspace_table_checked YJ2 s Yxn en(proj1(path_mapped _ _ _ _ M Vs))Keeps Entry));exact Ws. }
destruct(Above ws Hw)as(SiAbove&PlAbove).
exact(YdV5 start en out ws si pl fr ret M Root Wen Layout SiAbove PlAbove Run).
Qed.
 
Theorem YdVF input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall u n,reached QG.entry_call start YtQ u ->lower<=clock u ->Ya u(strlit "ntx")n ->w2n n*16+16<dimword 64.
Proof.
intros D start Prior Saved.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
exact(YdVD start lower M(YdVE input ctxt s0 k lower D Prior Saved)).
Qed.
End QagJ.
Module QagK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhm QaO.
Open Scope N_scope.
Import Classical.
Import string.
Import QaN QaO.
Definition bound_shape {F}(s:state 64 F)key sh:=exists v,FLOOKUP(locals s)key=Some v/\ shape_of v=sh.
Definition YdVG key(accept:shape->bool)name actual known:=if bool_decide(key=name:>mlstring)then accept actual else known.
Fixpoint shape_spine(mark:prog 64->bool)key(accept:shape->bool)known p:bool:=if mark p then known else match p with|Dec k actual _ b|DecCall k actual _ _ b=>shape_spine mark key accept(YdVG key accept k actual known)b|Seq a b=>shape_spine mark key accept(known&&framed key a)b|_=>false end.
Lemma YdVH {F} key sh accept k actual known(s t:state 64 F)v:
(forall sh',accept sh'=true ->sh'=sh) ->shape_of v=actual -> (known=true ->bound_shape s key sh) ->YdVG key accept k actual known=true ->bound_shape(set_var k v(set_locals(locals s)t))key sh.
Proof.
intros Sound A Before;unfold YdVG;destruct(bool_decide(key=k))eqn:K.
- apply bool_decide_spec in K;subst k;intro S;apply Sound in S;subst actual.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|congruence].
- intro Live;destruct(Before Live)as(w&W&S);exists w;split;[|exact S].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;assert(bool_decide(key=key)=true)by(apply bool_decide_spec;reflexivity);congruence|exact W].
Qed.
Theorem YdVI {F} mark target(u:state 64 F)p s key sh accept:
(forall sh',accept sh'=true ->sh'=sh) ->caller_path mark target u p s ->forall known,shape_spine mark key accept known p=true ->
(known=true ->bound_shape s key sh) ->bound_shape u key sh.
Proof.
intro Sound;induction 1;intros known Check Live.
- destruct target;cbn[shape_spine]in Check;rewrite H in Check;exact(Live Check).
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
change(set_var k v s)with(set_var k v(set_locals(locals s)s));apply YdVH;auto.
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check).
intros Both;apply andb_true_iff in Both as(K&Frame);destruct(Live K)as(v&V&S).
exists v;split;[rewrite(Ybi _ _ Frame _ _ _ H0 Logic.I);exact V|exact S].
- cbn[shape_spine]in Check;rewrite H in Check;apply(IHcaller_path _ Check);apply YdVH;auto.
Qed.
End QagK.
Module QRb.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QVg QSm Qgo Qbi QaT Qbj QbJ Qbw QaM.
Definition YdVJ(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition outside_transaction f:=Yny f&&negb(bool_decide(f=strlit "process_transaction")).
Definition YdVK:prog 64:=Assign Local(strlit "i")(Const(n2w 0)).
Definition YdVL(p:prog 64):=match p with|Dec k sh e(Seq a(Seq b c))=>Some(k,sh,e,a,b,excludes_site YdVJ outside_transaction c)
|_=>None end.
Definition YdVM:=Some(strlit "stable_lp",One,YdLG,YdVK,YdLM,true).
Example stable_element_paths:forallb(cut_entry YdLD YdVJ(fun _=>true))(functions guestAst)=true/\
Yfc YdLD YdVJ(fun _=>true)Yb4=true/\
Yfc YdLD YdVJ(fun _=>true)YdLJ=false/\
map YdVL(YeY YdLD Yb4)=[YdVM;YdVM] /\
forallb(YaG YdVJ outside_transaction)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdVN p:YdVL p=YdVM ->exists rest,p=Dec(strlit "stable_lp")One YdLG(Seq YdVK(Seq YdLM rest)) /\
excludes_site YdVJ outside_transaction rest=true.
Proof.
destruct p;try discriminate;destruct p;try discriminate;destruct p2;try discriminate.
unfold YdVM;intros E;injection E as -> -> -> -> ->Ex;eauto.
Qed.
Local Opaque Yb4 guestAst Yh.
End QRb.
Module QagL.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QRb QbB.
Inductive receipt_payload:=receipt_first|receipt_second|receipt_log_pointer.
Definition YdVO k:=match k with receipt_log_pointer=>strlit "stable_logs"|_=>strlit "rc" end.
Definition YdVP k:=match k with receipt_log_pointer=>One|_=>Comb[One;One]end.
Definition YdVQ k(p:prog 64):=match k,p with|receipt_first,Store _(RField 0(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_second,Store _(RField 1(Var Local n))=>bool_decide(n=strlit "rc")
|receipt_log_pointer,Store(Var Local x)(Var Local n)=>bool_decide(x=strlit "rl") &&bool_decide(n=strlit "stable_logs")
|_,_=>false end.
Definition YdVR k(p:prog 64):=match p with Seq a b=>YdVQ k a&&negb(YdVQ k b)|_=>false end.
Definition YdVS k s:=match k,s with|receipt_log_pointer,One=>true|receipt_first,Comb[One;One]|receipt_second,Comb[One;One]=>true|_,_=>false end.
Lemma YdVT k sh:YdVS k sh=true ->sh=YdVP k.
Proof. destruct k,sh;cbn[YdVS YdVP];try discriminate;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end;reflexivity. Qed.
Example receipt_payload_sites:forall k,YdL9(YdVQ k)(YdVR k) /\
forallb(YaG(YdVR k)YxP)(functions guestAst)=true/\
checked_spine(YdVR k)YxP Yb4=true/\
shape_spine(YdVR k)(YdVO k)(YdVS k)false Yb4=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YdVU {F}(s u:state 64 F)k a e v:code s=Yh ->reached Yb4 s(Store a e)u ->YdVQ k(Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct(receipt_payload_sites k)as(Origin&Closed&Check&Shape).
destruct(YdLA _ _ _ _ _ Origin C At Mark)as(p&x&Parent&Edge&Seen).
pose proof(YUs _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdVI _ _ _ _ _ _ _ _(YdVT k)Way false Shape ltac:(discriminate))as(raw&Var&Sh).
destruct p;try discriminate Seen;cbn[YdVR]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
destruct k;cbn[YdVQ]in Mark.
all:repeat match type of Mark with context[match ?y with _=>_ end]=>destruct y;try discriminate Mark end.
all:try apply andb_true_iff in Mark as(_&Mark);apply bool_decide_spec in Mark;subst.
all:cbn[YdVO]in Var;cbn[YdVP]in Sh.
1,2:destruct(YHR raw Sh)as(w&z& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
destruct(Yfh raw Sh)as(w& ->);cbn[eval]in V;rewrite Var in V;injection V as<-;eauto.
Qed.
End QagL.
Module QCm.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg.
Definition YP5 high:exp 64:=Op asm.Add([Ya9(strlit "bo")32;Panop Mul[Var Local(strlit "index");Const(n2w 16)]]++
(if high:bool then[Const(n2w 8)]else[])).
Definition YdVV:list(exp 64*exp 64):=
[(YP5 false,RField 0(Var Local(strlit "rc")));
(YP5 true,RField 1(Var Local(strlit "rc")));
(Var Local(strlit "slot"),panLang.Load One(YdLI(strlit "lp")));
(Var Local(strlit "rl"),Var Local(strlit "stable_logs"))].
Definition YdVW p:=YdKx p&&negb(YdLU p||YdL6 p||YdVJ p).
Example remaining_stores_checked:filter YdVW(invariant_sites YKs Yb4) =map(fun ae=>Store(fst ae)(snd ae))YdVV/\
filter YdVJ(invariant_sites YKs Yb4)=[YdLJ].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdVX {F}(s u:state 64 F)a e v:code s=Yh ->reached Yb4 s(Store a e)u ->List.In(a,e)YdVV ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At[E|[E|[E|[E|[]]]]]V;injection E as<- <-.
- exact(YdVU s u receipt_first _ _ v C At eq_refl V).
- exact(YdVU s u receipt_second _ _ v C At eq_refl V).
- exact(Yg4 u _ v V).
- exact(YdVU s u receipt_log_pointer _ _ v C At eq_refl V).
Qed.
End QCm.
Module QagM.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QY0 QlJ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QaAT QPz Qiy QaAU Qae QaU Qaw.
Lemma YdVY {F}:@YQL(strlit "EvmErr")F(Yi guestFn_alloc).
Proof.
apply(YLE _(fun f=>bool_decide(f=strlit "trap_with"))).
- intros F0 f vs b ls rt A L;apply bool_decide_spec in A;subst f;unfold lookup_code in L.
rewrite YNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YbUc|discriminate L].
- vm_compute;reflexivity.
Qed.
Lemma YdVZ {F}:@YQL(strlit "EvmErr")F(Yi guestFn_lst_push).
Proof.
apply(YLE _(fun f=>(bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "memcpy"))%bool)).
- intros F0 f vs b ls rt A L;apply Bool.orb_true_iff in A as[A|A];apply bool_decide_spec in A;subst f;unfold lookup_code in L.
+rewrite Yew in L;destruct(_&&_)%bool in L;[injection L as<- _ _;apply YdVY|discriminate L].
+rewrite(proj2 scan_code_lookup)in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];intros s t err _;exact(YbNc s t _ err).
- vm_compute;reflexivity.
Qed.
Lemma YdVa {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yi guestFn_lst_push,s)=(r,t) ->Yaf r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
cbn[Yaf]in Flow;subst tag;exfalso;exact(YdVZ s t err C E).
Qed.
End QagM.
Module QQS.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QaT QagM QCm QsU QaU.
Definition YIh(stable:bool):=if stable then strlit "rl" else strlit "slot".
Definition YQ8(stable:bool):N:=if stable then 72 else 40.
Definition Y0h stable:list(exp 64):=[Ya9(strlit "bo")(YQ8 stable);Const(n2w 8)].
Definition Y6b stable:exp 64:=if stable:bool then Var Local(strlit "stable_logs")else panLang.Load One(YdLI(strlit "lp")).
Definition YdVb stable:=Store(Var Local(YIh stable))(Y6b stable).
Definition YdVc stable(p:prog 64):=if stable:bool then YdVQ receipt_log_pointer p else
match p with Store(Var Local k)(panLang.Load One(Op asm.Add[Var Local name;_]))=>bool_decide(k=strlit "slot") &&bool_decide(name=strlit "lp")|_=>false end.
Definition YdVd stable(p:prog 64):=match p with Seq a b=>YdVc stable a&&negb(YdVc stable b)|_=>false end.
Definition YdVe(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "lst_push")|_=>false end.
Definition YdVf(p:prog 64):=match p with DecCall k sh f args _=>Some(k,sh,f,args)|_=>None end.
Definition YdVg stable:=Some(YIh stable,One,strlit "lst_push",Y0h stable).
Definition YdVh(p:prog 64):=match p with DecCall _ _ f _ _|Call _ f _=>bool_decide(f=strlit "lst_push")|_=>false end.
Example receipt_push_bindings:map YdVf(filter YdVh(invariant_sites YKs Yb4))=
[YdVg false;YdVg true].
Proof. vm_compute;reflexivity. Qed.
Example pushed_store_origins:forall stable,YdL9(YdVc stable)(YdVd stable) /\
YdL9(YdVd stable)YdVe/\
map YdVf(YeY(Yi4(YdVd stable))Yb4)=
[YdVg stable;YdVg stable].
Proof. destruct stable;vm_compute;repeat split;reflexivity. Qed.
Definition YdVi {F}(s:state 64 F)frame:=forall stable tail u l,reached Yb4 s(DecCall(YIh stable)One(strlit "lst_push")(Y0h stable)tail)u ->eval u(Ya9(strlit "bo")(YQ8 stable))=Some(ValWord l) ->YcMq u l(cells frame).
Lemma YdVj {F}stable(u:state 64 F)b ls rt:code u=Yh ->QJ.entry_call u(strlit "lst_push")(Y0h stable)b ls rt ->exists l,eval u(Ya9(strlit "bo")(YQ8 stable))=Some(ValWord l) /\ b=Yi guestFn_lst_push/\
set_locals ls(dec_clock u)=YLX u l.
Proof.
intros C(vs&A&L&_);cbn[Y0h extra.OPT_MMAP]in A.
destruct(eval u(Ya9(strlit "bo")(YQ8 stable)))as[val|]eqn:E;[|discriminate A].
destruct(Yg4 u _ _ E)as[l ->];injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
exists l;repeat split.
Qed.
Lemma YdVk stable p:YdVf p=YdVg stable ->exists tail,p=DecCall(YIh stable)One(strlit "lst_push")(Y0h stable)tail.
Proof. destruct p;try discriminate;intro E;injection E as -> -> -> ->;eauto. Qed.
Theorem YdVl {F}(s:state 64 F)frame p args:code s=Yh ->YdVi s frame ->List.In p(invariant_sites YKs Yb4) ->YN p(strlit "lst_push")args ->YcF Yb4 s(fun st=>holds frame(memory st))p(strlit "lst_push")args.
Proof.
intros C Slots In Here.
assert(Push:YdVh p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(Member:List.In p(filter YdVh(invariant_sites YKs Yb4)))by(apply filter_In;auto).
pose proof(in_map YdVf _ _ Member)as Sig;rewrite receipt_push_bindings in Sig.
assert(Site:exists stable tail,p=DecCall(YIh stable)One(strlit "lst_push")(Y0h stable)tail).
{ destruct Sig as[E|[E|[]]];[exists false|exists true];apply YdVk;symmetry;exact E. }
destruct Site as(stable&tail& ->);destruct Here as(_& <-).
intros u b ls rt r z At Live Enter Run Flow.
pose proof(YP _ _ C _ _ At)as Cu.
destruct(YdVj stable u b ls rt Cu Enter)as(l&Operand& -> &State).
destruct(YdVa(set_locals ls(dec_clock u))z r Cu Run Flow)as[v ->].
rewrite State in Run;destruct(Slots stable tail u l At Operand z v Run)as(ptr&_&Keep).
apply(holds_local frame(memory u)(memory z));[|exact Live];intros a Own;exact(proj2(Keep a Own)).
Qed.
Theorem YdVm {F}stable(s u:state 64 F)frame dst:code s=Yh ->YdVi s frame ->reached Yb4 s(YdVb stable)u ->eval u(Var Local(YIh stable))=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Proof.
intros C Slots At Addr.
destruct(pushed_store_origins stable)as(First&Second&Shapes).
assert(Mark:YdVc stable(YdVb stable)=true)by(destruct stable;reflexivity).
destruct(YdLA _ _ _ _ _ First C At Mark)as(q&y&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdVd]in Q;apply andb_true_iff in Q as(L&R);apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;try congruence.
assert(SeqMark:YdVd stable(Seq(YdVb stable)q2)=true)by(cbn[YdVd];rewrite Mark,R;reflexivity).
destruct(YdLA _ _ _ _ _ Second C Seen SeqMark)as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdVe]in B;apply bool_decide_spec in B;subst.
assert(Fn:FLOOKUP Yh(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yi guestFn_lst_push,One)))by(vm_compute;reflexivity).
pose proof(YP _ _ C _ _ Prev)as Cx.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as Bad;discriminate Bad end.
- lazymatch type of Prev with reached _ _ ?cmd _=>pose proof(Yc4(Yi4(YdVd stable))_ _ _ cmd C Prev SeqMark)as Mem;pose proof(in_map YdVf _ _ Mem)as Sig;rewrite Shapes in Sig;assert(Eq:YdVf cmd=YdVg stable)by(destruct Sig as[<-|[<-|[]]];reflexivity)end.
injection Eq as Ekey Eshape Eargs;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct(YdVj stable _ _ _ _ Cx H)as(l0&Operand&Body&State);subst;rewrite State in*end.
rewrite Eshape in Prev.
match goal with H:evaluate(Yi guestFn_lst_push,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Slots stable _ _ _ Prev Operand z v H)as(ptr&Value&Keep)end.
rewrite Value in Addr.
cbn[eval set_var set_locals locals]in Addr;rewrite FLOOKUP_UPDATE in Addr;destruct(decide _)in Addr;[injection Addr as<-|contradiction].
intros a A;exact(proj1(Keep a A)).
Qed.
End QQS.
Module QagN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qbt Qag Qax QaAT QY0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section Closed.
Variable tag:mlstring.
Variable allowed:funname->bool.
Definition YdVn(p:prog 64):bool:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>false|panLang.Break|panLang.Continue|Primitive _ _ _=>false|_=>negb(avoids_exception tag(fun _=>false)p)end.
Hypothesis table_closed:forallb(YaG YdVn allowed)(functions guestAst)=true.
Local Lemma YdVo {F} (f:funname)(vs:list(panSem.v 64))b ls rt:
(fun _:funname=>false)f=true ->lookup_code Yh f vs=Some(b,(ls,rt)) ->@YQL tag F b.
Proof. discriminate 1. Qed.
Lemma YdVp {F}(x:prog 64*state 64 F):code(snd x)=Yh ->excludes_site YdVn allowed(fst x)=true ->forall err t,evaluate x<>(Some(Exception tag err),t).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Cs Q err t E.
assert(Desc:forall q u,child_run p st q u ->forall z,evaluate(q,u)<>(Some(Exception tag err),z)).
{ intros q u Step;apply(IH(q,u)(YMs _ _ _ _ Step)).
- exact(YP _ _ Cs _ _(reached_child _ _ _ _ _ _(reached_root p st)Step)).
- exact(YDu _ _ table_closed _ _ _ _ Cs Step Q). }
assert(Leaf:avoids_exception tag(fun _=>false)p=true ->False).
{ intros Safe;exact(@YLE tag(fun _=>false) (@YdVo)F p Safe st t err Cs E). }
clear IH;destruct p;try solve[apply Leaf;cbn[excludes_site YdVn]in Q;rewrite Bool.andb_true_r,Bool.negb_involutive in Q;exact Q].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try discriminate E.
all:try solve[destruct(OPT_MMAP _ _)as[vs|]in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _ _)in E|]|];discriminate E].
- destruct(eval st e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ B).
- destruct(evaluate(p1,st))as[[res|]u]eqn:L.
+injection E as -> <-;exact(Desc _ _(seq_left_run _ _ _)_ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)_ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ E).
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:Z;[|discriminate E].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[[res|]u]eqn:R;[destruct res|];try discriminate E.
all:try solve[injection E as -> -> <-;exact(Desc _ _(while_body_run _ _ _ _ G Nz C)_ R)].
all:exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C R ltac:(auto))_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res as[| | | |val|label exn|event]|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];destruct o as[[[[k name]|]h]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
+pose proof(Desc _ _(called_run o _ _ _ _ _ _ Entry)u)as D.
destruct o as[[dst[[caught[binding body]]|]]|];try solve[injection E as -> ->_;exact(D B)].
destruct(bool_decide(label=caught))eqn:T;[apply bool_decide_spec in T;subst caught|injection E as -> ->_;exact(D B)].
destruct(FLOOKUP(eshapes st)label)as[shape|]eqn:Sh;[|discriminate E].
destruct(_&&_)%bool eqn:Ok in E;[|discriminate E];apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)_ E).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Ent:entry_call st m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];try discriminate E.
+destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent B S T)_ Tail).
+injection E as -> ->_;exact(Desc _ _(bound_run _ _ _ _ _ _ _ _ _ Ent)_ B).
Qed.
End Closed.
End QagN.
Module QSt.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS.
Definition YVv high:=RField(if high:bool then 1 else 0)(Var Local(strlit "rc")):exp 64.
End QSt.
Module QagO.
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
Import QaB QT QU Qbc QdI QgA QQ Qaw QN Qi6 Qae Qad Qbb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation cpbody:=(Yi guestFn_acct_copy).
Lemma YdVq {F}(s t:state 64 F)hp rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yz/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\ YdH s t(w2n hp)56.
Proof.
intros M H Hi Run next;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&last&Args&Look&Alloc&Tail& ->).
change(Some[ValWord(n2w 56)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 56)val(proj1 M)eq_refl Alloc)as(base&Ptr&Grow&Top& -> &Mem&G)end.
change(Yo s base)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Grow Hi).
set(b:=set_var(strlit "b")(ValWord hp)(set_locals(locals s)z))in*.
set(copy:=copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))).
destruct(YaD copy(panLang.Return(Var Local(strlit "b")))b last rv eq_refl Tail)as(u&Write&Ret).
assert(Cb:code b=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
assert(Key:Ya b(strlit "b")hp)by(unfold b;apply YaS).
destruct(QgA.copy_call_range b u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Cb Key eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt next);change(w2n hp+56<=w2n next)in Grow;lia)Write)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YAP copy eq_refl b u _ Cb Write)).
assert(Ku:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Key).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;unfold Ya in Ku;rewrite Ku in Ret;destruct(_<=?_)in Ret;[injection Ret as<- <-|discriminate Ret].
split;[reflexivity|split;[exact(conj Grow Top)|split;[change(globals u=globals s|+(strlit "heap_ptr",ValWord next));rewrite Gu;exact G|intros a Old;change(memory u a=memory s a);rewrite Range by exact Old;exact(f_equal(fun m=>m a)Mem)]]].
Qed.
End QagO.
Module QagP.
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
Import QaB QT QU Qbc QdI QgA QQ Qaw QN Qi6 Qae Qad Qbb.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QagO.
Definition YdVr {F}(s t:state 64 F)(floor next:word 64):=globals t=globals s|+(strlit "heap_ptr",ValWord next) /\forall a,w2n a+8<=w2n floor ->memory t a=memory s a.
Local Abbreviation cpbody:=(Yi guestFn_acct_copy).
Lemma YdVs {F}(s t:state 64 F)hp rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(cpbody,s)=(Some(panSem.Return rv),t) ->let next:=Yab hp(n2w 56)in rv=ValWord hp/\w2n hp+56<=w2n next<=w2n Yz/\YdVr s t hp next.
Proof.
intros M H Hi Run next;destruct(YdVq s t hp rv M H Hi Run)as(R&B&G&Range).
refine(conj R(conj B(conj G _)));intros a Old;exact(Range a(or_introl Old)).
Qed.
End QagP.
Module QagQ.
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
Lemma YdVt {F}(s t:state 64 F)hp:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YY1,s)=(None,t) ->Ya t(strlit "a")hp/\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\YdVr s t hp(Yab hp(n2w 56)).
Proof.
intros M H Hi Run.
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Run)as(pc&ls&rt&rv&z& (vs&A&L&NZ) &Body&Frame&Bind).
assert(Fn:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YdVs en z hp rv M H Hi Body)as(-> &Bound&G&W)end.
split;[unfold Ya;rewrite Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Bound|]].
split;[change(globals(Yl t)=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Frame;exact G|intros a Low;change(memory(Yl t)a=memory s a);rewrite Frame;exact(W a Low)].
Qed.
Lemma YdVu {F} root(start b fin:state 64 F)hp rv:mapped start ->reached root start Yd4b b ->Yo b hp ->w2n hp<=w2n Yz ->evaluate(Yd4b,b)=(Some(panSem.Return rv),fin) ->exists mid post,reached root start YwT mid/\
evaluate(YwT,mid)=(Some(panSem.Return rv),post) /\Yl fin=Yl post/\clock fin=clock post/\
YdVr b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\
memaddrs mid=memaddrs b/\be mid=be b.
Proof.
intros M Next H Hi Rest.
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
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu].
Qed.
End QagQ.
Module QagR.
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
Definition YdVv {F} root(start:state 64 F)body(P Q:state 64 F->Prop):=forall u v rv,reached root start body u ->evaluate(body,u)=(Some(panSem.Return rv),v) ->P u ->Q v.
Definition YdVw {F}(frame:heap_assertion)(s:state 64 F):=holds frame(memory s) /\exists hp,Yo s hp/\owned_below frame hp/\w2n hp<=w2n Yz.
Lemma YdVx {F} root(start mid post:state 64 F)frame rv:mapped start ->YdVv root start commit_body(YdVw frame) (fun s=>holds frame(memory s)) ->reached root start YwT mid ->YdVw frame mid ->evaluate(YwT,mid)=(Some(panSem.Return rv),post) ->holds frame(memory post).
Proof.
intros M Commit At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Yc5 mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj mid _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun Ready)as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
change(holds frame(memory(Yl u)));rewrite Frame;exact Kept.
Qed.
Theorem YdVy {F} root(start:state 64 F)frame:mapped start ->YdVv root start lookup_body(fun s=>holds frame(memory s)) (YdVw frame) ->YdVv root start commit_body(YdVw frame) (fun s=>holds frame(memory s)) ->YdVv root start credit_body(fun s=>holds frame(memory s)) (fun s=>holds frame(memory s)).
Proof.
intros M Lookup Commit s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
destruct(Lookup _ _ _ Enter Look Input)as(Live&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdVu _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&_).
assert(Ready:YdVw frame mid).
{ split;[exact(YbBp frame hp(memory b)(memory mid)W Owned Live)|].
exists(Yab hp(n2w 56));split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[intros a Own;specialize(Owned a Own);lia|lia]]. }
pose proof(YdVx _ _ _ _ _ _ M Commit At Ready After)as Kept.
change(holds frame(memory(Yl t)));rewrite End;change(holds frame(memory(Yl fin)));rewrite Finish;exact Kept.
Qed.
End QagR.
Module QagS.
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
Definition YdVz:=match clear_body with Seq _ q=>q|_=>Skip end.
Definition YdW0:=match YdVz with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YdW1:=match YdW0 with Seq _ q=>q|_=>Skip end.
Definition YdW2:=match YdW1 with Seq _ q=>q|_=>Skip end.
Lemma YdW3 {F}(s t:state 64 F)hp off value frame:mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->owned_below frame hp ->holds frame(memory s) ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->holds frame(memory t) /\globals t=globals s/\Ya t(strlit "a")hp.
Proof.
intros M A Room Owned Live E;destruct(Ybl _ _ _ _ E)as(L&G).
split;[|split;[exact G|unfold Ya;rewrite L;exact A]].
apply(holds_local frame(memory s)(memory t));[|exact Live].
intros x Cell;refine(Yr6 s t _ _ _(w2n hp)M(Ybe _ _ _ _ A)_ E x _).
- rewrite Yq by exact Room;lia.
- specialize(Owned x Cell);lia.
Qed.
Theorem YdW4 {F} root(start:state 64 F)frame:mapped start ->YdVv root start(Yi guestFn_destroy_storage) (fun s=>holds frame(memory s))(fun s=>holds frame(memory s)) ->YdVv root start(Yi guestFn_get_account) (fun s=>holds frame(memory s))(YdVw frame) ->YdVv root start(Yi guestFn_modify_state_commit)(YdVw frame)(fun s=>holds frame(memory s)) ->YdVv root start clear_body(fun s=>holds frame(memory s))(fun s=>holds frame(memory s)).
Proof.
intros M Destroy Lookup Commit s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "destroy_storage")args)YdVz s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Yc5 s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
assert(Lu:holds frame(memory u))by(change(holds frame(memory(Yl u)));rewrite Frame;exact(Destroy _ _ _ Child CallRun Live)).
assert(AtU:reached root start YdVz u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ AtU)Fn2 L)as ->.
destruct(Lookup _ _ _ Enter Look Lu)as(Lz&hp&H&Owned&Hi).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YY1 YdW1 b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdVt b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(Lc:holds frame(memory c))by(exact(YbBp frame hp(memory b)(memory c)W Owned Lz)).
assert(AtC:reached root start YdW1 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaD(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdW2 c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yab hp(n2w 56)))as Limit.
destruct(YdW3 c d hp 0 _ frame(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Owned Lc Zero)as(Ld&Gd&Ad).
assert(AtD:reached root start YdW2 d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaD(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))YwT d fin rv eq_refl More)as(mid&Hash&After).
destruct(YdW3 d mid hp 48 _ frame(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Owned Ld Hash)as(Lm&Gm&_).
assert(At:reached root start YwT mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
assert(Ready:YdVw frame mid).
{ split;[exact Lm|];exists(Yab hp(n2w 56));split;[unfold Yo;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity|split;[intros x Cell;specialize(Owned x Cell);lia|lia]]. }
change(holds frame(memory(Yl t)));rewrite End;exact(YdVx _ _ _ _ _ _ M Commit At Ready After).
Qed.
End QagS.
Module QPw.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU.
Definition YdW5:=map strlit["create_ether";"encode_receipt";"clear_account_preserving_balance"].
Definition YdW6:=map strlit[
"_rlp_validate_items_body";"acct_copy";"acct_empty";"acct_is_empty";"acct_new";
"add_to_bloom";"alloc";"clear_account_preserving_balance";"create_ether";"decode_account_from_leaf";
"destroy_account";"destroy_storage";"encode_logs";"encode_receipt";"get_account";
"get_account_optional";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_del";
"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";
"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";
"jset";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";
"logs_bloom";"logs_encoded_bound";"memcpy";"memeq";"memzero";
"modify_state_commit";"mpt_fail";"record_pre_state_read";"rlp_be_len";"rlp_decode_fully";
"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_fail";"rlp_finish_list";
"rlp_header_len";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_header_len";"rlp_list_to_slices";"rlp_put_be";"rlp_read_length";
"rlp_validate_items";"rlp_write_header";"scratch_alloc";"scratch_mark";"scratch_release";
"set_account";"sk_make";"trap_with";"trie_lookup";"trie_walk";
"u256_add";"u256_is_zero";"ws_account_leaf";"ws_get_account_optional"].
Definition YdW7(f:funname):=existsb(fun k=>bool_decide(f=k))YdW6.
Example checked_receipt_family:forallb(YaG(YdVn(strlit "EvmErr"))YdW7)(functions guestAst)=true/\
forallb YdW7 YdW5=true.
Proof. vm_compute;split;reflexivity. Qed.
End QPw.
Module QiA.
Import Base Classical.
Import panLang.
Import panSem.
Import QJ Qao QaN Qbp Q1S Qbj Qaa.
Local Opaque evaluate.
Section Origin.
Context {F:Type}.
Definition YdW8(p:prog 64)(s:state 64 F)(q:prog 64)(t:state 64 F):=forall site u f args b ls rt,reached q t site u ->YN site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Lemma YeU p(s:state 64 F)site u f args b ls rt:reached p s site u ->YN site f args ->QJ.entry_call u f args b ls rt ->reached p s b(set_locals ls(dec_clock u)).
Proof.
intros At Here Enter;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply reached_child;[exact At|eapply called_run;exact Enter|exact At|eapply bound_run;exact Enter].
Qed.
Lemma Y6Z mark p(s:state 64 F):YdW8 p s(before_mark mark p)s.
Proof.
revert s;induction p;intros origin site0 state0 fn argv body0 vars retshape At Here Enter;cbn[before_mark]in At;destruct(mark _)eqn:Hit in At.
all:try solve[destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&_)];[contradiction|inversion Edge]].
all:try solve[eapply YeU;[exact At|exact Here|exact Enter]].
all:destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(q&z&Edge&Tail)];try contradiction.
all:try solve[eapply reached_child;[apply reached_root|cbn[YN]in Here;destruct Here as[-> ->];eapply bound_run;exact Enter]].
all:inversion Edge;subst.
all:first[eapply Yn;[eapply reached_child;[constructor|eapply dec_run;[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|apply seq_left_run]|eapply YeU;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply seq_right_run;eassumption]|exact(IHp2 _ _ _ _ _ _ _ _ Tail Here Enter)]
|eapply Yn;[eapply reached_child;[constructor|eapply bound_run;eassumption]|eapply YeU;[exact Tail|exact Here|exact Enter]]
|eapply Yn;[eapply reached_child;[constructor|eapply continuation_run;first[eassumption|reflexivity]]|exact(IHp _ _ _ _ _ _ _ _ Tail Here Enter)]].
Qed.
End Origin.
End QiA.
Module QagT.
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
Import QbH QT QagR Qf4 Qdk QaP QQ Qab Qaf Qac QaS Qfc Qew QN QxK Qam.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation empty_body:=(Yi guestFn_acct_empty).
Local Abbreviation Yqr:=(Yi guestFn_get_account).
Definition after_optional:=match Yqr with DecCall _ _ _ _ q=>q|_=>Skip end.
End QagT.
Module QagU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QC9 Qc1 Qc4 Qdx Qeu.
Lemma scoped_sole_parent {F} root mark parent(wrapper u:state 64 F)q:YpW mark parent ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root=true ->mark root=false ->collect_sites(Yi4 mark)root=[] ->code wrapper=Yh ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf2 mark _ _ D P root wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C Visit Here)as I.
unfold YeY in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yi4 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YdW9 {F} root(wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycwe name n seq in
YpW mark seq ->YpW seqmark bind ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root=true ->excludes_site(YhY seqmark(Yi4 seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->collect_sites(Yi4 mark)root=[] ->collect_sites(Yi4 seqmark)root=[] ->YC0 root=true ->tail<>call ->Yi guestFn_alloc<>seq ->n<dimword 64 ->code wrapper=Yh ->YjJ(Yky floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Floor At.
destruct(scoped_sole_parent root mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(scoped_sole_parent root seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en&Alloc&Step).
destruct(Yph allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,Ycwe in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import Qkj QaeN.
End QagU.
Module QED.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qao Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ Qbr QU QaP QgO QaT QbC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QDr QagU Qkj Qkc Qag QdJ Qdx Qc4 QcG.
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Definition YdWA f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"_rlp_validate_items_body";"alloc";"decode_account_from_leaf";"get_account_optional";"get_pre_state_account_optional";
"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";
"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";
"memeq";"memzero";"mpt_fail";"record_pre_state_read";"rlp_decode_fully";
"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";
"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";
"scratch_mark";"scratch_release";"trap_with";"trie_lookup";"trie_walk";
"ws_account_leaf";"ws_get_account_optional"]).
Example only_lookup_hash:forallb(YaG YbpJ YdWA)(functions guestAst)=true/\
excludes_site YbpJ YdWA query=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdWB {F}(s:state 64 F)(base:word 64):=w2n YG<=w2n base/\
Yb5 s Yc9 Yc8 YG.
Example fixed_receipt_sponge:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->keeps_key k YTe Ybf=true/\keeps_key k YTe Yb4=true/\YbKm k=true.
Proof. intros k[<-|[<-|[]]];vm_compute;repeat split;reflexivity. Qed.
Theorem YdWC {F}(start wrapper ret:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybf wrapper ->evaluate(Ybf,wrapper)=(Some(panSem.Return(ValWord base)),ret) ->YdWB ret base.
Proof.
intros M B Enter Run;pose proof(YP _ _(proj1 M)_ _ Enter)as C.
destruct(YAW _ _ _ C Run)as(out&V&Hp&_);unfold ValWord in V;injection V as<-.
destruct(YdKH start wrapper base M B Enter Hp)as(Floor&Layout).
destruct(Layout _ _(reached_root _ _))as(St&Pad&Rest).
assert(Keep:forall k,List.In k(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals ret)k=FLOOKUP(globals wrapper)k).
{ intros k Name;destruct(fixed_receipt_sponge k Name)as(G&_&T);exact(Yar _ _ T(Ybf,wrapper)C G _ _ Run). }
split;[exact Floor|unfold Yb5;rewrite(Keep _ ltac:(left;reflexivity)),(Keep _ ltac:(right;left;reflexivity));auto].
Qed.
Lemma YdWD p:hash_site p=true ->p=YJ5.
Proof.
destruct p;try discriminate 1;unfold hash_site;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate 1 end.
intro H;repeat rewrite Bool.andb_true_iff in H;destruct H as(((F&A) &N) &H);apply bool_decide_spec in F,A,N,H;subst;reflexivity.
Qed.
End QED.
Module QagV.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Local Abbreviation nib:=(Yi guestFn_key_to_nibbles).
Example lookup_nibble_arguments:forallb(YaG YboS YdW7)(functions guestAst)=true/\
excludes_site YboS YdW7 query=true/\keeps_key YaH Ys1 Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QagV.
Module QvE.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN Qbp QJ Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YBb {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\clock t=clock u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Import QfZ.
End QvE.
Module QQi.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC.
Definition YdWE:=match Yi guestFn_lst_push with|Dec _ _ _(Dec _ _ _(Seq(If _ yes _)_))=>yes|_=>panLang.Skip end.
Local Lemma split_normal {F} p q(s t:state 64 F):evaluate(Seq p q,s)=(None,t) ->exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(None,t).
Proof. rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(p,s))as[[r|]u]eqn:E;[discriminate|eauto]. Qed.
Theorem YdWF {F}(s t:state 64 F)l hp count:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->Ya s(strlit "esz")(n2w 8) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdWE,s)=(None,t) ->Yj t l 0=panSem.Word hp/\Yj t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdWE Yi guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(8*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w 8:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(8*count*2))));now rewrite !word_mul_n2w);destruct(YcUo s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by lia.
destruct(split_normal _ _ _ _ Tail)as(u&Copy&Stores);destruct(split_normal _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w 8) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(8*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w 8:word 64)*n2w count)%w))=Some(ValWord(n2w(8*count))));now rewrite word_mul_n2w);destruct(copy_call_range b u dst src len hp(8*count) (proj1 Mb)Np Len ltac:(change(w2n(Yab hp(n2w(8*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbK u v _(Var Local(strlit "np"))_ hp(Ybe u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybl _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbK _ _ _ _ _ _(Ybe v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcQ;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybl _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QQi.
Module QagW.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QQi QaB.
Theorem YdWG {F}(s t:state 64 F)l hp count rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->evaluate(Yi guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\Yj t l 0=panSem.Word hp/\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w 8:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(Ytb s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(Ytb one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YdWF entry g l hp count M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbK _ _ _ _ _ _(Ybe g _ l(n2w 8)Lg) (Ybe g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(Ytb u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
Theorem YdWH {F}(s t:state 64 F)l hp count rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*count<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 8) ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->evaluate(Yi guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w 8)%w/\w2n hp+16*count<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+8*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
destruct(YdWG s t l hp count rv M H Lim Room List Size N Cap Run)as(Ptr&_&_&_&Span&Keep);auto.
Qed.
End QagW.
Module QOg.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QagW QaP.
Definition YdWI(l hp:word 64)(count:N):footprint:=fun a=>
(exists i,List.In i[0;8;16] /\a=(l+n2w i)%w) \/
(w2n hp<w2n a+8/\w2n a<w2n hp+8*(count+1)).
Definition YdWJ(l data n:word 64):footprint:=fun a=>a=(l+n2w 8)%w \/a=(data+n*n2w 8)%w.
Lemma YdWK {F}(s:state 64 F)l data hp count cap P:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*cap<dimword 64 ->count<=cap ->Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w cap) ->
(count<cap ->Yin P(YdWJ l data(n2w count))) ->
(count=cap ->w2n hp+16*count<=w2n Yz ->Yin P(YdWI l hp count)) ->YcMq s l P.
Proof.
intros M H Limit Size Fit Base N Cap Spare Grow z rv Run;set(en:=YLX s l)in*.
destruct(N.lt_ge_cases count cap)as[Room|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMo en z l data(n2w count) (n2w cap) (n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &_&Keep).
exists(data+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Spare Room a Read);split;[intro Eq;apply Spare;now right|apply Keep;intro Eq;apply Spare;now left]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YdWH en z l hp count rv M H Limit Size eq_refl eq_refl N Cap Run)as(-> &Span&Keep).
assert(Addr:w2n(hp+n2w count*n2w 8)%w=w2n hp+count*8)by(rewrite word_mul_n2w,Yq by(pose proof(w2n_lt Yz);lia);reflexivity).
exists(hp+n2w count*n2w 8)%w;split;[reflexivity|intros a Read;specialize(Grow eq_refl Span a Read);split].
+intro Eq;subst a;apply Grow;right;rewrite Addr;lia.
+apply Keep;[destruct(N.le_gt_cases(w2n a+8)(w2n hp));[auto|right;apply NNPP;intro No;apply Grow;right;lia]|].
intros i I Eq;apply Grow;left;exists i;auto.
Qed.
End QOg.
Module Qf7.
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
Import QN QT QU Qak QY QaY QaG QaL Qlk Qa5 QjU.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QsU QMh Qaw QQ Qae Qad QgA Qbb Qpm QZ Qay QaC QagW QOg QaP.
Definition Yfg {F}(s:state 64 F)l data count cap:=Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word(n2w count) /\Yj s l 16=panSem.Word(n2w cap).
Theorem YdWL {F}(s t:state 64 F)l data hp count cap rv:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->16*cap<dimword 64 ->count<=cap ->Yfg s l data count cap ->evaluate(Yi guestFn_lst_push,YLX s l)=(Some(panSem.Return rv),t) ->let spare:=count<?cap in let base:=if spare then data else hp in let capacity:=if spare then cap else 2*cap in
rv=ValWord(base+n2w count*n2w 8)%w/\Yfg t l base(count+1)capacity/\
(spare=false ->w2n hp+16*cap<=w2n Yz).
Proof.
intros M Hp Limit Size Fit(Base&N&Cap)Run;cbn zeta;set(en:=YLX s l)in*.
destruct(count<?cap)eqn:Room.
- apply N.ltb_lt in Room.
assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;lia).
destruct(YcMo en t l data(n2w count)(n2w cap)(n2w 8)rv eq_refl eq_refl Base N Cap Lt Run)as(-> &Count&Keep).
split;[reflexivity|split;[|discriminate]];unfold Yfg;rewrite<-word_add_n2w;split;[|split;[exact Count|]];unfold Yj;rewrite Keep;[exact Base|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate|exact Cap|intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate].
- apply N.ltb_ge in Room;assert(Eq:count=cap)by lia;subst cap.
destruct(YdWG en t l hp count rv M Hp Limit Size eq_refl eq_refl N Cap Run)as(-> &B&C&K&Span&_).
unfold Yfg;rewrite(N.mul_comm 2 count);auto.
Qed.
End Qf7.
Module QtX.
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
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QSt QOg Qf7 QsU.
Definition YdWM(out base:word 64)bytes:=
(w2n base+bytes<=w2n out \/w2n out+96<=w2n base) /\w2n base+bytes<=w2n Yz.
Example push_excludes_heap_writers:forallb(YaG YdVe QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QtX.
Module QagX.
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
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Definition YdWN:=outside_names(map strlit["execute_block";"process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example receipt_key_checks:forallb(cut_entry Yd4 YbiM YdWN)(functions guestAst)=true/\
Yfc Yd4 YbiM YdWN QG.entry_call=true/\
Yfc Yd4 YbiM YdWN Ybf=false/\
keeps_key sk_key Ydm Ybf=true/\ keeps_key sk_key Ydm Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y9b {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start Ybf en ->exists st,reached QG.entry_call start Yeo st/\reached Yeo st Ybf en.
Proof.
intros C Enter;destruct receipt_key_checks as(Closed&Init&Bad&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad Enter)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
exists st;auto.
Qed.
End QagX.
Module QagY.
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
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Definition YdWO(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "htab_set")
|DecCall k _ f _ _=>bool_decide(k=strlit "old") &&bool_decide(f=strlit "htab_get")
|_=>false end.
End QagY.
Module QagZ.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QU QdU QdS Qri Qa0 QcX QN QT Qc5.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YdWP:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Definition YdWQ:=panLang.RStruct[YdWP;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdWR:=panLang.RStruct[loc "start";loc "w"].
Lemma YdWS {F} g val(s t:state 64 F)buf w ret:Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "w")w ->evaluate(Seq(If g(Seq(StoreByte YdWP val)(panLang.Return YdWQ))Skip)
(panLang.Return YdWR),s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(w+n2w 1)%w] \/ret=panSem.RStruct[ValWord(buf+n2w 1)%w;ValWord w].
Proof.
intros Start Width Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;right;pose proof(Yt3 _ _ _ _ Run)as R.
cbn[YdWR eval OPT_MMAP loc]in R;rewrite Start,Width in R;injection R as<-;reflexivity. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb90 _ _ _ _ _ _ Body)as(u&Put&R).
pose proof(Yt3 _ _ _ _ R)as E;pose proof(Yb91 _ _ _ _ Put)as L.
left;cbn[YdWQ YdWP eval OPT_MMAP loc]in E;rewrite L,Start,Width in E.
change(Some(panSem.RStruct[ValWord((buf+n2w 1)-n2w 1)%w;ValWord(w+(n2w 1+n2w 0))%w])=Some ret)in E.
rewrite WORD_ADD_SUB,(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
- destruct(Ya3 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u YdWQ);[destruct(_<=?_)|];discriminate Bad.
Qed.
Import Parameters.
Definition YdWT(buf:word 64)(yes no:exp 64)ret:Prop:=yes=YdWQ ->no=YdWR ->64<=w2n buf ->exists ptr n,(ptr=buf \/ptr=(buf+n2w 1)%w) /\1<=n<=heapEnd/\
ret=panSem.RStruct[ValWord ptr;ValWord(n2w n)].
End QagZ.
Module Qaga.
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
Definition YdWU:=While(Cmp asm.Less(loc "i")(loc "n"))YdUH.
Definition YdWV {F}(s t:state 64 F)base:=mapped t/\exists next,Ya t(strlit "q")next/\
base<=w2n next<=heapEnd+49/\globals t=globals s/\older_words s t base.
Theorem YdWW {F}(s t:state 64 F)q:mapped s ->Ya s(strlit "q")q ->w2n q<=heapEnd+49 ->evaluate(YdWU,s)=(None,t) ->YdWV s t(w2n q).
Proof.
intros M Q Fit;apply(Ybn2(fun u=>YdWV s u(w2n q))_ YdUH).
- reflexivity.
- intros;assumption.
- intros u v(Mu&p&P&Bound&G&Old)Run.
destruct(YdUV u v p Mu P(proj2 Bound)Run)as(next&N&Range&Gv&Mem).
split;[exact(YQ _ _ _ _ Run Mu)|exists next;split;[exact N|split;[lia|split;[congruence|]]]].
intros a A;rewrite Mem by lia;exact(Old a A).
- split;[exact M|exists q;repeat split;try assumption;try lia;intros;reflexivity].
Qed.
Definition YdWX:=DecCall(strlit "total")One(strlit "rlp_finish_list")[loc "dst";loc "q"](panLang.Return(loc "total")).
Theorem YdWY {F}(s t:state 64 F)dst ret:mapped s ->Ya s(strlit "dst")dst ->w2n dst<=heapEnd+40 ->evaluate(Yi guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->exists size,1<=size/\w2n dst+size<=heapEnd+49/\ret=ValWord(n2w size) /\globals t=globals s/\older_words s t(w2n dst).
Proof.
intros M D Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybe _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&_&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdWU YdWX,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(Ydv YdWU YdWX head z3 ret(fun a b w E=>YfT YdWU eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yq;lia).
destruct(YdWW head v base M Q ltac:(lia)Loop)as(Mv&endp&E&Bound&Gv&Mem).
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybi(strlit "dst")YdWU eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yi guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdUD entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=Ykv(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl7 _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbH6(n2w payload));exists size;split;[unfold size;lia|split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(left;lia);apply Mem;lia.
Qed.
End Qaga.
Module Qagb.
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
Import Qag7 Qds QaO Qay QaY Qak Qaga QdS Qri.
Definition YdWZ:exp 64:=Op asm.Sub[loc "start";Const(n2w 1)].
Lemma YdWa {F} g val yes no(s t:state 64 F)buf ret:Ya s(strlit "start")(buf+n2w 1)%w ->evaluate(Seq(If g(Seq(StoreByte YdWZ val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->globals t=globals s/\older_words s t(w2n buf).
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb90 _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdWZ=Some(ValWord buf))by(unfold YdWZ;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YEV _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|intros a Low;apply W;left;exact Low].
- destruct(Ya3 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Definition YdWb:=YNk(strlit "rlp_encode_bytes")[loc "p";loc "bloom";Const(n2w 256)].
Definition YdWc:=YNk(strlit "encode_logs")[loc "p";loc "logs"].
Lemma YdWd {F}(s t:state 64 F)p:mapped s ->Ya s(strlit "p")p ->w2n p<=heapEnd+40 ->evaluate(YdWc,s)=(None,t) ->exists size,Ya t(strlit "w")(n2w size) /\1<=size/\w2n p+size<=heapEnd+49/\globals t=globals s/\older_words s t(w2n p) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Fit Call;destruct(YbEd _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;destruct(eval s(loc "logs"))as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yi guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdWY entry z p val M D Fit Run)as(k&Lo&End& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact End|split;[exact G|split;[exact W|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qagb.
Module Qagc.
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
Import Qag7 Qds QaO Qay QaY Qak Qaga QdS Qri Qagb.
Definition YdWe(g yes no:exp 64):prog 64:=Seq YdWb(Seq(YdUO "p" "p")(Seq YdWc(Seq(YdUO "p" "p")
(Seq(YdUR "start" "p")(Seq(If g(Seq(StoreByte YdWZ(loc "tx_type"))(panLang.Return yes))Skip)(panLang.Return no)))))).
Theorem YdWf {F}(s t:state 64 F)buf p g yes no ret:mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdWe g yes no,s)=(Some(panSem.Return ret),t) ->YdWT buf yes no ret/\
(globals t=globals s/\older_words s t(w2n buf)).
Proof.
intros M S P Low Fit Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaD YdWb _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(YdUF s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A&La).
unfold YbHE in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdUP "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yq;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaD YdWc _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YQ _ _ _ _ Bloom M).
destruct(YdWd b c pb Ma B ltac:(lia)Logs)as(k&Wc&K&Bound&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdUP "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yq;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
destruct(YaD(YdUR "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(YdUE d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YQ _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
split.
{ intros -> ->Floor.
destruct(YdWS g(loc "tx_type")e t buf(n2w h)ret Se We Tag)as[Yes|No].
- exists buf,(h+1);split;[left;reflexivity|split;[lia|now rewrite word_add_n2w in Yes]].
- exists(buf+n2w 1)%w,h;split;[right;reflexivity|split;[lia|exact No]]. }
destruct(YdWa _ _ _ _ e t buf ret Se Tag)as(Gt&W).
split;[exact(eq_trans Gt(eq_trans Ge(eq_trans Gc Ga)))|intros addr Old;rewrite W,Keep by lia;change(memory c addr=memory s addr);rewrite C by lia;apply A;lia].
Qed.
End Qagc.
Module Qagd.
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
Definition YdWg:=discard "logs_bloom"[loc "logs";loc "bloom"].
Definition YdWh g y no:=DecCall(strlit "bloom")One(strlit "alloc")[Const(n2w 256)]
(Seq YdWg(YdWe g y no)).
Lemma YdWi {F}(s t:state 64 F)hp buf p st pad front g y no ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=heapEnd+31 ->evaluate(YdWh g y no,s)=(Some(panSem.Return ret),t) ->YdWT buf y no ret/\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n buf ->memory t addr=memory s addr).
Proof.
intros M H Fit S Start P Older Lo Bound Run.
destruct(Ycce s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaD YdWg _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb5 b st pad front)by(unfold Yb5 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Call Mb).
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_& ->).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;destruct(FLOOKUP(locals b)(strlit "logs"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yi guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yz<=heapEnd)by(vm_compute;discriminate||reflexivity).
destruct(YdWf _ fin buf p g y no ret Mu Sb Pb Lo Bound Tail)as(Result&_&W);split;[exact Result|].
intros a High Low;rewrite Last,W by exact Low;change(memory z a=memory s a).
rewrite(YdUg entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia));exact(f_equal(fun m=>m a)Mem).
Qed.
End Qagd.
Module Qage.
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
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb.
Definition YdWj n:=Seq(StoreByte(loc "p")(Const(n2w n)))(Assign Local(strlit "w")(Const(n2w 1))).
Definition YdWk g:=If g(YdWj 1)(YdWj 128).
Lemma YdWl {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->evaluate(YdWk g,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p).
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdWj n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\older_words s t(w2n p)).
{ intros n E;destruct(Ya3 _ _ _ _ E)as(u&Put&SetW);destruct(YcY _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YEV(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|intros a Low;apply W;left;exact Low]]. }
rewrite evaluate_eqn in Run;cbn[YdWk evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Lemma YdWm {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Definition receipt_fields guard g yes no:=Seq(YdWk guard)(Seq(YdUO "p" "p")
(Seq(YNk(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])(Seq(YdUO "p" "p")(YdWh g yes no)))).
Theorem YdWn {F}(s t:state 64 F)buf hp st pad front guard g yes no ret:mapped s ->Yo s hp ->w2n buf<=w2n hp<=w2n Yz ->Yb5 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->YdWT buf yes no ret/\
(forall a,w2n front<=w2n a ->w2n a+8<=w2n buf ->memory t a=memory s a).
Proof.
intros M H Room S St P Run;assert(Phys:w2n Yz+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yq;lia).
destruct(Ydv(YdWk guard)_ _ _ _(fun a b w E=>YfT(YdWk guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YdWl s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdUP "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yq;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaD(YNk(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaD(YdUO "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(YZk(loc "cumulative_gas"),v)=(None,y))by(exact(YdWm _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Status M).
destruct(YbEK v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yq;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybi(strlit "start")(YZk(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yo y hp)by(unfold Yo;rewrite Gy';exact H).
assert(Layout:Yb5 y st pad front)by(unfold Yb5;rewrite Gy';exact S).
destruct(YdWi y t hp buf _ st pad front g yes no ret(YQ _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Scope)as[Result Frame];split;[exact Result|].
intros a High Low;rewrite(Frame a High Low).
rewrite Area by(left;lia);apply W;lia.
Qed.
End Qage.
Module QUI.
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
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc Qagd Qag6 Qagb Qage Qbe Qtl.
Definition YdWo:=Op asm.Add[loc "bound";Const(n2w 400)].
Definition YdWp k:=Cmp asm.NotEqual(loc k)(Const(n2w 0)).
Definition YdWq:=panLang.RStruct[YdWZ;Op asm.Add[loc "w";Const(n2w 1)]].
Definition YdWr:=panLang.RStruct[loc "start";loc "w"].
Theorem YdWs {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->evaluate(Yi guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->YdWT hp YdWq YdWr ret/\
(forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M H Fit S Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&_&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YQ _ _ _ _ Bound M).
assert(Hb:Yo b hp)by(unfold Yo;change(globals b)with(globals mid);rewrite G;exact H).
assert(Size:exists w,eval b YdWo=Some(ValWord w)).
{ destruct(Ybb _ _ _ _ _ _ _ _ Alloc)as(vs' &pc' &ls' &sh' &val' &mid' &last' &A&_).
change(OPT_MMAP(eval b)[YdWo]=Some vs')in A;cbn[OPT_MMAP]in A;destruct(eval b YdWo)as[x|]eqn:E;[|discriminate A].
destruct(YbCh b YdWo x eq_refl E)as(w& ->);exists w;reflexivity. }
destruct Size as(size&Sz).
destruct(Ycce b last(strlit "buf")YdWo _(w2n size)hp ret Mb Hb Fit(w2n_lt size)ltac:(rewrite n2w_w2n;exact Sz)Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb5 c st pad front)by(unfold Yb5 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybe _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybe _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdWp "succeeded")(YdWp "tx_type")YdWq YdWr,head)=(Some(panSem.Return ret),z2))in Fields.
destruct(YdWn head z2 hp _ st pad front _ _ _ _ ret Mc Hc ltac:(lia)Layout A P Fields)as[Result Frame].
split;[exact Result|].
intros addr High Low;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr High Low).
change(memory c addr=memory s addr);rewrite Mcb;exact(f_equal(fun m=>m addr)Mem).
Qed.
Theorem YdWt {F}(s t:state 64 F)hp st pad front ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad front ->evaluate(Yi guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M H Fit S Run;exact(proj2(YdWs s t hp st pad front ret M H Fit S Run)).
Qed.
End QUI.
Module Qagf.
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
Import Qax Qc1 QcG Qqp Qco Qrh Qcs QbL Qeu Qc4 ProtectedGlobal QaM Qdx Qmd Qfl QaeN.
Import QED QUI QPw Qkc Qag Qcd Qan QSt QiA QaP.
Definition YdWu(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "logs_encoded_bound")|_=>false end.
Example receipt_encoder_observed:forallb(YaG YdWu QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
End Qagf.
Module Q3z.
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
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Definition YdWv(p:prog 64):=match p with|Seq(Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global k;Const n]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(k=strlit "ts") &&bool_decide(n=n2w 16)
|_=>false end.
Definition YdWw f:=bool_decide(f=strlit "get_account_optional").
Example optional_query_origin:forallb(YqQ YdWv YdWw)(functions guestAst)=true/\
forallb(YaG(YhY YdWv(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YdWv query=true/\excludes_site(YhY YdWv(fun _=>false))(fun _=>true)Yb4=true/\
YdWv Yb4=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdWx {F}(start caller en:state 64 F):code start=Yh ->reached QG.entry_call start Yeu caller ->reached Yb4 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct optional_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YP _ _ C _ _ Root)as Cc.
destruct(Yf2 YdWv(fun _=>false)YdWw Decl Parents Yb4 caller en query Cc Good Off At Mark)as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(Yn _ _ _ _ _ _ Root(Y6Z YJd Yeu caller p u f args query ls rt Visit Here Enter)).
Qed.
End Q3z.
Module Qagg.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Import Qad QDq QbG QDw Qya Qai QbE QyF Qvu QfZ Qvr QEf Q3z QvE QagU Qkj Qcf Qa4 Qau QAm Q1V QaN Qbp Qcw Qab Qdx Qc4 Qeu QaeN Qc1.
Lemma YdWy {F}(s:state 64 F)args b ls rt dst:code s=Yh ->Ya s(strlit "a")dst ->YN YvV(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst.
Proof.
intros C A Here Enter.
cbn[YN]in Here;destruct Here as[_<-].
destruct Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yi guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite<-Vals in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.
End Qagg.
Module Qagh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaO Qax Qbj Qbw Qbu QdN Qah Qao.
Section LeafPrefix.
Variables(leaf_mark:prog 64->bool)(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:funname->bool).
Fixpoint leaf_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else if mark p&&leaf_mark p then true else match p with|Dec _ _ _ b=>leaf_prefix_check b|Seq a b=>leaf_prefix_check a&&leaf_prefix_check b&&(excludes_site mark allow b||YeN leaf callee a)
|If _ a b=>leaf_prefix_check a&&leaf_prefix_check b|DecCall _ _ f _ b=>allow f&&callee f&&leaf_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yd0 root start P p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcF root start P p f args.
Hypothesis closed:forallb(YaG mark allow)(functions guestAst)=true.
Hypothesis childless:forall p,leaf_mark p=true ->forall(s u:state 64 F)q,~child_run p s q u.
Theorem YdWz p:leaf_prefix_check p=true ->forall s q t,code s=Yh ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[leaf_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _ C Safe At);congruence];try(match type of Check with context[if ?test then _ else _]=>destruct test eqn:Marked end;
[apply andb_true_iff in Marked as(_&Childless);destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&_)];[exact Init|exfalso;exact(childless _ Childless _ _ _ Edge)]|]);try discriminate Check;destruct(Ya2 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(Yfi _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaU mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(Yyp root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Paid) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaU mark allow closed _ _ _ _ Cu Off Tail);congruence.
+eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End LeafPrefix.
End Qagh.
Module QAt.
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
 
Definition YdX0(p:prog 64):=match p with panLang.Store _(RField i(Var Local k))=>bool_decide(k=strlit "rc") &&(N.eqb i 0||N.eqb i 1)|_=>false end.
Definition YdX1 f:=negb(existsb(fun n=>bool_decide(f=strlit n))
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"verify_stateless_new_payload";"run_attempt";"execute_block";"process_transaction"]).
Definition counter_store(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Global k;panLang.Const c])(Op _ _)=>bool_decide(k=strlit "bo") &&existsb(fun n=>bool_decide(c=n2w n))[0;8;16;48]
|_=>false end.
Definition YdX2 p:=counter_store p||YdX0 p||arithmetic_read_only YYy p.
Definition YdX3 f:=YYy f||YSL f||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"].
Example field_prefix_checked:forallb(YaG YdX0 YdX1)(functions guestAst)=true/\
leaf_prefix_check YdX0 YdX0 YdX1 YdX2 YdX3 Yb4=true/\
YdX0(panLang.Store(YP5 false)(YVv false))=true/\
YdX0(panLang.Store(YP5 true)(YVv true))=true/\
keeps_key(strlit "bo")Yny Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdX4 p:counter_store p=true ->exists n o args,p=panLang.Store(Op asm.Add[Var Global(strlit "bo");panLang.Const(n2w n)])(Op o args) /\List.In n[0;8;16;48].
Proof.
unfold counter_store;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;try discriminate.
intro K;apply andb_true_iff in K as[Kb Kc];apply bool_decide_spec in Kb;subst.
apply existsb_exists in Kc as(n&In&Kc);apply bool_decide_spec in Kc;subst.
eexists _,_,_;split;[reflexivity|exact In].
Qed.
Example encoder_entry_marked:YdWu(Yi guestFn_encode_receipt)=true.
Proof. vm_compute;reflexivity. Qed.
Example list_entry_marked:Ybib(Yi guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdX5 {G}(u:state 64 G)args ls rt err v:code u=Yh ->QJ.entry_call u(strlit "encode_receipt")args(Yi guestFn_encode_receipt)ls rt ->evaluate(Yi guestFn_encode_receipt,set_locals ls(dec_clock u))<>(Some(Exception(strlit "EvmErr")err),v).
Proof.
intros Cu Enter E.
destruct checked_receipt_family as(Closed&Roots).
assert(Member:YdW7(strlit "encode_receipt")=true)by(vm_compute;reflexivity).
pose proof(Yer _ _ Closed u _ args _ ls rt Cu Enter Member)as Good.
exact(YdVp _ _ Closed(Yi guestFn_encode_receipt,set_locals ls(dec_clock u))Cu Good err v E).
Qed.
Lemma YdX6 {G}(s u:state 64 G)a e v:code s=Yh ->reached Yb4 s(panLang.Store a e)u ->YdX0(panLang.Store a e)=true ->eval u e=Some v ->exists w,v=ValWord w.
Proof.
intros C At Mark V;destruct e;try discriminate Mark;destruct e;try discriminate Mark;destruct v0;try discriminate Mark.
cbn[YdX0]in Mark;apply andb_true_iff in Mark as[K I];apply bool_decide_spec in K;subst.
apply orb_true_iff in I as[I|I];apply N.eqb_eq in I;subst.
- exact(YdVU s u receipt_first _ _ v C At eq_refl V).
- exact(YdVU s u receipt_second _ _ v C At eq_refl V).
Qed.
Section Field.
Context {F:Type}(s:state 64 F)(bo arr out:word 64).
Definition field_word(st:state 64 F):=memory st(bo+n2w 32)%w=panSem.Word arr.
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Old:w2n bo+88<=w2n out.
Hypothesis Fit:w2n out+96<=dimword 64.
Hypothesis Floor:YjJ(Yky(w2n out+96))s.
Hypothesis Sponge:YdWB s out.
Hypothesis Front:w2n YG<=w2n bo.
Lemma YdX7 p:counter_store p=true ->Yd0 Yb4 s field_word p.
Proof.
intros K u r v At Live W _.
destruct(YdX4 p K)as(n&o0&l0& -> &In).
assert(Small:n<=48)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
assert(Diff:n<>32)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate).
pose proof(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold field_word in*;rewrite<-Live.
pose proof(YdC u(strlit "bo")bo n Name)as A;unfold Yfs in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yxh u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbK _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
Qed.
Lemma YdX8(x y:state 64 F):Yy y=Yy x ->field_word x ->field_word y.
Proof. intros Eq;unfold field_word;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YdX9 a:a=(bo+n2w 32)%w ->w2n a+8<=w2n out/\w2n YG<=w2n a.
Proof. intros ->;rewrite Yq by lia;lia. Qed.
Lemma YdXA p args:YN p(strlit "lst_new")args ->YcF Yb4 s field_word p(strlit "lst_new")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb4 s(Yi guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(Yph _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Re list_entry_marked)as(hp&Heap&Low&Limit).
unfold field_word in*;rewrite(YdL2 en v hp r(bo+n2w 32)%w(path_mapped _ _ _ _ M Re)Heap Limit ltac:(pose proof(YdX9 _ eq_refl);lia)E).
exact Live.
Qed.
Lemma YdXB en:reached Yb4 s(Yi guestFn_encode_receipt)en ->FLOOKUP(globals en)(strlit "keccak_st")=FLOOKUP(globals s)(strlit "keccak_st") /\FLOOKUP(globals en)(strlit "keccak_pad")=FLOOKUP(globals s)(strlit "keccak_pad").
Proof.
intros Re;split;[destruct(fixed_receipt_sponge(strlit "keccak_st")ltac:(cbn;auto))as(_&Q&T)|destruct(fixed_receipt_sponge(strlit "keccak_pad")ltac:(cbn;auto))as(_&Q&T)];exact(proj2(Yal _ _ T _ s _ en(proj1 M)Q Re)).
Qed.
Lemma YdXC en:reached Yb4 s(Yi guestFn_encode_receipt)en ->Yb5 s Yc9 Yc8 YG ->Yb5 en Yc9 Yc8 YG.
Proof.
intros Re(S&P&Rest);destruct(YdXB en Re)as(K1&K2).
split;[rewrite K1;exact S|split;[rewrite K2;exact P|exact Rest]].
Qed.
Lemma YdXD en:reached Yb4 s(Yi guestFn_encode_receipt)en ->exists hp,Yo en hp/\w2n out+96<=w2n hp/\w2n hp<=w2n Yz.
Proof.
intros Re;destruct(Yph YdWu Yb4 s en(Yi guestFn_encode_receipt)_ receipt_encoder_observed(proj1 M)receipt_heap_track Floor Re encoder_entry_marked)as(hp&H&Low&Hi).
exists hp;auto.
Qed.
Lemma YdXE en v rv:reached Yb4 s(Yi guestFn_encode_receipt)en ->evaluate(Yi guestFn_encode_receipt,en)=(Some(panSem.Return rv),v) ->field_word en ->field_word v.
Proof.
intros Re E Live.
destruct(YdXD en Re)as(hp&H&Low&Hi).
pose proof(YdXC en Re(proj2 Sponge))as Actual.
destruct(YdX9 _ eq_refl)as(Top&Bottom).
assert(Room:w2n(bo+n2w 32)%w+8<=w2n hp)by lia.
pose proof(YdWt en v hp _ _ _ rv(path_mapped _ _ _ _ M Re)H Hi Actual E(bo+n2w 32)%w Bottom Room)as Same.
unfold field_word in*;rewrite Same;exact Live.
Qed.
Lemma YdXF p args:YN p(strlit "encode_receipt")args ->YcF Yb4 s field_word p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yh(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yi guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ At)as Cu;pose proof Enter as(vs&A&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached Yb4 s(Yi guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- exact(YdXE _ v rv Re E Live).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(YdX5 u args ls rt err v Cu Enter E).
Qed.
Lemma YdXG p f args:YSL f=true ->YcF Yb4 s field_word p f args.
Proof.
intros Div;unfold YSL in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YP _ _(proj1 M)_ _ At)as Cu.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold field_word in*;rewrite<-Live.
refine(Yg3 b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YdXH:
(forall p args,YN p(strlit "create_ether")args ->YcF Yb4 s field_word p(strlit "create_ether")args) ->
(forall p,YdX0 p=true ->Yd0 Yb4 s field_word p) ->forall high u,reached Yb4 s(panLang.Store(YP5 high)(YVv high))u ->field_word s ->field_word u.
Proof.
intros Create Fields high u At Init.
destruct field_prefix_checked as(Closed&Check&Low&High&_).
refine(YdWz YdX0 YdX0 YdX1 YdX2 YdX3 Yb4 s field_word YdX8 _ _ Closed _ Yb4 Check s _ u(proj1 M) (reached_root _ _)Init At _).
- intros p Leaf;unfold YdX2 in Leaf;destruct(counter_store p)eqn:K;[exact(YdX7 p K)|].
destruct(YdX0 p)eqn:Fm;[exact(Fields p Fm)|];change(false||false||arithmetic_read_only YYy p=true)in Leaf;cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(Ydq _ YdKv p Leaf w v r(YP _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YdX8 w v Data Live).
- intros p f args Allow Here;unfold YdX3 in Allow.
destruct(YYy f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YP _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdKv f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YdX8 _ v Data Live). }
destruct(YSL f)eqn:Dv;[exact(YdXG p f args Dv)|].
change(false||(false||existsb(fun k=>bool_decide(f=strlit k))["create_ether";"lst_new";"encode_receipt"])=true)in Allow;cbn[orb]in Allow;apply existsb_exists in Allow as(k&In&Ek);apply bool_decide_spec in Ek;subst f.
cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]].
+exact(Create p args Here).
+exact(YdXA p args Here).
+exact(YdXF p args Here).
- intros p Mark0 st w q Edge.
destruct p;try discriminate Mark0;inversion Edge.
- destruct high;assumption.
Qed.
Definition YdXI:=forall a e w dst,reached Yb4 s(panLang.Store a e)w ->YdX0(panLang.Store a e)=true ->field_word w ->eval w a=Some(ValWord dst) ->dst<>(bo+n2w 32)%w.
Lemma YdXJ:YdXI ->forall p,YdX0 p=true ->Yd0 Yb4 s field_word p.
Proof.
intros Dest p Mark w r v At Live E _.
destruct p;try discriminate Mark.
unfold field_word in*;rewrite<-Live.
destruct(eval w e)as[[[dst]| | ]|]eqn:A;try solve[rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;injection E as _<-;reflexivity].
destruct(eval w e0)as[val|]eqn:V;[|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity].
destruct(YdX6 s w e e0 val(proj1 M)At Mark V)as[x ->].
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- destruct(YbK _ _ _ _ _ _ A V E)as(_&_&Keep);apply Keep.
intro Eq;apply(Dest e e0 w dst At Mark Live A);symmetry;exact Eq.
Qed.
Theorem YdXK:
(forall p args,YN p(strlit "create_ether")args ->YcF Yb4 s field_word p(strlit "create_ether")args) ->YdXI ->forall high u,reached Yb4 s(panLang.Store(YP5 high)(YVv high))u ->field_word s ->field_word u.
Proof. intros Create Dest;exact(YdXH Create(YdXJ Dest)). Qed.
End Field.
End QAt.
Module Qagi.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad QagV QED Qagg QagX QagR QAt.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YdXL(frame:heap_assertion)(lo hi:N):=forall a,cells frame a ->lo<=w2n a/\w2n a+8<=hi.
 
 
End Qagi.
